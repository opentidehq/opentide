//! `opentide backtest` writes nothing (`specs/backtest.md`, Safety and cost;
//! RFC 0023 section 9): no platform's backtester names an endpoint that
//! writes.
//!
//! **By endpoint, not by verb.** Every KQL, SPL and CQL query is a `POST`, so
//! `drift_read_only.rs`'s list of verbs cannot be copied. Each platform file
//! `src/backtest/<platform>.rs` declares what it must never name in its own
//! `pub(crate) const FORBIDDEN: &[&str]`, and this test reads each file's code
//! (the file less that constant) against that file's own list: no issue edits
//! another's. The platforms' files are found by scanning the directory, so a
//! new one is held to the rule the day it lands.
//!
//! The one write the spec allows, a Datadog historical job on a tenant that
//! sets `native_jobs`, is an entry of [`ALLOWED_WRITES`]: the file, and the
//! forbidden string it may name.

#![expect(
    clippy::unwrap_used,
    reason = "a panic in an integration test is a failed test"
)]

use std::path::Path;

/// The writes the spec allows: `(file, forbidden string)`. A file may name
/// that string of its own list, and no other. Empty until issue 11j adds
/// Datadog's historical job.
const ALLOWED_WRITES: &[(&str, &str)] = &[];

/// The files of `src/backtest/` that are not a platform's.
const GENERIC: [&str; 4] = ["mod.rs", "plan.rs", "exec.rs", "cache.rs"];

const DECLARATION: &str = "pub(crate) const FORBIDDEN: &[&str] = &[";

/// The text of a file with its `FORBIDDEN` declaration, and the declaration's
/// strings, separately: `(code, forbidden)`. `None` when it declares none.
fn split(text: &str) -> Option<(String, Vec<String>)> {
    let start = text.find(DECLARATION)?;
    let rest = text.get(start + DECLARATION.len()..)?;
    let end = rest.find("];")?;
    let list = rest.get(..end)?;
    let mut strings = Vec::new();
    for line in list.lines() {
        // Comments between the entries explain them; they are not entries.
        let line = line.trim();
        if line.starts_with("//") {
            continue;
        }
        let mut chars = line.split('"');
        while let (Some(_), Some(literal)) = (chars.next(), chars.next()) {
            strings.push(literal.to_owned());
        }
    }
    let code = format!(
        "{}{}",
        text.get(..start)?,
        text.get(start + DECLARATION.len() + end + 2..)?
    );
    Some((code, strings))
}

/// What `file`'s `text` names that it must not: each of its own forbidden
/// strings its code contains, unless [`ALLOWED_WRITES`] allows it there.
fn violations(file: &str, text: &str, allowed: &[(&str, &str)]) -> Result<Vec<String>, String> {
    let (code, forbidden) =
        split(text).ok_or_else(|| format!("{file} declares no `{DECLARATION}` list"))?;
    Ok(forbidden
        .into_iter()
        .filter(|string| code.contains(string.as_str()))
        .filter(|string| !allowed.contains(&(file, string.as_str())))
        .collect())
}

/// Every violation in `files` (`(name, text)`), one line each; a file with no
/// list is one too. Empty for an empty set.
fn check(files: &[(String, String)], allowed: &[(&str, &str)]) -> Vec<String> {
    let mut found = Vec::new();
    for (file, text) in files {
        match violations(file, text, allowed) {
            Ok(names) => found.extend(
                names
                    .into_iter()
                    .map(|name| format!("{file} names `{name}`")),
            ),
            Err(message) => found.push(message),
        }
    }
    found
}

/// The platform files of `src/backtest/`, found by scanning the directory:
/// `(file name, text)`, sorted.
fn platform_files() -> Vec<(String, String)> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/backtest");
    let mut files: Vec<(String, String)> = std::fs::read_dir(&directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "rs"))
        .map(|path| {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read_to_string(&path).unwrap())
        })
        .filter(|(name, _)| !GENERIC.contains(&name.as_str()))
        .collect();
    files.sort();
    files
}

#[test]
fn no_platform_backtester_names_a_write_endpoint() {
    assert_eq!(
        check(&platform_files(), ALLOWED_WRITES),
        Vec::<String>::new(),
        "a platform's backtester names a write endpoint of its own FORBIDDEN list"
    );
}

/// The test is not vacuous on the tree: the eleven platforms with a backtest
/// each have a file declaring a list, and the lists the spec names are there.
#[test]
fn each_platform_file_declares_its_list_and_the_specs_endpoints_are_forbidden() {
    let files = platform_files();
    assert_eq!(
        files.len(),
        11,
        "{:?}",
        files.iter().map(|f| &f.0).collect::<Vec<_>>()
    );
    let forbidden = |name: &str| {
        let text = &files.iter().find(|(file, _)| file == name).unwrap().1;
        split(text).unwrap().1
    };
    assert_eq!(forbidden("elastic.rs"), ["_bulk_action"]);
    assert_eq!(forbidden("graylog.rs"), ["events/definitions"]);
    assert_eq!(forbidden("google_secops.rs"), ["retrohunts"]);
    assert_eq!(forbidden("defender.rs"), ["detectionRules"]);
    assert_eq!(forbidden("datadog.rs"), ["siem-historical-detections"]);
    for (file, text) in &files {
        assert!(split(text).is_some(), "{file} declares no list");
    }
}

#[test]
fn a_planted_forbidden_string_is_reported() {
    let planted = "\
//! A backtester.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Elastic `_bulk_action`.
    \"_bulk_action\",
    \"fill_gaps\",
];

fn read(client: &Client) {
    client.post(\"/api/detection_engine/rules/_bulk_action\");
}
";
    assert_eq!(
        violations("elastic.rs", planted, &[]),
        Ok(vec!["_bulk_action".to_owned()])
    );
}

#[test]
fn a_clean_file_with_the_same_list_is_not() {
    let clean = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"_bulk_action\", \"fill_gaps\"];

fn read(client: &Client) {
    client.post(\"/api/detection_engine/rules/preview\");
}
";
    assert_eq!(violations("elastic.rs", clean, &[]), Ok(Vec::new()));
}

#[test]
fn each_forbidden_string_is_checked_not_only_the_first() {
    let planted = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"alpha\", \"beta\", \"gamma\"];
fn f() { let _ = \"gamma and alpha\"; }
";
    assert_eq!(
        violations("x.rs", planted, &[]),
        Ok(vec!["alpha".to_owned(), "gamma".to_owned()])
    );
}

#[test]
fn the_list_itself_is_not_checked_against_itself() {
    // Naming the string in its own declaration is how a file forbids it.
    let only_the_list = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    assert_eq!(
        violations("google_secops.rs", only_the_list, &[]),
        Ok(Vec::new())
    );
}

#[test]
fn code_after_the_list_and_before_it_are_both_read() {
    let before = "fn f() { send(\"retrohunts\"); }\npub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    let after = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\nfn f() { send(\"retrohunts\"); }\n";
    for text in [before, after] {
        assert_eq!(
            violations("google_secops.rs", text, &[]),
            Ok(vec!["retrohunts".to_owned()])
        );
    }
}

#[test]
fn an_allowed_write_is_allowed_in_its_file_only_and_only_that_string() {
    let text = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"siem-historical-detections\", \"rules/bulk\"];
fn job() { post(\"/api/v2/siem-historical-detections/jobs\"); }
";
    let allowed = [("datadog.rs", "siem-historical-detections")];
    assert_eq!(violations("datadog.rs", text, &allowed), Ok(Vec::new()));
    // Another file does not inherit it.
    assert_eq!(
        violations("datadog_jobs.rs", text, &allowed),
        Ok(vec!["siem-historical-detections".to_owned()])
    );
    // Another string of the same file is not allowed by it.
    let other = text.replace("siem-historical-detections/jobs", "rules/bulk");
    assert_eq!(
        violations("datadog.rs", &other, &allowed),
        Ok(vec!["rules/bulk".to_owned()])
    );
}

#[test]
fn a_file_without_a_list_is_an_error_not_a_pass() {
    assert_eq!(
        violations("new_platform.rs", "fn f() {}\n", &[]),
        Err(format!("new_platform.rs declares no `{DECLARATION}` list"))
    );
}

#[test]
fn the_allowed_writes_start_empty() {
    assert!(ALLOWED_WRITES.is_empty());
}

#[test]
fn an_empty_platform_set_passes() {
    assert_eq!(check(&[], ALLOWED_WRITES), Vec::<String>::new());
}

#[test]
fn a_set_with_one_bad_file_among_good_ones_fails_and_names_it() {
    let good = (
        "sentinel.rs".to_owned(),
        "pub(crate) const FORBIDDEN: &[&str] = &[];\n".to_owned(),
    );
    let bad = (
        "graylog.rs".to_owned(),
        "pub(crate) const FORBIDDEN: &[&str] = &[\"events/definitions\"];\nfn f() { get(\"/api/events/definitions/1/execute\"); }\n"
            .to_owned(),
    );
    let none = ("splunk.rs".to_owned(), "fn f() {}\n".to_owned());
    assert_eq!(
        check(std::slice::from_ref(&good), &[]),
        Vec::<String>::new()
    );
    assert_eq!(
        check(&[good.clone(), bad.clone(), none], &[]),
        [
            "graylog.rs names `events/definitions`".to_owned(),
            format!("splunk.rs declares no `{DECLARATION}` list"),
        ]
    );
}

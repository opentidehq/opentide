//! `opentide backtest` writes nothing (`specs/backtest.md`, Safety and cost;
//! RFC 0023 section 9): no platform's backtester names an endpoint that
//! writes.
//!
//! **By endpoint, not by verb.** Every KQL, SPL and CQL query is a `POST`, so
//! `drift_read_only.rs`'s list of verbs cannot be copied. Each platform file
//! `src/backtest/<platform>.rs` declares what it must never name in its own
//! `pub(crate) const FORBIDDEN: &[&str]`, and this test reads that file's code
//! against that list: no issue edits another's.
//!
//! **Every file is scanned**, found by walking `src/backtest/`, with no count
//! asserted, so a new file is held to the rule the day it lands:
//!
//! - `<platform>.rs` is checked against its own list;
//! - the files of a directory `<platform>/` are checked against the list in
//!   `<platform>/mod.rs`;
//! - the shared files (`mod.rs`, `plan/`, `exec.rs`, `cache.rs`, `rule.rs`, `kql.rs`, `extent.rs`, `reasons.rs`, `slots.rs`) are checked
//!   against every platform's list together.
//!
//! The text read is the file's code: its `FORBIDDEN` declaration (where the
//! strings are written) and its `#[cfg(test)]` tail are left out. A list that is
//! empty carries a comment saying why: an empty list is a decision, not an
//! omission.
//!
//! The one write the spec allows, a Datadog historical job on a tenant that
//! sets `native_jobs`, is an entry of [`ALLOWED_WRITES`]: the file (its path
//! under `src/backtest/`), and the forbidden string it may name. Graylog's
//! `POST /api/views/search/sync` is the other entry, though it is no write: a
//! search run and stored nowhere (it sits under the path that saves views).

#![expect(
    clippy::unwrap_used,
    reason = "a panic in an integration test is a failed test"
)]

use std::collections::BTreeSet;
use std::path::Path;

/// The writes the spec allows: `(file, forbidden string)`. A file may name
/// that string of its list, and no other. Datadog's historical job (11j), and
/// Graylog's synchronous search, which stores nothing.
const ALLOWED_WRITES: &[(&str, &str)] = &[
    ("datadog_jobs.rs", "siem-historical-detections"),
    ("graylog.rs", "api/views"),
];

/// The shared files of `src/backtest/`: checked against every list.
const SHARED: [&str; 13] = [
    "mod.rs",
    "plan/mod.rs",
    "plan/chunk.rs",
    "plan/grid.rs",
    "plan/phase.rs",
    "plan/sample.rs",
    "exec.rs",
    "cache.rs",
    "rule.rs",
    "kql.rs",
    "extent.rs",
    "reasons.rs",
    "slots.rs",
];

const DECLARATION: &str = "pub(crate) const FORBIDDEN: &[&str] = &[";

/// A file's `FORBIDDEN` declaration, read.
#[derive(Debug, PartialEq, Eq)]
struct Declared {
    /// The file's text without the declaration and without its test tail.
    code: String,
    /// The strings of the list.
    forbidden: Vec<String>,
    /// Whether a `//` comment stands inside the list.
    commented: bool,
}

/// The text without its `#[cfg(test)]` items: each attribute and the item it
/// is on (a block up to its closing brace at the attribute's own indent, any
/// other item up to its `;`). What follows a test item is still code, so a
/// `#[cfg(test)]` in the middle of a file hides nothing after it.
fn without_tests(text: &str) -> String {
    let mut kept = Vec::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("#[cfg(test)]") {
            kept.push(line);
            continue;
        }
        let indent = line.strip_suffix(trimmed).unwrap_or_default();
        let closing = format!("{indent}}}");
        // The item's header: the attribute's own line when the item follows
        // it there, else the lines after it that are not another attribute,
        // up to the one that ends it (`{` opens a block, `;` ends the item),
        // so a signature or a `where` clause over several lines is one header.
        let mut head = trimmed.trim_start_matches("#[cfg(test)]").trim().to_owned();
        let mut block = false;
        loop {
            if !head.is_empty() && !head.starts_with("#[") {
                // `use a::{` opens a list, not a block: it ends at its `;`.
                let is_use = head.starts_with("use ") || head.contains(" use ");
                if head.ends_with('{') && !is_use {
                    block = true;
                    break;
                }
                if head.ends_with(';') {
                    break;
                }
            }
            match lines.next() {
                Some(next) if head.is_empty() || head.starts_with("#[") => {
                    next.trim().clone_into(&mut head);
                }
                Some(next) => {
                    let next = next.trim();
                    head.push(' ');
                    head.push_str(next);
                }
                None => break,
            }
        }
        if block {
            for next in lines.by_ref() {
                if next == closing {
                    break;
                }
            }
        }
    }
    kept.join("\n")
}

/// The code of `text`, and its declaration if it has one.
fn declared(text: &str) -> (String, Option<Declared>) {
    let text = without_tests(text);
    let text = text.as_str();
    let Some(start) = text.find(DECLARATION) else {
        return (text.to_owned(), None);
    };
    let rest = text.get(start + DECLARATION.len()..).unwrap_or_default();
    let end = rest.find("];").unwrap_or(rest.len());
    let list = rest.get(..end).unwrap_or_default();
    let mut forbidden = Vec::new();
    let mut commented = false;
    for line in list.lines() {
        let line = line.trim();
        if line.starts_with("//") {
            commented = true;
            continue;
        }
        let mut parts = line.split('"');
        while let (Some(_), Some(literal)) = (parts.next(), parts.next()) {
            forbidden.push(literal.to_owned());
        }
    }
    let code = format!(
        "{}{}",
        text.get(..start).unwrap_or_default(),
        text.get(start + DECLARATION.len() + end..)
            .and_then(|tail| tail.get(2..))
            .unwrap_or_default()
    );
    (
        code.clone(),
        Some(Declared {
            code,
            forbidden,
            commented,
        }),
    )
}

/// The forbidden strings of the file `file` (a path under `src/backtest/`),
/// from `files`, or why it has none.
fn list_for(file: &str, files: &[(String, String)]) -> Result<Vec<String>, String> {
    let list_of = |name: &str| -> Result<Vec<String>, String> {
        let text = &files
            .iter()
            .find(|(path, _)| path == name)
            .ok_or_else(|| format!("{file}: no {name} to hold its list"))?
            .1;
        let declaration = declared(text)
            .1
            .ok_or_else(|| format!("{name} declares no `{DECLARATION}` list"))?;
        if declaration.forbidden.is_empty() && !declaration.commented {
            return Err(format!(
                "{name}'s FORBIDDEN is empty with no comment saying why"
            ));
        }
        Ok(declaration.forbidden)
    };
    if SHARED.contains(&file) {
        let mut all = BTreeSet::new();
        for (path, text) in files {
            if !SHARED.contains(&path.as_str()) && declared(text).1.is_some() {
                all.extend(list_of(path)?);
            }
        }
        return Ok(all.into_iter().collect());
    }
    match file.split_once('/') {
        Some((directory, _)) => list_of(&format!("{directory}/mod.rs")),
        None => list_of(file),
    }
}

/// Every violation in `files` (`(path, text)`), one line each; a file with no
/// list, or an empty one with no comment, is one too. Empty for an empty set.
fn check(files: &[(String, String)], allowed: &[(&str, &str)]) -> Vec<String> {
    let mut found = Vec::new();
    for (file, text) in files {
        let forbidden = match list_for(file, files) {
            Ok(forbidden) => forbidden,
            Err(message) => {
                found.push(message);
                continue;
            }
        };
        let (code, _) = declared(text);
        for string in forbidden {
            if code.contains(string.as_str())
                && !allowed.contains(&(file.as_str(), string.as_str()))
            {
                found.push(format!("{file} names `{string}`"));
            }
        }
    }
    found.sort();
    found.dedup();
    found
}

/// Every `.rs` file under `src/backtest/`, found by walking it:
/// `(path under it, text)`, sorted.
fn tree() -> Vec<(String, String)> {
    fn walk(directory: &Path, prefix: &str, out: &mut Vec<(String, String)>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let relative = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}/{name}")
            };
            if path.is_dir() {
                walk(&path, &relative, out);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                out.push((relative, std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    let mut files = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src/backtest"),
        "",
        &mut files,
    );
    files.sort();
    files
}

fn file(name: &str, text: &str) -> (String, String) {
    (name.to_owned(), text.to_owned())
}

#[test]
fn no_backtester_file_names_a_write_endpoint() {
    assert_eq!(
        check(&tree(), ALLOWED_WRITES),
        Vec::<String>::new(),
        "a file under src/backtest/ names an endpoint of a FORBIDDEN list"
    );
}

/// The check is not vacuous on the tree: it reads files, and the endpoints the
/// spec names are on their platforms' lists.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one pin per platform: the table grows with each platform's list"
)]
fn the_tree_is_scanned_and_the_specs_endpoints_are_forbidden() {
    let files = tree();
    let paths: Vec<&str> = files.iter().map(|(path, _)| path.as_str()).collect();
    for shared in SHARED {
        assert!(paths.contains(&shared), "{shared}");
    }
    let forbidden = |name: &str| list_for(name, &files).unwrap();
    assert_eq!(
        forbidden("elastic.rs"),
        [
            "_bulk_action",
            "fill_gaps",
            "create_rule",
            "update_rule",
            "delete_rule",
            "rule_query",
            ".rules()",
            "Method::PUT",
            "Method::DELETE",
            "Method::PATCH",
            "_bulk",
            "rules/_import",
            "/api/detection_engine/signals",
            "/api/exception_lists",
            "/api/lists",
            "/api/cases",
            "saved_objects",
            "/api/actions",
            "/api/alerting",
            "_run_soon",
            "_ml/",
            "/_doc",
            "/_create",
            "_reindex",
            "_update_by_query",
            "_delete_by_query",
        ]
    );
    assert_eq!(
        forbidden("graylog.rs"),
        [
            "events/definitions",
            "/execute",
            "create_path",
            "update_path",
            "delete_path",
            "events/notifications",
            "api/streams",
            "api/views",
            "Method::PUT",
            "Method::DELETE",
            "Method::PATCH",
        ]
    );
    assert_eq!(
        forbidden("google_secops.rs"),
        [
            "retrohunts",
            "legacyCreateRetrohunt",
            "legacyUpdateAlert",
            "/cases",
            "/rules",
            "legacyCreateOrUpdateRule",
            "create_request",
            "update_text_request",
            "update_scope_request",
            "deployment_request",
            "archived_request",
            "delete_request",
            ".create(",
            ".update_text(",
            ".update_scope(",
            ".update_deployment(",
            ".set_archived(",
            ".delete(",
            "referenceLists",
            "dataTables",
            "Method::PUT",
            "Method::DELETE",
            "Method::PATCH",
        ]
    );
    // every write endpoint of Graph's security namespace, not only the rules'
    let defender = forbidden("microsoft_defender.rs");
    for string in [
        "detectionRules",
        "security/alerts",
        "alerts_v2",
        "security/incidents",
        "security/rules",
        "tiIndicators",
        "api.securitycenter.microsoft.com",
    ] {
        assert!(defender.contains(&string.to_owned()), "{string}");
    }
    assert_eq!(
        forbidden("carbon_black.rs"),
        [
            "watchlistmgr",
            "deploy_report",
            "held_report",
            "watchlist_evaluation",
            "/alerts/",
            "workflow",
            "dismiss",
        ]
    );
    assert_eq!(
        forbidden("datadog.rs"),
        [
            "security_monitoring",
            "deploy_rule",
            "RuleDeploy",
            "RULES_PATH",
            "VALIDATION_PATH",
            "siem-historical-detections",
            "Method::PUT",
            "Method::DELETE",
            "Method::PATCH",
        ]
    );
    assert_eq!(
        forbidden("crowdstrike.rs"),
        [
            "correlation-rules",
            "create_detection_rule",
            "update_detection_rule",
            "delete_detection_rule",
            "get_rules",
            "/detects/",
            "/incidents/",
            "/alerts/",
            "lookupfiles",
            "/ngsiem-content/",
        ]
    );
    // The shared files answer to all of them together.
    let shared = forbidden("exec.rs");
    for string in ["_bulk_action", "retrohunts", "alertRules", "watchlistmgr"] {
        assert!(shared.contains(&string.to_owned()), "{string}");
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
        check(&[file("elastic.rs", planted)], &[]),
        ["elastic.rs names `_bulk_action`"]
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
    assert_eq!(
        check(&[file("elastic.rs", clean)], &[]),
        Vec::<String>::new()
    );
}

#[test]
fn each_forbidden_string_is_checked_not_only_the_first() {
    let planted = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"alpha\", \"beta\", \"gamma\"];
fn f() { let _ = \"gamma and alpha\"; }
";
    assert_eq!(
        check(&[file("x.rs", planted)], &[]),
        ["x.rs names `alpha`", "x.rs names `gamma`"]
    );
}

#[test]
fn the_list_itself_is_not_checked_against_itself() {
    let only_the_list = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    assert_eq!(
        check(&[file("google_secops.rs", only_the_list)], &[]),
        Vec::<String>::new()
    );
}

#[test]
fn code_before_and_after_the_list_are_both_read() {
    let before = "fn f() { send(\"retrohunts\"); }\npub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    let after = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\nfn f() { send(\"retrohunts\"); }\n";
    for text in [before, after] {
        assert_eq!(
            check(&[file("google_secops.rs", text)], &[]),
            ["google_secops.rs names `retrohunts`"]
        );
    }
}

#[test]
fn a_test_tail_is_not_code() {
    let text = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];
fn f() {}

#[cfg(test)]
mod tests {
    #[test]
    fn t() { assert!(\"retrohunts\".len() > 0); }
}
";
    assert_eq!(
        check(&[file("google_secops.rs", text)], &[]),
        Vec::<String>::new()
    );
}

#[test]
fn code_after_a_test_item_in_the_middle_of_a_file_is_still_scanned() {
    let list = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    // A `#[cfg(test)]` import, a test module, then code naming the endpoint:
    // cutting the file at the first attribute would not see it.
    for between in [
        "#[cfg(test)]\nuse std::fmt::Debug;\n",
        "#[cfg(test)]\nmod tests {\n    fn t() { let _ = 1; }\n}\n",
        "#[cfg(test)]\n#[allow(dead_code)]\nmod tests {\n    fn t() {}\n}\n",
    ] {
        let text = format!("{list}{between}fn f() {{ send(\"retrohunts\"); }}\n");
        assert_eq!(
            check(&[file("google_secops.rs", &text)], &[]),
            ["google_secops.rs names `retrohunts`"],
            "{between}"
        );
    }
}

#[test]
fn a_test_item_with_a_multi_line_signature_is_hidden_whole_and_what_follows_is_code() {
    let list = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    let hidden = "\
#[cfg(test)]
fn helper(
    client: &Client,
    name: &str,
) -> Result<(), Error>
where
    Client: Send,
{
    client.post(\"retrohunts\");
}
";
    // a name in the body of the hidden item is not code ...
    assert_eq!(
        check(
            &[file(
                "google_secops.rs",
                &format!("{list}{hidden}fn f() {{}}\n")
            )],
            &[]
        ),
        Vec::<String>::new()
    );
    // ... and the code after it is still read
    let after = format!("{list}{hidden}fn f() {{ send(\"retrohunts\"); }}\n");
    assert_eq!(
        check(&[file("google_secops.rs", &after)], &[]),
        ["google_secops.rs names `retrohunts`"]
    );
    // a multi-line `use` is one item too
    let uses = format!(
        "{list}#[cfg(test)]\nuse std::{{\n    fmt,\n    io,\n}};\nfn f() {{ send(\"retrohunts\"); }}\n"
    );
    assert_eq!(
        check(&[file("google_secops.rs", &uses)], &[]),
        ["google_secops.rs names `retrohunts`"]
    );
}

#[test]
fn a_name_inside_a_test_module_in_the_middle_of_a_file_is_not_code() {
    let text = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];
#[cfg(test)]
mod tests {
    fn t() { let _ = \"retrohunts\"; }
}
fn f() {}
";
    assert_eq!(
        check(&[file("google_secops.rs", text)], &[]),
        Vec::<String>::new()
    );
}

#[test]
fn an_allowed_write_is_allowed_in_its_file_only_and_only_that_string() {
    let text = "\
pub(crate) const FORBIDDEN: &[&str] = &[\"siem-historical-detections\", \"rules/bulk\"];
fn job() { post(\"/api/v2/siem-historical-detections/jobs\"); }
";
    let allowed = [("datadog.rs", "siem-historical-detections")];
    assert_eq!(
        check(&[file("datadog.rs", text)], &allowed),
        Vec::<String>::new()
    );
    // Another file does not inherit it.
    assert_eq!(
        check(&[file("datadog_jobs.rs", text)], &allowed),
        ["datadog_jobs.rs names `siem-historical-detections`"]
    );
    // Another string of the same file is not allowed by it.
    let other = text.replace("siem-historical-detections/jobs", "rules/bulk");
    assert_eq!(
        check(&[file("datadog.rs", &other)], &allowed),
        ["datadog.rs names `rules/bulk`"]
    );
}

#[test]
fn a_file_without_a_list_is_an_error_not_a_pass() {
    assert_eq!(
        check(&[file("new_platform.rs", "fn f() {}\n")], &[]),
        [format!("new_platform.rs declares no `{DECLARATION}` list")]
    );
}

#[test]
fn an_empty_list_needs_a_comment_saying_why() {
    let bare = "pub(crate) const FORBIDDEN: &[&str] = &[];\n";
    assert_eq!(
        check(&[file("sentinel_one.rs", bare)], &[]),
        ["sentinel_one.rs's FORBIDDEN is empty with no comment saying why"]
    );
    let explained = "pub(crate) const FORBIDDEN: &[&str] = &[\n    // None yet: why.\n];\n";
    assert_eq!(
        check(&[file("sentinel_one.rs", explained)], &[]),
        Vec::<String>::new()
    );
    // A comment in a non-empty list is fine too, and a comment elsewhere does not count.
    let elsewhere = "// None yet.\npub(crate) const FORBIDDEN: &[&str] = &[];\n";
    assert_eq!(
        check(&[file("sentinel_one.rs", elsewhere)], &[]),
        ["sentinel_one.rs's FORBIDDEN is empty with no comment saying why"]
    );
}

#[test]
fn the_files_of_a_platform_directory_answer_to_its_mod_rs() {
    let list = "pub(crate) const FORBIDDEN: &[&str] = &[\"retrohunts\"];\n";
    let clean = file("google_secops/mod.rs", list);
    let bad = file(
        "google_secops/test_rule.rs",
        "fn f() { send(\"retrohunts\"); }\n",
    );
    let good = file("google_secops/chunks.rs", "fn f() {}\n");
    assert_eq!(
        check(&[clean.clone(), good.clone()], &[]),
        Vec::<String>::new()
    );
    assert_eq!(
        check(&[clean, good, bad], &[]),
        ["google_secops/test_rule.rs names `retrohunts`"]
    );
    // A directory with no mod.rs holds no list.
    assert_eq!(
        check(&[file("orphan/a.rs", "fn f() {}\n")], &[]),
        ["orphan/a.rs: no orphan/mod.rs to hold its list"]
    );
}

#[test]
fn the_shared_files_answer_to_every_platforms_list() {
    let elastic = file(
        "elastic.rs",
        "pub(crate) const FORBIDDEN: &[&str] = &[\"_bulk_action\"];\n",
    );
    let graylog = file(
        "graylog.rs",
        "pub(crate) const FORBIDDEN: &[&str] = &[\"events/definitions\"];\n",
    );
    for (shared, string) in [
        ("plan/mod.rs", "events/definitions"),
        ("exec.rs", "_bulk_action"),
    ] {
        let bad = file(shared, &format!("fn f() {{ send(\"{string}\"); }}\n"));
        assert_eq!(
            check(&[elastic.clone(), graylog.clone(), bad], &[]),
            [format!("{shared} names `{string}`")]
        );
    }
    let clean = file("cache.rs", "fn f() {}\n");
    assert_eq!(check(&[elastic, graylog, clean], &[]), Vec::<String>::new());
}

#[test]
fn an_empty_set_passes_and_one_bad_file_among_good_ones_fails_and_names_it() {
    assert_eq!(check(&[], ALLOWED_WRITES), Vec::<String>::new());
    let good = file(
        "sentinel.rs",
        "pub(crate) const FORBIDDEN: &[&str] = &[\"alertRules\"];\n",
    );
    let bad = file(
        "graylog.rs",
        "pub(crate) const FORBIDDEN: &[&str] = &[\"events/definitions\"];\nfn f() { get(\"/api/events/definitions/1/execute\"); }\n",
    );
    let none = file("splunk.rs", "fn f() {}\n");
    assert_eq!(
        check(std::slice::from_ref(&good), &[]),
        Vec::<String>::new()
    );
    assert_eq!(
        check(&[good, bad, none], &[]),
        [
            "graylog.rs names `events/definitions`".to_owned(),
            format!("splunk.rs declares no `{DECLARATION}` list"),
        ]
    );
}

#[test]
fn the_allowed_names_are_the_historical_job_and_graylogs_synchronous_search_in_their_own_files() {
    assert_eq!(
        ALLOWED_WRITES,
        [
            ("datadog_jobs.rs", "siem-historical-detections"),
            ("graylog.rs", "api/views")
        ]
    );
}

/// `datadog.rs` keeps the strict list: the job's endpoint is on it, and the
/// allowance is for `datadog_jobs.rs` alone.
#[test]
fn the_estimates_file_still_forbids_the_job_endpoint() {
    let files = tree();
    assert!(
        check(&files, ALLOWED_WRITES).is_empty(),
        "the tree names a forbidden endpoint"
    );
    let planted = vec![file(
        "datadog.rs",
        "pub(crate) const FORBIDDEN: &[&str] = &[\"siem-historical-detections\"];\nconst J: &str = \"/siem-historical-detections/jobs\";\n",
    )];
    assert_eq!(
        check(&planted, ALLOWED_WRITES),
        ["datadog.rs names `siem-historical-detections`"]
    );
    let allowed = vec![file(
        "datadog_jobs.rs",
        "pub(crate) const FORBIDDEN: &[&str] = &[\"siem-historical-detections\"];\nconst J: &str = \"/siem-historical-detections/jobs\";\n",
    )];
    assert!(check(&allowed, ALLOWED_WRITES).is_empty());
}

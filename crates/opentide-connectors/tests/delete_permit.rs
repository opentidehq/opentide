//! No rule is deleted but with a permit (#4756): what the compiler cannot
//! hold, held by reading the source. A vendor's `DELETE` is sent only by a
//! function that takes a `DeletePermit`, on the platforms that have the gate,
//! and the constructors that make a clearance or a permit without the facts
//! are called only where this file says why.

#![expect(
    clippy::string_slice,
    clippy::unwrap_used,
    reason = "a test: a failed read, or a cut inside a character, is a failure"
)]

use std::path::{Path, PathBuf};

/// The platforms whose deletes take a permit: every file of each connector.
const GATED: [&str; 3] = ["elastic", "splunk", "carbon_black"];

/// Files of those with a `DELETE` of their own that no permit gates, and why.
const UNGATED: [(&str, &str); 1] = [(
    "splunk/macros.rs",
    "a search macro is no rule: it has no marker and no binding by rule",
)];

fn source() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("src")
}

/// The Rust files under *folder*, each by its path under *root*.
fn files(root: &Path, folder: &Path) -> Vec<String> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            found.extend(files(root, &path));
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            let relative = path.strip_prefix(root).unwrap();
            found.push(relative.to_string_lossy().replace('\\', "/"));
        }
    }
    found.sort();
    found
}

/// The code of *file* that ships: no comment, and nothing from its unit tests
/// on.
fn shipped(file: &Path) -> String {
    let text = std::fs::read_to_string(file).unwrap();
    let text = text.split("\n#[cfg(test)]\nmod ").next().unwrap();
    let lines = text.lines().filter(|line| {
        let line = line.trim_start();
        !line.starts_with("//")
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// The signature of the function that holds the byte *at* of *code*, up to its
/// body: from the last `fn ` that starts an item.
fn signature(code: &str, at: usize) -> &str {
    let starts = code[..at].rmatch_indices("fn ").find(|(start, _)| {
        let line = code[..*start].rsplit('\n').next().unwrap_or_default();
        line.split_whitespace()
            .all(|word| matches!(word, "pub" | "async" | "const") || word.starts_with("pub("))
    });
    let (start, _) = starts.unwrap();
    let body = code[start..].find(" {\n").unwrap();
    &code[start..start + body]
}

/// Whether *signature* takes a permit by value.
fn takes_a_permit(signature: &str) -> bool {
    signature.contains(": DeletePermit")
}

#[test]
fn every_delete_of_a_rule_takes_a_permit() {
    let root = source();
    let mut gated = Vec::new();
    for file in files(&root, &root) {
        let platform = file.split(['/', '.']).next().unwrap_or_default();
        if !GATED.contains(&platform) || UNGATED.iter().any(|(ungated, _)| *ungated == file) {
            continue;
        }
        let code = shipped(&root.join(&file));
        for (at, _) in code.match_indices("Method::DELETE") {
            let signature = signature(&code, at);
            assert!(
                takes_a_permit(signature),
                "{file} sends a DELETE in `{signature}`: send it through the function that takes \
                 a DeletePermit, which `Clearance::permit` gives (#4756)"
            );
            gated.push(platform.to_owned());
        }
        // Nor by the method's name.
        for named in ["b\"DELETE\"", "\"DELETE\".parse", "use reqwest"] {
            assert!(!code.contains(named), "{file} has {named}");
        }
    }
    // One place a platform: a second would be a second way to delete.
    assert_eq!(gated, ["carbon_black", "elastic", "splunk"]);
    for (file, _) in UNGATED {
        assert!(
            shipped(&root.join(file)).contains("Method::DELETE"),
            "{file} sends none: take it off the list"
        );
    }
}

/// The constructors that answer without the facts, and who may call each. A
/// new caller is a delete nobody decided: it needs the request's clearance
/// (`DeployRequest::cleared`).
#[test]
fn a_clearance_without_facts_is_made_only_where_it_must_be() {
    let root = source();
    for (constructor, callers) in [
        (
            // The SDK's requests, and the public methods that take no request.
            "Clearance::by_caller",
            &[
                ("carbon_black.rs", 1),
                ("connector.rs", 1),
                ("elastic.rs", 1),
                ("splunk.rs", 1),
            ][..],
        ),
        (
            // Temporary, until `StagedDelete` carries its clearance.
            "Clearance::decided_by_cleanup",
            &[
                ("carbon_black/retire.rs", 1),
                ("elastic.rs", 1),
                ("splunk.rs", 1),
            ][..],
        ),
        // A report the watchlist did not take.
        ("DeletePermit::of_created", &[("carbon_black.rs", 1)][..]),
    ] {
        let mut found = Vec::new();
        for file in files(&root, &root) {
            let count = shipped(&root.join(&file)).matches(constructor).count();
            if count > 0 {
                found.push((file, count));
            }
        }
        let found: Vec<(&str, usize)> = (found.iter())
            .map(|(file, count)| (file.as_str(), *count))
            .collect();
        assert_eq!(found, callers, "{constructor}");
    }
    // Nor does the command line or the SDK make one: theirs come from the
    // builder.
    for other in ["opentide-cli", "opentide-compile", "opentide"] {
        let root = root.join("../..").join(other).join("src");
        for file in files(&root, &root) {
            let code = shipped(&root.join(&file));
            for constructor in ["by_caller()", "decided_by_cleanup()", "of_created("] {
                assert!(!code.contains(constructor), "{other}: {file}");
            }
        }
    }
}

#[test]
fn a_delete_outside_a_gated_function_is_found() {
    let code = "impl A {\n    pub async fn gone(&self, permit: DeletePermit) -> R {\n        \
                Method::DELETE\n    }\n\n    async fn put(\n        &self,\n        id: &str,\n    \
                ) -> R {\n        let f = |fn_name| fn_name;\n        Method::DELETE\n    }\n}\n";
    let found: Vec<bool> = code
        .match_indices("Method::DELETE")
        .map(|(at, _)| takes_a_permit(signature(code, at)))
        .collect();
    assert_eq!(found, [true, false]);
}

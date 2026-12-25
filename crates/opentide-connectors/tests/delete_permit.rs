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

/// Every `DELETE` no permit gates: its file, how many it has, and why. None
/// deletes a rule. The backtests' own (their search jobs) are held by
/// `backtest_read_only.rs`.
const UNGATED: [(&str, usize, &str); 8] = [
    ("crowdstrike.rs", 1, "stops a search job"),
    ("datadog.rs", 1, "names the methods sent again, sends none"),
    ("misp.rs", 1, "a sighting the run made"),
    ("retry.rs", 1, "names the methods sent again, sends none"),
    (
        "splunk/macros.rs",
        1,
        "a search macro is no rule: it has no marker and no binding by rule",
    ),
    ("sysdig.rs", 1, "names the methods sent again, sends none"),
    (
        "sysdig/definitions.rs",
        1,
        "a Falco macro or list is no rule: no rule's binding names it",
    ),
    (
        "wire.rs",
        1,
        "sends the call it is given: `Verb::Delete` is looked for too",
    ),
];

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
            let relative = relative.to_string_lossy().replace('\\', "/");
            // A module's unit tests in a file of their own.
            if !relative.ends_with("_tests.rs") {
                found.push(relative);
            }
        }
    }
    found.sort();
    found
}

/// The code of *file* that ships: no comment, and no module of unit tests,
/// which ends at its brace in the first column.
fn shipped(file: &Path) -> String {
    let text = std::fs::read_to_string(file).unwrap();
    without_tests(&text)
}

fn without_tests(text: &str) -> String {
    let mut parts = text.split("\n#[cfg(test)]\nmod ");
    let mut code = parts.next().unwrap().to_owned();
    for part in parts {
        // `mod tests;` is a file of its own.
        let inline = part.lines().next().unwrap().ends_with('{');
        let end = if inline { "\n}\n" } else { ";\n" };
        let after = part.split_once(end).map_or("", |(_, after)| after);
        code.push('\n');
        code.push_str(after);
    }
    // Nor the ghost code of the proofs, which sends nothing; a block with a
    // function that runs is kept.
    let runs = |block: &str| {
        block.lines().any(|line| {
            let line = line.split("//").next().unwrap();
            line.contains("fn ") && !line.contains("spec fn ") && !line.contains("proof fn ")
        })
    };
    let text: String = code
        .split("\nverus! {\n")
        .enumerate()
        .map(|(at, part)| match at {
            0 => part,
            _ => part
                .split_once("\n} // verus!")
                .map_or("", |(block, after)| if runs(block) { part } else { after }),
        })
        .collect();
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

/// Whether the function that holds the byte *at* of *code* reads the id of its
/// permit: one that takes a permit and sends another id deletes what nobody
/// decided.
fn reads_its_permit(code: &str, at: usize) -> bool {
    let signature = signature(code, at);
    let start = signature.as_ptr() as usize - code.as_ptr() as usize;
    // A method's body ends at its brace, one level in.
    let end = code[at..]
        .find("\n    }\n")
        .map_or(code.len(), |end| at + end);
    let body = &code[start + signature.len()..end];
    ["permit.id()", "permit.spend()"]
        .iter()
        .any(|read| body.contains(read))
}

#[test]
fn every_delete_of_a_rule_takes_a_permit() {
    let root = source();
    let mut gated = Vec::new();
    let mut ungated: Vec<(String, usize)> = Vec::new();
    for file in files(&root, &root) {
        if file.starts_with("backtest/") {
            continue;
        }
        let code = shipped(&root.join(&file));
        // Bitdefender's API is JSON-RPC, its delete a method's name; the
        // compiler builds Google's.
        for sent in [
            "Method::DELETE",
            "Verb::Delete,",
            "call(DELETE",
            "compile::delete_request(",
        ] {
            for (at, _) in code.match_indices(sent) {
                if takes_a_permit(signature(&code, at)) {
                    assert!(reads_its_permit(&code, at), "{file} ignores its permit");
                    gated.push(file.clone());
                    continue;
                }
                match ungated.iter_mut().find(|(held, _)| *held == file) {
                    Some((_, count)) => *count += 1,
                    None => ungated.push((file.clone(), 1)),
                }
            }
        }
        // Nor by the method's name.
        for named in [
            "b\"DELETE\"",
            "\"DELETE\".parse",
            "use reqwest",
            "Method::from_",
            "Method as ",
            "Method::*",
            "Method::{",
        ] {
            // Google's client sends the method of the request the compiler
            // built, whose one delete is looked for above.
            let built = named == "Method::from_" && file == "google_secops/client.rs";
            assert_eq!(
                code.matches(named).count(),
                usize::from(built),
                "{file} has {named}"
            );
        }
    }
    let expected = UNGATED.map(|(file, count, _)| (file.to_owned(), count));
    assert_eq!(
        ungated, expected,
        "a DELETE outside a function that takes a DeletePermit: send a rule's through the one \
         that does, with the permit `Clearance::permit` gives (#4756)"
    );
    // One place a platform: a second would be a second way to delete.
    assert_eq!(
        gated,
        [
            "bitdefender.rs",
            "carbon_black.rs",
            "crowdstrike.rs",
            "datadog/deploy.rs",
            "elastic.rs",
            "exabeam.rs",
            "google_secops/client.rs",
            "graylog.rs",
            "harfanglab.rs",
            "microsoft_defender.rs",
            "sentinel.rs",
            // The SDK's call of one rule, and the deploy's.
            "sentinel_one.rs",
            "sentinel_one/deploy.rs",
            "splunk.rs",
            "sysdig.rs",
        ]
    );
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
                ("sysdig.rs", 1),
            ][..],
        ),
        (
            // Temporary, until `StagedDelete` carries its clearance.
            "Clearance::decided_by_cleanup",
            &[("connector.rs", 1)][..],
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
    // Nor is one written out field by field, but by the builder.
    let mut literals = Vec::new();
    for other in [
        "opentide-connectors",
        "opentide-cli",
        "opentide-compile",
        "opentide",
    ] {
        let root = root.join("../..").join(other).join("src");
        for file in files(&root, &root) {
            if shipped(&root.join(&file)).contains("Clearance {\n            reason") {
                literals.push(format!("{other}/{file}"));
            }
        }
    }
    assert_eq!(literals, ["opentide-compile/delete_facts.rs"]);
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

#[test]
fn a_permit_that_is_not_read_is_found() {
    for (body, read) in [
        ("let id = permit.spend();\n    Method::DELETE", true),
        ("Method::DELETE, other_id", false),
    ] {
        let code = format!("fn gone(permit: DeletePermit) {{\n    {body}\n}}\n");
        let at = code.find("Method::DELETE").unwrap();
        assert_eq!(reads_its_permit(&code, at), read, "{body}");
    }
}

#[test]
fn code_after_a_module_of_tests_ships() {
    let code =
        "a\n#[cfg(test)]\nmod tests {\n    fn b() {\n    }\n}\nc\n#[cfg(test)]\nmod more;\nd\n";
    assert_eq!(without_tests(code), "a\nc\nd");
}

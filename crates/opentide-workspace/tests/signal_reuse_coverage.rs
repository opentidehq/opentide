//! Indirect coverage against the conformance workspaces of RFC 0011
//! (opentidehq/specifications 3bcee5f), vendored under
//! `tests/fixtures/specifications/signal-reuse/`: every objective's effective signals, every
//! rule's direct and indirect coverage (with the threats of each), the rules that implement each
//! signal, and, on the invalid workspace, the effective signals that result. The expectations are
//! `expected.json`'s, field by field.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]
#![expect(clippy::indexing_slicing, reason = "a test: a panic fails it")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::coverage::{
    bound_owners, covered_objectives, objective_threats, rule_coverage_index, rules_by_signal,
};
use opentide_workspace::{
    FileSystem, MemoryFs, Options, RootOptions, Workspace, effective_signals,
};
use serde_json::Value;

fn directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/specifications/signal-reuse")
}

fn expected() -> Value {
    let text = std::fs::read_to_string(directory().join("expected.json")).expect("expected.json");
    serde_json::from_str(&text).expect("expected.json parses")
}

/// One workspace of the fixture, opened with its files where `opentide` looks for them.
fn open(name: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    let mut files = 0;
    for family in ["threats", "objectives", "rules"] {
        let folder = directory().join(name).join(family);
        let mut names: Vec<_> = std::fs::read_dir(&folder)
            .expect("the folder exists")
            .map(|entry| entry.expect("an entry").path())
            .collect();
        names.sort();
        for path in names {
            let text = std::fs::read_to_string(&path).expect("a fixture file");
            let file = path
                .file_name()
                .expect("a name")
                .to_string_lossy()
                .into_owned();
            fs.write(format!("/ws/objects/{family}/{file}"), text);
            files += 1;
        }
    }
    assert!(files > 0, "{name} has files");
    Workspace::open(
        Arc::clone(&fs) as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens")
}

fn strings(value: &Value) -> Vec<String> {
    value
        .as_array()
        .expect("a list")
        .iter()
        .map(|item| item.as_str().expect("a string").to_owned())
        .collect()
}

fn sorted(mut list: Vec<String>) -> Vec<String> {
    list.sort();
    list
}

#[test]
fn every_objectives_effective_signals_are_the_specs_in_both_workspaces() {
    let expected = expected();
    for name in ["valid", "invalid"] {
        let workspace = open(name);
        let index = workspace.index();
        let want = expected[name]["effective_signals"]
            .as_object()
            .expect("a mapping");
        assert!(!want.is_empty(), "{name}");
        assert_eq!(
            index.objects["objective"].len(),
            want.len(),
            "{name}: every objective is listed"
        );
        for (uuid, signals) in want {
            let objective = index.objects["objective"][uuid.as_str()]
                .root()
                .expect("the objective loads");
            assert_eq!(
                effective_signals(objective, index),
                strings(signals),
                "{name} {uuid}"
            );
        }
    }
}

#[test]
fn every_rules_direct_and_indirect_coverage_is_the_specs() {
    let expected = expected();
    let workspace = open("valid");
    let index = workspace.index();
    let coverage = rule_coverage_index(index);
    let want = expected["valid"]["coverage"]
        .as_object()
        .expect("a mapping");
    assert_eq!(coverage.len(), want.len());
    assert_eq!(want.len(), 5, "the five rules of the RFC's table");
    let threats = |uuid: &str| {
        objective_threats(
            index.objects["objective"][uuid]
                .root()
                .expect("the objective loads"),
        )
    };
    for (rule, want) in want {
        let got = &coverage[rule.as_str()];
        assert_eq!(
            got.direct,
            want["direct"].as_str().expect("direct"),
            "{rule}"
        );
        assert_eq!(got.scope.as_deref(), want["scope"].as_str(), "{rule} scope");
        assert_eq!(got.signals, strings(&want["signals"]), "{rule} signals");
        assert_eq!(
            threats(&got.direct),
            strings(&want["direct_threats"]),
            "{rule} direct threats"
        );
        let indirect = want["indirect"].as_array().expect("a list");
        assert_eq!(got.indirect.len(), indirect.len(), "{rule}");
        for (got, want) in got.indirect.iter().zip(indirect) {
            assert_eq!(
                got.objective,
                want["objective"].as_str().expect("objective")
            );
            assert_eq!(
                got.reason.as_str(),
                want["reason"].as_str().expect("reason"),
                "{rule} {}",
                got.objective
            );
            assert_eq!(got.via, strings(&want["via"]), "{rule} {}", got.objective);
            assert_eq!(
                threats(&got.objective),
                strings(&want["threats"]),
                "{rule} {} threats",
                got.objective
            );
        }
    }
}

#[test]
fn coverage_output_is_the_specs_coverage_with_each_indirect_objectives_threats() {
    let expected = expected();
    let workspace = open("valid");
    let want = expected["valid"]["coverage"]
        .as_object()
        .expect("a mapping");
    // Asked in reverse index order, with an unknown rule between: the answer
    // keeps the order asked and leaves out what covers nothing.
    let mut asked: Vec<&str> = want.keys().map(String::as_str).collect();
    asked.reverse();
    asked.insert(2, "00000000-0000-4000-8003-0000000009ff");
    let got = covered_objectives(workspace.index(), asked.iter().copied());
    assert_eq!(
        got.iter()
            .map(|rule| rule.rule.as_str())
            .collect::<Vec<_>>(),
        want.keys().rev().map(String::as_str).collect::<Vec<_>>()
    );
    for rule in &got {
        let want = &want[rule.rule.as_str()];
        assert_eq!(rule.direct, want["direct"].as_str().expect("direct"));
        assert_eq!(rule.scope.as_deref(), want["scope"].as_str());
        let indirect = want["indirect"].as_array().expect("a list");
        assert_eq!(rule.indirect.len(), indirect.len(), "{}", rule.rule);
        for (got, want) in rule.indirect.iter().zip(indirect) {
            assert_eq!(
                got.objective,
                want["objective"].as_str().expect("objective")
            );
            assert_eq!(
                got.reason.as_str(),
                want["reason"].as_str().expect("reason")
            );
            assert!(got.partial);
            assert_eq!(got.via, strings(&want["via"]));
            assert_eq!(got.threats, strings(&want["threats"]));
        }
    }
    // The same cover the whole-index derivation gives.
    let all = rule_coverage_index(workspace.index());
    for rule in &got {
        let whole = &all[rule.rule.as_str()];
        assert_eq!(rule.direct, whole.direct);
        assert_eq!(rule.scope, whole.scope);
        let objectives: Vec<&str> = rule.indirect.iter().map(|o| o.objective.as_str()).collect();
        assert_eq!(
            objectives,
            whole
                .indirect
                .iter()
                .map(|o| o.objective.as_str())
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn coverage_output_serialises_the_fields_the_json_documents() {
    let workspace = open("valid");
    let got = covered_objectives(workspace.index(), ["00000000-0000-4000-8003-000000000104"]);
    let json = serde_json::to_value(&got).expect("serialises");
    assert_eq!(
        json,
        serde_json::json!([{
            "rule": "00000000-0000-4000-8003-000000000104",
            "direct": "00000000-0000-4000-8002-000000000103",
            "scope": null,
            "indirect": [{
                "objective": "00000000-0000-4000-8002-000000000102",
                "reason": "owns",
                "partial": true,
                "via": [
                    "00000000-0000-4000-8099-000000000102",
                    "00000000-0000-4000-8099-000000000103"
                ],
                "threats": ["00000000-0000-4000-8001-000000000102"]
            }]
        }])
    );
}

#[test]
fn the_rules_implementing_each_signal_are_the_specs() {
    let expected = expected();
    let workspace = open("valid");
    let got = rules_by_signal(workspace.index());
    let want = expected["valid"]["implements"]
        .as_object()
        .expect("a mapping");
    assert_eq!(got.len(), want.len());
    for (signal, rules) in want {
        assert_eq!(got[signal.as_str()], sorted(strings(rules)), "{signal}");
    }
    // Exfiltration's own signal has no rule.
    assert!(got["00000000-0000-4000-8099-000000000104"].is_empty());
}

#[test]
fn the_invalid_workspace_has_the_library_of_first_occurrences_and_their_rules() {
    let workspace = open("invalid");
    let index = workspace.index();
    let got = rules_by_signal(index);
    // The rule whose `metadata.uuid` repeats Owner's Alpha signal names Owner, so it implements
    // both of Owner's signals; the rule with the upper-case model implements Alpha alone.
    let collision = "00000000-0000-4000-8099-00000000020a";
    let upper = "00000000-0000-4000-8003-000000000201";
    // The library is the first occurrence of each UUID: not Shadowed's signal (a threat uses it
    // first), not Redefinition's repeat of Beta.
    let mut want: Vec<(&str, Vec<&str>)> = vec![
        (
            "00000000-0000-4000-8099-00000000020a",
            vec![upper, collision],
        ),
        ("00000000-0000-4000-8099-000000000202", vec![collision]),
        ("00000000-0000-4000-8099-000000000203", vec![]),
        ("00000000-0000-4000-8099-000000000204", vec![]),
        ("00000000-0000-4000-8099-000000000206", vec![]),
    ];
    let got: Vec<(&str, Vec<&str>)> = got
        .iter()
        .map(|(signal, rules)| {
            (
                signal.as_str(),
                rules.iter().map(String::as_str).collect::<Vec<_>>(),
            )
        })
        .collect();
    let mut got = got;
    got.sort();
    want.sort();
    assert_eq!(got, want);
    // Each rule's coverage is the same as its resolution says.
    let coverage = rule_coverage_index(index);
    assert_eq!(
        coverage[upper].direct,
        "00000000-0000-4000-8002-000000000201"
    );
    assert_eq!(
        coverage[upper].scope.as_deref(),
        Some("00000000-0000-4000-8099-00000000020a")
    );
}

#[test]
fn an_objectives_bound_owners_are_its_misp_objective_relations() {
    // misp-1.0: threats ∪ the owners of the bound signals, never itself, ascending.
    let expected = expected();
    for name in ["valid", "invalid"] {
        let workspace = open(name);
        let index = workspace.index();
        for (uuid, relations) in expected[name]["misp_relations"]
            .as_object()
            .expect("a mapping")
        {
            let Some(objective) = index.objects["objective"].get(uuid.as_str()) else {
                continue;
            };
            let root = objective.root().expect("loads");
            let mut found = objective_threats(root);
            found.extend(bound_owners(root, index));
            found.sort();
            found.dedup();
            assert_eq!(found, strings(relations), "{name} {uuid}");
        }
    }
}

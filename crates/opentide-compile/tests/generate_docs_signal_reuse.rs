//! `generate docs` over the valid signal-reuse workspace of RFC 0011 (opentidehq/specifications
//! 3bcee5f, vendored under `tests/fixtures/specifications/signal-reuse/`): what an objective's
//! page says of the rules that cover it indirectly, the rules a signal's section lists, and the
//! coverage diagram's `reuse` edge.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a broken fixture is a failure")]

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use opentide_compile::generate::Output;
use opentide_compile::generate::docs::catalog::{Catalog, Scope};
use opentide_compile::generate::docs::facts::Environment as DeploymentFacts;
use opentide_compile::generate::docs::render::Pages;
use opentide_compile::generate::docs::vocab::Vocab;
use opentide_compile::generate::docs::{FlavorHints, Settings, index_pages, pages};
use opentide_compile::strategy::Statuses;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{OsFs, RootOptions, Workspace};

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        std::fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
    }
}

fn open() -> (tempfile::TempDir, Workspace) {
    let dir = tempfile::tempdir().unwrap();
    let ws = dunce::canonicalize(dir.path()).unwrap().join("ws");
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/signal-reuse/valid");
    for family in ["threats", "objectives", "rules"] {
        copy(&source.join(family), &ws.join("objects").join(family));
    }
    // The specification's rules carry no per-platform `status`, which opentide's rule model
    // requires of a block: add the one a page shows. Nothing else of the copies changes.
    for entry in std::fs::read_dir(ws.join("objects/rules")).unwrap() {
        let file = entry.unwrap().path();
        let text = std::fs::read_to_string(&file).unwrap();
        assert!(
            text.contains("  sentinel:\n    enabled: true\n"),
            "{}",
            file.display()
        );
        std::fs::write(
            &file,
            text.replace(
                "  sentinel:\n    enabled: true\n",
                "  sentinel:\n    enabled: true\n    status: STAGING\n",
            ),
        )
        .unwrap();
    }
    std::fs::create_dir_all(ws.join(".opentide/configurations")).unwrap();
    let options = RootOptions {
        repo: Some(ws.clone()),
        repo_root_env: Some(ws.clone()),
        tide_workspace_env: Some(ws.clone()),
        cwd: ws,
        ..RootOptions::default()
    };
    let workspace = Workspace::open(
        Arc::new(OsFs),
        opentide_workspace::Options { roots: options },
    )
    .unwrap();
    (dir, workspace)
}

fn render(workspace: &Workspace) -> BTreeMap<String, String> {
    let resolved = &workspace.configuration().resolved;
    let settings = Settings::resolve(
        resolved,
        workspace.root(),
        None,
        Some("generic"),
        &FlavorHints::default(),
    )
    .map_err(|error| error.detail)
    .unwrap();
    let catalog = Catalog::build(workspace.index(), Statuses::from_resolved(resolved))
        .map_err(|error| error.detail)
        .unwrap();
    let vocabularies = Vocabularies::bundled();
    let config = opentide_compile::config::Config::from_resolved(resolved).unwrap();
    let enabled = opentide_compile::plan::enabled(&config);
    let deployment = DeploymentFacts::read(
        &config,
        &enabled,
        &OsFs,
        workspace.root(),
        catalog.rules.iter().map(|record| record.uuid.as_str()),
    );
    let pages_of = Pages {
        catalog: &catalog,
        settings: &settings,
        vocab: Vocab::new(&vocabularies),
        deployment: &deployment,
    };
    let (mut outputs, _) = pages(&pages_of, &Scope::ALL, None)
        .map_err(|error| error.detail)
        .unwrap();
    outputs.extend(
        index_pages(&pages_of)
            .map_err(|error| error.detail)
            .unwrap(),
    );
    outputs
        .into_iter()
        .map(|Output { path, bytes }| {
            (
                path.strip_prefix(workspace.root())
                    .unwrap()
                    .to_string_lossy()
                    .into_owned(),
                String::from_utf8(bytes).unwrap(),
            )
        })
        .collect()
}

/// The table rows (not the header) under `## heading`, `None` when the page has no such section.
fn rows(page: &str, heading: &str) -> Option<Vec<String>> {
    let (_, rest) = page.split_once(&format!("\n## {heading}\n"))?;
    let section = rest.split("\n## ").next().unwrap();
    Some(
        section
            .lines()
            .filter(|line| line.starts_with("| ") && !line.starts_with("| ---"))
            .skip(1)
            .map(str::to_owned)
            .collect(),
    )
}

fn pages_of_valid() -> BTreeMap<String, String> {
    let (_dir, workspace) = open();
    render(&workspace)
}

const RULE_CREDENTIAL: &str = "[Rule On Credential Access](../rules/rule-on-credential-access.md)";
const RULE_LATERAL: &str = "[Rule On Lateral Movement](../rules/rule-on-lateral-movement.md)";
const RULE_PRIVILEGE: &str =
    "[Rule On Privilege Escalation](../rules/rule-on-privilege-escalation.md)";
const RULE_LOGON: &str = "[Rule On Suspicious Logon](../rules/rule-on-suspicious-logon.md)";
const RULE_REMOTE: &str =
    "[Rule On Remote Service Logon](../rules/rule-on-remote-service-logon.md)";
const LOGON: &str = "[Suspicious logon](credential-access.md#suspicious-logon)";
const REMOTE: &str = "[Remote service logon](lateral-movement.md#remote-service-logon)";
const TOKEN: &str = "[Token manipulation](privilege-escalation.md#token-manipulation)";

#[test]
fn an_objective_page_lists_the_rules_that_cover_it_indirectly_with_reason_and_signals() {
    let written = pages_of_valid();
    let page = |name: &str| written[&format!("docs/objectives/{name}.md")].as_str();
    // The RFC's table, objective by objective (expected.json's indirect lists, inverted).
    assert_eq!(
        rows(page("credential-access"), "Indirect coverage").unwrap(),
        [format!("| {RULE_LATERAL} | `owns` | {LOGON} |")]
    );
    assert_eq!(
        rows(page("lateral-movement"), "Indirect coverage").unwrap(),
        [
            format!("| {RULE_CREDENTIAL} | `shares` | {LOGON} |"),
            format!("| {RULE_PRIVILEGE} | `owns` | {REMOTE}, {TOKEN} |"),
            format!("| {RULE_LOGON} | `shares` | {LOGON} |"),
        ]
    );
    assert_eq!(
        rows(page("privilege-escalation"), "Indirect coverage").unwrap(),
        [
            format!("| {RULE_LATERAL} | `owns` | {REMOTE}, {TOKEN} |"),
            format!("| {RULE_REMOTE} | `shares` | {REMOTE} |"),
        ]
    );
    assert_eq!(
        rows(page("exfiltration"), "Indirect coverage").unwrap(),
        [
            format!("| {RULE_CREDENTIAL} | `shares` | {LOGON} |"),
            format!("| {RULE_LATERAL} | `shares` | {LOGON} |"),
            format!("| {RULE_LOGON} | `shares` | {LOGON} |"),
        ]
    );
    // It says the cover is partial, and what each reason means.
    assert!(
        page("exfiltration")
            .contains("Partial coverage: these rules implement signals this objective includes"),
        "{}",
        page("exfiltration")
    );
}

#[test]
fn an_objective_page_names_the_signals_it_reuses_and_their_owner() {
    let written = pages_of_valid();
    let page = |name: &str| written[&format!("docs/objectives/{name}.md")].as_str();
    let credential = "[Credential Access](credential-access.md)";
    assert_eq!(
        rows(page("exfiltration"), "Reused signals").unwrap(),
        [format!("| {LOGON} | {credential} |")]
    );
    assert_eq!(
        rows(page("lateral-movement"), "Reused signals").unwrap(),
        [
            format!("| {LOGON} | {credential} |"),
            format!("| {TOKEN} | [Privilege Escalation](privilege-escalation.md) |"),
        ]
    );
    // An objective that binds nothing has no such section.
    assert_eq!(rows(page("credential-access"), "Reused signals"), None);
}

#[test]
fn a_signal_is_implemented_by_the_rules_of_the_objectives_that_bind_it() {
    let written = pages_of_valid();
    let credential = written["docs/objectives/credential-access.md"].as_str();
    // `Suspicious logon`: every rule whose signals include it (RFC 0011, "Coverage"): the rule
    // of Lateral Movement, which binds it, the rule of its owner and the rule that names it.
    assert!(
        credential.contains(&format!(
            "- **Implemented by:** {RULE_LATERAL}, {RULE_CREDENTIAL}, {RULE_LOGON}\n"
        )),
        "{credential}"
    );
    let privilege = written["docs/objectives/privilege-escalation.md"].as_str();
    assert!(
        privilege.contains(&format!(
            "- **Implemented by:** {RULE_LATERAL}, {RULE_PRIVILEGE}\n"
        )),
        "{privilege}"
    );
    // Exfiltration's own signal has no rule, and the page says so.
    let exfiltration = written["docs/objectives/exfiltration.md"].as_str();
    assert!(exfiltration.contains("- **Implemented by:** *no rule yet*\n"));
    assert!(
        exfiltration
            .contains("1 of 1 signal has no implementing rule yet: *Large outbound transfer*.")
    );
}

#[test]
fn the_coverage_diagram_labels_a_binding_reuse_and_nothing_else() {
    let written = pages_of_valid();
    let exfiltration = written["docs/objectives/exfiltration.md"].as_str();
    // Bound signal: labelled `reuse`; its own: plain.
    assert!(
        exfiltration.contains("    obj1 -->|\"reuse\"| sig1\n"),
        "{exfiltration}"
    );
    assert!(
        exfiltration.contains("    obj1 --> sig2\n"),
        "{exfiltration}"
    );
    assert_eq!(exfiltration.matches("-->|").count(), 1, "{exfiltration}");
    // The owner's page draws its signal plain.
    let credential = written["docs/objectives/credential-access.md"].as_str();
    assert!(credential.contains("    obj1 --> sig1\n"), "{credential}");
    assert!(!credential.contains("-->|"), "{credential}");
}

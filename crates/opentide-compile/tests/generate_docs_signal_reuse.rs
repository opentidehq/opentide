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
use opentide_compile::generate::docs::catalog::{Catalog, Record, Scope};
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
    open_with(|_| {})
}

/// [`open`], after `edit` changed the workspace's files (given its root).
fn open_with(edit: impl FnOnce(&Path)) -> (tempfile::TempDir, Workspace) {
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
    edit(&ws);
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
    // of its owner, the rule of Lateral Movement, which binds it, and the rule that names it, by
    // rule name (their UUIDs run the other way: Lateral Movement's rule comes first).
    assert!(
        credential.contains(&format!(
            "- **Implemented by:** {RULE_CREDENTIAL}, {RULE_LATERAL}, {RULE_LOGON}\n"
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

/// The table rows (not the header) under `### heading`, `None` when the page has no such section.
fn sub_rows(page: &str, heading: &str) -> Option<Vec<String>> {
    let (_, rest) = page.split_once(&format!("\n### {heading}\n"))?;
    let section = rest.split("\n##").next().unwrap();
    Some(
        section
            .lines()
            .filter(|line| line.starts_with("| ") && !line.starts_with("| ---"))
            .skip(1)
            .map(str::to_owned)
            .collect(),
    )
}

const LOGON_FROM_RULES: &str =
    "[Suspicious logon](../objectives/credential-access.md#suspicious-logon)";
const REMOTE_FROM_RULES: &str =
    "[Remote service logon](../objectives/lateral-movement.md#remote-service-logon)";
const TOKEN_FROM_RULES: &str =
    "[Token manipulation](../objectives/privilege-escalation.md#token-manipulation)";
const CREDENTIAL_THEFT: &str = "[Credential Theft](../threats/credential-theft.md)";

#[test]
fn a_rule_page_lists_the_objectives_it_covers_indirectly_with_reason_signals_and_threats() {
    let written = pages_of_valid();
    let page = |name: &str| written[&format!("docs/rules/{name}.md")].as_str();
    // The RFC's table, rule by rule (expected.json's `coverage`).
    assert_eq!(
        sub_rows(page("rule-on-lateral-movement"), "Indirect coverage").unwrap(),
        [
            format!(
                "| [Credential Access](../objectives/credential-access.md) | `owns` | {LOGON_FROM_RULES} | {CREDENTIAL_THEFT} |"
            ),
            format!(
                "| [Privilege Escalation](../objectives/privilege-escalation.md) | `owns` | {REMOTE_FROM_RULES}, {TOKEN_FROM_RULES} | [Token Abuse](../threats/token-abuse.md) |"
            ),
            format!(
                "| [Exfiltration](../objectives/exfiltration.md) | `shares` | {LOGON_FROM_RULES} | [Data Theft](../threats/data-theft.md), {CREDENTIAL_THEFT} |"
            ),
        ]
    );
    // A rule on the shared signal: its objective directly, and the objectives that bind it.
    assert_eq!(
        sub_rows(page("rule-on-suspicious-logon"), "Indirect coverage").unwrap(),
        [
            format!(
                "| [Lateral Movement](../objectives/lateral-movement.md) | `shares` | {LOGON_FROM_RULES} | [Lateral Spread](../threats/lateral-spread.md) |"
            ),
            format!(
                "| [Exfiltration](../objectives/exfiltration.md) | `shares` | {LOGON_FROM_RULES} | [Data Theft](../threats/data-theft.md), {CREDENTIAL_THEFT} |"
            ),
        ]
    );
    // The walk stops at S: Privilege Escalation's rule covers Lateral Movement, not Credential
    // Access (which only Lateral Movement's signals reach).
    let privilege = sub_rows(page("rule-on-privilege-escalation"), "Indirect coverage").unwrap();
    assert_eq!(privilege.len(), 1, "{privilege:?}");
    assert!(
        privilege[0].starts_with("| [Lateral Movement]"),
        "{privilege:?}"
    );
    // It says the cover is partial, and what each reason means.
    assert!(
        page("rule-on-lateral-movement").contains(
            "Partial coverage: this rule implements signals that other objectives include"
        )
    );
}

#[test]
fn a_rule_page_has_the_indirect_coverage_section_only_with_a_row() {
    let written = pages_of_valid();
    let mut with = 0;
    for (path, page) in &written {
        if !path.starts_with("docs/rules/rule-") {
            continue;
        }
        let has_section = page.contains("\n### Indirect coverage\n");
        let has_row = page.contains("| Objective | Reason | Through signals | Threats (partial) |");
        assert_eq!(has_section, has_row, "{path}");
        with += usize::from(has_section);
    }
    // All five rules of the workspace cover another objective through a shared signal.
    assert_eq!(with, 5);
}

#[test]
fn a_rules_diagram_draws_its_signals_and_marks_the_other_objectives_threats_partial() {
    let written = pages_of_valid();
    let lateral = written["docs/rules/rule-on-lateral-movement.md"].as_str();
    // The direct path: objective, each signal it includes (reused ones labelled), the rule.
    for edge in [
        "    thr1 --> obj1\n",
        "    obj1 -->|\"reuse\"| sig1\n",
        "    sig1 --> rul1\n",
        "    obj1 --> sig2\n",
        "    sig2 --> rul1\n",
        "    obj1 -->|\"reuse\"| sig3\n",
        "    sig3 --> rul1\n",
        // The other objectives: the signals they are covered through, their threats partial.
        "    thr2 -->|\"partial\"| obj2\n",
        "    obj2 --> sig1\n",
        "    thr3 -->|\"partial\"| obj3\n",
        "    obj3 --> sig3\n",
        "    thr4 -->|\"partial\"| obj4\n",
        "    obj4 -->|\"reuse\"| sig1\n",
    ] {
        assert!(lateral.contains(edge), "{edge}\n{lateral}");
    }
    // The rule's own objective is not marked partial.
    assert_eq!(lateral.matches("|\"partial\"|").count(), 4, "{lateral}");
    // The page of a rule with no indirect coverage draws none.
    let exfiltration = written["docs/objectives/exfiltration.md"].as_str();
    assert!(!exfiltration.contains("partial"), "{exfiltration}");
}

/// A rule name that holds a line break and a block marker stays one line of text in a signal's
/// "Implemented by" list, where every rule that implements the signal is named (RFC 0011).
#[test]
fn a_rule_name_with_a_line_break_is_one_line_in_the_implemented_by_list() {
    let (_dir, workspace) = open_with(|ws| {
        let file = ws.join("objects/rules/lateral-movement-rule.yaml");
        let text = std::fs::read_to_string(&file).unwrap();
        std::fs::write(
            &file,
            text.replacen(
                "name: Rule On Lateral Movement",
                "name: \"Lateral\\n# Heading\\n- item\"",
                1,
            ),
        )
        .unwrap();
    });
    let written = render(&workspace);
    let credential = &written["docs/objectives/credential-access.md"];
    let line = credential
        .lines()
        .find(|line| line.starts_with("- **Implemented by:**"))
        .unwrap();
    assert!(line.contains("Lateral # Heading - item"), "{line}");
    assert!(!credential.contains("\n# Heading"), "{credential}");
}

/// The rule lists of a signal, in its section, in its summary row and in the diagram, are in the
/// catalogue's order: by rule name, not by UUID.
#[test]
fn a_signal_s_rules_are_listed_by_rule_name_whatever_their_uuids() {
    let written = pages_of_valid();
    let credential = written["docs/objectives/credential-access.md"].as_str();
    // The summary row of `Suspicious logon`.
    let row = credential
        .lines()
        .find(|line| line.starts_with("| [Suspicious logon]"))
        .unwrap();
    let at = |rule: &str| row.find(rule).unwrap_or_else(|| panic!("{rule} in {row}"));
    assert!(
        at(RULE_CREDENTIAL) < at(RULE_LATERAL) && at(RULE_LATERAL) < at(RULE_LOGON),
        "{row}"
    );
    // The diagram numbers them in that order too.
    for edge in [
        "rul1[\"Rule On Credential Access\"]",
        "rul2[\"Rule On Lateral Movement\"]",
        "rul3[\"Rule On Suspicious Logon\"]",
    ] {
        assert!(credential.contains(edge), "{edge}\n{credential}");
    }
}

/// The fixture's credential objective, under a UUID with letters, in capitals as the rules and
/// the other objectives write it: the page of a rule that covers it indirectly links to it.
#[test]
fn an_indirect_objective_is_linked_whatever_the_case_of_its_uuid() {
    let lower = "00000000-0000-4000-8002-00000000010a";
    let (_dir, workspace) = open_with(|ws| {
        for family in ["objectives", "rules"] {
            for entry in std::fs::read_dir(ws.join("objects").join(family)).unwrap() {
                let file = entry.unwrap().path();
                let text = std::fs::read_to_string(&file).unwrap();
                std::fs::write(
                    &file,
                    text.replace(
                        "00000000-0000-4000-8002-000000000101",
                        &lower.to_uppercase(),
                    ),
                )
                .unwrap();
            }
        }
    });
    let written = render(&workspace);
    let rule = written["docs/rules/rule-on-lateral-movement.md"].as_str();
    let row = sub_rows(rule, "Indirect coverage")
        .unwrap()
        .into_iter()
        .find(|row| row.contains("Credential Access"))
        .unwrap_or_else(|| panic!("{rule}"));
    assert_eq!(
        row,
        format!(
            "| [Credential Access](../objectives/credential-access.md) | `owns` | {LOGON_FROM_RULES} | {CREDENTIAL_THEFT} |"
        ),
        "{rule}"
    );
}

/// A signal defined again in another objective (a `duplicate_id` copy) is not the library's: a
/// binding is linked to the definition the library holds, whatever the catalogue's order.
#[test]
fn a_bound_signal_is_linked_to_the_library_s_definition_not_a_copy() {
    let (_dir, workspace) = open_with(|ws| {
        // The copy sorts first in the catalogue (by name) and last in the index.
        let file = ws.join("objects/objectives/privilege-escalation.yaml");
        let text = std::fs::read_to_string(&file).unwrap();
        let text = text.replacen("name: Privilege Escalation", "name: AAA Copy Holder", 1);
        let text = text.replacen(
            "  signals:\n",
            "  signals:\n    - name: Duplicate logon\n      uuid: 00000000-0000-4000-8099-000000000101\n      \
             description: A copy\n      severity: High\n      methodology: analytics\n      \
             entities:\n        - Host::Hostname\n      data:\n        availability: Complete\n        requirements: Logs\n",
            1,
        );
        std::fs::write(&file, text).unwrap();
    });
    let written = render(&workspace);
    let exfiltration = written["docs/objectives/exfiltration.md"].as_str();
    assert_eq!(
        rows(exfiltration, "Reused signals").unwrap()[0],
        format!("| {LOGON} | [Credential Access](credential-access.md) |"),
        "{exfiltration}"
    );
    let rule = written["docs/rules/rule-on-lateral-movement.md"].as_str();
    assert!(
        sub_rows(rule, "Indirect coverage").unwrap()[0].contains(LOGON_FROM_RULES),
        "{rule}"
    );
}

/// Gives the credential-access threat and objective UUIDs with letters (`...10a`), then, when
/// `upper`, writes every reference to an object (`detection_model`, an objective's `threats`) in
/// capitals; the objects' own `metadata.uuid` stay lower case.
fn with_references(upper: bool) -> impl FnOnce(&Path) {
    move |ws: &Path| {
        for family in ["threats", "objectives", "rules"] {
            for entry in std::fs::read_dir(ws.join("objects").join(family)).unwrap() {
                let file = entry.unwrap().path();
                let text = std::fs::read_to_string(&file).unwrap();
                let text = text
                    .replace("-8001-000000000101", "-8001-00000000010a")
                    .replace("-8002-000000000101", "-8002-00000000010a");
                let text: String = text
                    .lines()
                    .map(|line| {
                        let trimmed = line.trim_start();
                        let reference = trimmed.starts_with("detection_model: 0")
                            || trimmed.starts_with("- 00000000-0000-4000-8001-")
                            || trimmed.starts_with("- 00000000-0000-4000-8002-");
                        if upper && reference {
                            // The value only: the key stays as it is.
                            let (key, value) = line.split_at(line.find("00000000").unwrap());
                            format!("{key}{}\n", value.to_uppercase())
                        } else {
                            format!("{line}\n")
                        }
                    })
                    .collect();
                std::fs::write(&file, text).unwrap();
            }
        }
    }
}

/// A reference to an object names it in any case (RFC 0011, #4071): the pages of a workspace whose
/// `detection_model` and `threats` entries are in capitals are the pages of the same workspace
/// written in lower case, with every link, count and diagram edge resolved to the object.
#[test]
fn a_reference_in_capitals_renders_the_pages_of_one_in_lower_case() {
    let (_lower_dir, lower) = open_with(with_references(false));
    let (_upper_dir, upper) = open_with(with_references(true));
    let lower = render(&lower);
    let upper = render(&upper);
    assert_eq!(
        upper.keys().collect::<Vec<_>>(),
        lower.keys().collect::<Vec<_>>()
    );
    for (path, page) in &lower {
        assert_eq!(&upper[path], page, "{path}");
    }
    // And the rule that names the credential objective in capitals is its page's implementer.
    let credential = &upper["docs/objectives/credential-access.md"];
    assert!(
        credential.contains("rule-on-credential-access.md"),
        "{credential}"
    );
}

/// The catalogue the docs are generated from, for `workspace`.
fn catalog_of(workspace: &Workspace) -> Catalog<'_> {
    Catalog::build(
        workspace.index(),
        Statuses::from_resolved(&workspace.configuration().resolved),
    )
    .map_err(|error| error.detail)
    .unwrap()
}

/// Puts blanks around the `detection_model` of the rules in `names`, which only a quoted value
/// can have.
fn padded(names: &'static [&'static str]) -> impl FnOnce(&Path) {
    move |ws: &Path| {
        for name in names {
            let file = ws.join(format!("objects/rules/{name}.yaml"));
            let text = std::fs::read_to_string(&file).unwrap();
            let (head, value) = text.split_once("\ndetection_model: ").unwrap();
            let (value, tail) = value.split_once('\n').unwrap();
            std::fs::write(
                &file,
                format!("{head}\ndetection_model: ' {value} '\n{tail}"),
            )
            .unwrap();
        }
    }
}

/// An objective's overview counts the rules that implement one of its signals and those that
/// implement it as a whole, which are all it has while it lists no signal.
#[test]
fn an_objective_counts_the_rules_that_name_it_or_one_of_its_signals() {
    let counted = |workspace: &Workspace, name: &str| -> String {
        let pages = render(workspace);
        let mut lines = pages[&format!("docs/objectives/{name}.md")].lines();
        let row = lines.find(|line| line.starts_with("| Detection rules"));
        row.unwrap().to_owned()
    };
    let (_dir, workspace) = open();
    let three = "| Detection rules | 3 rules |";
    assert_eq!(counted(&workspace, "credential-access"), three);
    let (_dir, workspace) = open_with(|ws| {
        let edit = |name: &str, edited: &dyn Fn(&str) -> String| {
            let file = ws.join("objects").join(name);
            let text = std::fs::read_to_string(&file).unwrap();
            std::fs::write(&file, edited(&text)).unwrap();
        };
        edit("objectives/exfiltration.yaml", &|text| {
            let (body, _) = text.split_once("  signals:\n").unwrap();
            format!("{body}  signals: []\n")
        });
        edit("rules/credential-access-rule.yaml", &|text| {
            text.replace(CREDENTIAL, EXFILTRATION)
        });
    });
    let one = "| Detection rules | 1 rule |";
    assert_eq!(counted(&workspace, "exfiltration"), one);
}

/// The catalogue's lookups by technique and by objective list, in its order, the rules a scan of
/// every rule finds: a technique in any case covers its sub-techniques, an unknown or empty one
/// nothing, and an objective is named by the rules that implement it as a whole.
#[test]
fn the_catalogue_finds_rules_by_technique_and_objective_as_a_scan_does() {
    let (_dir, workspace) = open();
    let catalog = catalog_of(&workspace);
    let uuids = |rules: Vec<&Record>| -> Vec<String> {
        rules.iter().map(|rule| rule.uuid.clone()).collect()
    };
    let mut asked: Vec<String> = vec![String::new(), "T0000".to_owned()];
    for rule in &catalog.rules {
        for id in catalog.rule_techniques(&rule.uuid) {
            asked.push(id.clone());
            asked.push(format!(" {} ", id.to_lowercase()));
            asked.push(id.split('.').next().unwrap().to_owned());
        }
    }
    let mut covered = 0;
    for technique in &asked {
        let scanned: Vec<&Record> = catalog
            .rules
            .iter()
            .filter(|rule| {
                catalog
                    .rule_techniques(&rule.uuid)
                    .iter()
                    .any(|id| opentide_schema::vocab::technique::covers(technique, id))
            })
            .collect();
        covered += scanned.len();
        assert_eq!(
            uuids(catalog.rules_covering(technique)),
            uuids(scanned),
            "{technique:?}"
        );
    }
    assert!(covered > 0, "no rule of the workspace covers a technique");
    let naming = |objective: &str| uuids(catalog.rules_naming(objective).collect());
    let whole = naming(CREDENTIAL);
    assert_eq!(whole.len(), 1, "{whole:?}");
    assert_eq!(naming(&CREDENTIAL.to_uppercase()), whole);
    assert_eq!(naming(SHARED_SIGNAL), Vec::<String>::new());
}

const SHARED_SIGNAL: &str = "00000000-0000-4000-8099-000000000101";
const CREDENTIAL: &str = "00000000-0000-4000-8002-000000000101";
const EXFILTRATION: &str = "00000000-0000-4000-8002-000000000104";

/// A reference is never trimmed (RFC 0011, #4071): a rule whose `detection_model` has blanks
/// around the UUID of an objective or of a signal names neither, so the catalogue the docs are
/// generated from lists it as the implementer of no signal and as covering no objective,
/// directly or indirectly, and no lookup of a UUID with blanks around it finds a signal, an
/// objective or the rules that cover it. (A page cannot show it: such a rule is refused by the
/// generation, as `validate` reports it.)
#[test]
fn a_padded_detection_model_is_no_coverage_in_the_catalogue() {
    let (_plain_dir, plain) = open();
    let plain = catalog_of(&plain);
    let (_dir, workspace) = open_with(padded(&["credential-access-rule", "suspicious-logon-rule"]));
    let catalog = catalog_of(&workspace);
    let rule_of = |catalog: &Catalog<'_>, name: &str| {
        catalog
            .rules
            .iter()
            .find(|rule| rule.name == name)
            .unwrap()
            .uuid
            .clone()
    };
    let credential = rule_of(&plain, "Rule On Credential Access");
    let logon = rule_of(&plain, "Rule On Suspicious Logon");
    // Unpadded, the two rules implement the shared signal and cover the objectives that bind it.
    assert!(plain.rules_for_signal(SHARED_SIGNAL).contains(&credential));
    assert!(plain.rules_for_signal(SHARED_SIGNAL).contains(&logon));
    let indirect = |catalog: &Catalog<'_>, objective: &str| -> Vec<String> {
        catalog
            .indirect_rules(objective)
            .iter()
            .map(|covered| covered.rule.clone())
            .collect()
    };
    assert!(indirect(&plain, EXFILTRATION).contains(&credential));
    assert!(indirect(&plain, EXFILTRATION).contains(&logon));
    // Padded, they implement nothing and cover nothing indirectly.
    let implemented = catalog.rules_for_signal(SHARED_SIGNAL);
    assert!(!implemented.contains(&credential), "{implemented:?}");
    assert!(!implemented.contains(&logon), "{implemented:?}");
    let covered = indirect(&catalog, EXFILTRATION);
    assert!(!covered.contains(&credential), "{covered:?}");
    assert!(!covered.contains(&logon), "{covered:?}");
    assert!(
        !catalog
            .rules_naming(CREDENTIAL)
            .any(|rule| rule.uuid == credential)
    );
    assert!(catalog.indirect_objectives(&credential).is_empty());
    assert!(catalog.indirect_objectives(&logon).is_empty());
    // A lookup is never trimmed either: the UUID with blanks around it is no signal, no
    // objective and no objective's coverage, in any case.
    for blanks in [
        format!(" {SHARED_SIGNAL} "),
        format!("\t{SHARED_SIGNAL}"),
        format!("{} ", SHARED_SIGNAL.to_uppercase()),
    ] {
        assert!(catalog.signal_any_case(&blanks).is_none(), "{blanks:?}");
        assert!(catalog.rules_for_signal(&blanks).is_empty(), "{blanks:?}");
    }
    for blanks in [format!(" {EXFILTRATION} "), format!("{EXFILTRATION}\n")] {
        assert!(catalog.objective_named(&blanks).is_none(), "{blanks:?}");
        assert!(catalog.indirect_rules(&blanks).is_empty(), "{blanks:?}");
        assert!(catalog.bound_signals(&blanks).is_empty(), "{blanks:?}");
    }
    assert!(catalog.signal_any_case(SHARED_SIGNAL).is_some());
    assert!(
        catalog
            .signal_any_case(&SHARED_SIGNAL.to_uppercase())
            .is_some()
    );
    assert!(catalog.objective_named(EXFILTRATION).is_some());
    assert!(
        !catalog.indirect_rules(EXFILTRATION).is_empty(),
        "the rule of Lateral Movement still covers it"
    );
}

/// Letters beyond ASCII are their own (RFC 0011): `X-É` and `x-é` are two UUIDs, so two
/// objectives that spell theirs so are two objects, each found by its own, and the catalogue
/// does not take one for the other as a Unicode lower case would.
#[test]
fn two_uuids_that_differ_in_a_letter_beyond_ascii_are_two_objects() {
    let (_dir, workspace) = open_with(|ws| {
        for family in ["objectives", "rules"] {
            for entry in std::fs::read_dir(ws.join("objects").join(family)).unwrap() {
                let file = entry.unwrap().path();
                let text = std::fs::read_to_string(&file).unwrap();
                std::fs::write(
                    &file,
                    text.replace(CREDENTIAL, "X-\u{c9}")
                        .replace(EXFILTRATION, "x-\u{e9}"),
                )
                .unwrap();
            }
        }
    });
    let catalog = catalog_of(&workspace);
    let named = |uuid: &str| {
        catalog
            .objective_named(uuid)
            .map(|record| record.name.as_str())
    };
    assert_eq!(named("X-\u{c9}"), Some("Credential Access"));
    assert_eq!(named("x-\u{e9}"), Some("Exfiltration"));
    // An ASCII capital is the small letter, a letter beyond ASCII is only itself.
    assert_eq!(named("x-\u{c9}"), Some("Credential Access"));
    assert_eq!(named("X-\u{e9}"), Some("Exfiltration"));
    assert_eq!(named("x-\u{c9}x"), None);
    // The indirect coverage of each is its own too.
    assert!(!catalog.indirect_rules("x-\u{e9}").is_empty());
    assert!(!catalog.indirect_rules("X-\u{e9}").is_empty());
    assert_eq!(
        catalog.indirect_rules("x-\u{e9}").len(),
        catalog.indirect_rules("X-\u{e9}").len()
    );
    assert!(catalog.indirect_rules("x-\u{e9}x").is_empty());
}

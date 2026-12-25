//! What a rule's exclusions leave in its MISP event (specifications
//! `specs/sharing.md` 1.6): an entry that names `tenants` and every `ticket`
//! are gone, an entry for every tenant stays, and `exclusions.toml` is never
//! exported, whether or not an entry of it targets the rule.

use std::sync::Arc;

use opentide_connectors::share::document::catalogue;
use opentide_connectors::share::event::build;
use opentide_workspace::{Options, OsFs, RootOptions, Workspace};

const RULE: &str = r#"name: Rule On Lateral Movement # reviewed

metadata:
  uuid: 00000000-0000-4000-8003-000000000101
  schema: rule::1.0
  version: 1
  created: "2026-12-13"
  modified: "2026-12-13"
  tlp: clear

description: "a rule"
status: PRODUCTION
severity: High

configurations:
  sentinel:
    enabled: true
    status: PRODUCTION
    flags: [network-scan]
    name: Rule On Lateral Movement
    query: SecurityEvent | take 1
    exclusions:
      - name: backups
        reason: Nightly backups
        owner: soc
        ticket: SEC-777
        match:
          - field: Account
            is: svc_backup
      # Contoso asked for this
      - name: contoso-build
        reason: Builds
        owner: contoso-it
        expires: 2027-03-01
        tenants: [contoso]
        match:
          - field: Computer
            is: build-01
    scheduling:
      frequency: PT1H
      lookback: PT2H
    alert:
      title: Rule On Lateral Movement
"#;

const FILE: &str = r#"schema = "exclusions.policy::1.0"

[[exclusions]]
name = "fabrikam-scanner"
reason = "The weekly scan"
owner = "fabrikam-it"
expires = 2027-03-01
[exclusions.conditions]
tenants = ["fabrikam"]
flags = ["network-scan"]
[[exclusions.match.sentinel]]
field = "Computer"
is = "scan-01"
"#;

#[test]
fn an_event_holds_no_tenant_s_exclusion() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let ws = std::fs::canonicalize(dir.path())
        .expect("it exists")
        .join("ws");
    let configurations = ws.join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).expect("creates");
    std::fs::create_dir_all(ws.join("objects/rules")).expect("creates");
    std::fs::write(ws.join("objects/rules/rule.yaml"), RULE).expect("writes");
    std::fs::write(configurations.join("exclusions.toml"), FILE).expect("writes");
    let workspace = Workspace::open(
        Arc::new(OsFs),
        Options {
            roots: RootOptions {
                repo: Some(ws.clone()),
                repo_root_env: Some(ws.clone()),
                tide_workspace_env: Some(ws.clone()),
                cwd: ws,
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens");
    // The file is read, and has the entry: its absence below is sharing's doing.
    let configuration =
        opentide_compile::config::Config::from_resolved(&workspace.configuration().resolved)
            .expect("the configuration reads");
    assert_eq!(configuration.exclusions.fault(), None);
    assert_eq!(configuration.exclusions.entries.len(), 1);

    let documents = catalogue(&workspace);
    let [document] = documents.as_slice() else {
        panic!("one object: {documents:?}");
    };
    assert_eq!(document.unshareable, None);
    let published = RULE.replace("        ticket: SEC-777\n", "").replace(
        RULE.split_once("      # Contoso")
            .and_then(|(_, rest)| rest.split_once("    scheduling:"))
            .map(|(entry, _)| format!("      # Contoso{entry}"))
            .expect("the entry")
            .as_str(),
        "",
    );
    assert_eq!(document.text, published);
    // The ledger's hash is of what is sent, so an event sent with the entry is sent again.
    assert_eq!(
        document.content_hash(),
        opentide_core::text::sha256_hex(published.as_bytes())
    );

    let event = build(document, &[]).event.expect("an event").to_compact();
    for kept in ["backups", "svc_backup", "# reviewed"] {
        assert!(event.contains(kept), "{kept}: {event}");
    }
    for private in [
        "ontoso", "build-01", "SEC-777", "abrikam", "scan-01", "weekly",
    ] {
        assert!(!event.contains(private), "{private}: {event}");
    }
}

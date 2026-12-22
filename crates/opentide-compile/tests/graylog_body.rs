//! `preview::graylog_body`: the event definition `opentide drift` reads a Graylog rule back with,
//! compiled for one tenant as a deploy compiles it.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::graylog::Version;
use opentide_compile::{Owned, Rule, preview};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8003-000000000061";

const TENANTS: &str = "[platform]\nenabled = true\n\n\
    [[tenants]]\nname = \"g\"\n[tenants.setup]\nurl = \"https://graylog.example/\"\n\
    token = \"$GRAYLOG_TOKEN\"\nstreams = [\"sysmon\"]\n\
    [tenants.setup.stream_ids]\nsysmon = \"65f0c0ffee0123456789abcd\"\n";

/// A Graylog rule whose query is `query` (none when empty).
fn rule_text(query: &str) -> String {
    let query = if query.is_empty() {
        String::new()
    } else {
        format!("    query: '{query}'\n")
    };
    format!(
        "name: A rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: A rule.\nconfigurations:\n  graylog:\n    status: STAGING\n    \
         name: G rule\n    schedule: {{every: 5m, window: 10m}}\n{query}"
    )
}

/// `graylog_body` of the rule with query `query` on `tenant`.
fn body(query: &str, tenant: &str) -> Option<opentide_core::json::Json> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", rule_text(query));
    fs.write(
        "/ws/.opentide/configurations/platforms/graylog.toml",
        TENANTS.to_owned(),
    );
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    preview::graylog_body(&cx, &rule, tenant, Version(7, 0, 0))
}

#[test]
fn a_rule_on_its_tenant_has_the_event_definition_a_deploy_sends() {
    let body = body("EventID:1", "g").unwrap();
    // Graylog 7 takes the definition as the `entity` of a share request.
    assert_eq!(
        body.get("share_request"),
        Some(&opentide_core::json::Json::Null)
    );
    let definition = body.get("entity").unwrap();
    assert_eq!(
        definition.get("title").and_then(|t| t.as_str()),
        Some("G rule")
    );
    assert_eq!(
        definition
            .get("config")
            .and_then(|c| c.get("query"))
            .and_then(|q| q.as_str()),
        Some("EventID:1")
    );
}

#[test]
fn a_tenant_the_platform_does_not_have_has_no_event_definition() {
    assert_eq!(body("EventID:1", "other"), None);
}

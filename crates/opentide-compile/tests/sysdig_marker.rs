//! The marker tag a Sysdig rule carries (sysdig-1.1, Tags and Pull-request
//! staging): `opentide_uuid:<uuid>`, last of the rule's tags, written even when
//! the block sets `tags`, and never on a tuning. The create bodies are the
//! specification's goldens (`fixtures/platforms/sysdig/`).
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace here opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::preview;
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn fixture(path: &str) -> String {
    let full = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/sysdig")
        .join(path);
    std::fs::read_to_string(full).unwrap()
}

/// The create body the dry run shows for the rule in *yaml* on the
/// specification's tenant `sysdig-eu3`, as JSON.
fn body_of(yaml: &str, uuid: &str, tenant_toml: &str) -> serde_json::Value {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", yaml.to_owned());
    fs.write(
        "/ws/.opentide/configurations/platforms/sysdig.toml",
        tenant_toml.to_owned(),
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
    let object = index.get("rule", uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let entry = preview::preview_on(
        &cx,
        &PlatformKey::new("sysdig"),
        &rule,
        &["sysdig-eu3".to_owned()],
    );
    let request: &Json = entry
        .get("api_request")
        .unwrap_or_else(|| panic!("no request: {}", entry.to_compact()));
    serde_json::from_str(&request.to_compact()).unwrap()
}

fn golden(name: &str) -> serde_json::Value {
    let text = fixture(name);
    let mut parsed: serde_json::Value = serde_json::from_str(&text).unwrap();
    parsed["body"].take()
}

#[test]
fn the_minimal_rule_is_the_specifications_create_body() {
    let body = body_of(
        &fixture("rule-sysdig-minimal-1.1.yaml"),
        "00000000-0000-4000-8003-000000000141",
        &fixture("tenant.toml"),
    );
    assert_eq!(body, golden("rule-sysdig-minimal-1.1.create.api.json"));
    assert_eq!(
        body["tags"],
        serde_json::json!([
            "maturity_stable",
            "managed_by_opentide",
            "opentide_uuid:00000000-0000-4000-8003-000000000141"
        ])
    );
}

#[test]
fn the_complete_rule_is_the_specifications_create_body_with_the_marker_last() {
    let body = body_of(
        &fixture("rule-sysdig-complete-1.1.yaml"),
        "00000000-0000-4000-8003-000000000140",
        &fixture("tenant.toml"),
    );
    // The block sets `tags`, and the marker is still written, after the
    // block's, the ATT&CK, the maturity and the tenant's tags.
    assert_eq!(
        body["tags"],
        serde_json::json!([
            "container",
            "shell",
            "T1059.004",
            "mitre_execution",
            "maturity_incubating",
            "managed_by_opentide",
            "opentide_uuid:00000000-0000-4000-8003-000000000140"
        ])
    );
    assert_eq!(body, golden("rule-sysdig-complete-1.1.create.api.json"));
}

#[test]
fn a_block_or_tenant_tag_cannot_move_the_marker() {
    let marker = "opentide_uuid:00000000-0000-4000-8003-000000000141";
    let yaml = fixture("rule-sysdig-minimal-1.1.yaml").replace(
        "    status: PRODUCTION\n",
        &format!("    status: PRODUCTION\n    tags: [\"{marker}\", first]\n"),
    );
    let tenant = fixture("tenant.toml").replace(
        "tags = [\"managed_by_opentide\"]",
        "tags = [\"managed_by_opentide\", \"opentide_uuid:00000000-0000-4000-8003-000000000141\"]",
    );
    let body = body_of(&yaml, "00000000-0000-4000-8003-000000000141", &tenant);
    assert_eq!(
        body["tags"],
        serde_json::json!(["first", "maturity_stable", "managed_by_opentide", marker])
    );
}

#[test]
fn a_tuning_carries_no_marker_and_no_tags() {
    let yaml = fixture("rule-sysdig-minimal-1.1.yaml").replace(
        "    status: PRODUCTION\n",
        "    status: PRODUCTION\n    append_to_rule: Netcat\n",
    );
    let body = body_of(
        &yaml,
        "00000000-0000-4000-8003-000000000141",
        &fixture("tenant.toml"),
    );
    assert_eq!(body["tags"], serde_json::json!([]));
    assert_eq!(body["details"]["append"], serde_json::json!(true));
}

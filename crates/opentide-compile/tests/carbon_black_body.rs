//! `preview::carbon_black_body`: the body `opentide drift` reads a Carbon
//! Black Cloud rule back with (#3726), compiled for one tenant as a deploy
//! compiles it.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{Owned, Rule, preview};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8005-0000000006e1";

const TENANTS: &str = "[platform]\nenabled = true\n\n\
    [[tenants]]\nname = \"t\"\n[tenants.setup]\nurl = \"https://cbc.example/\"\n\
    org_key = \"ORG\"\nwatchlist = \"Tenant List\"\n";

/// A Carbon Black Cloud rule whose block is `block`.
fn rule_text(block: &str) -> String {
    format!(
        "name: ' CB '\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
         description: A rule.\nconfigurations:\n  carbon_black_cloud:\n    status: \
         STAGING\n{block}"
    )
}

/// `carbon_black_body` of the rule with block `block` on `tenant`.
fn body(block: &str, tenant: &str) -> Option<String> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", rule_text(block));
    fs.write(
        "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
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
    preview::carbon_black_body(&cx, &rule, tenant).map(|body| body.to_compact())
}

#[test]
fn a_rule_on_its_tenant_has_the_body_a_deploy_hands_the_deployer() {
    assert_eq!(
        body("    query: process_name:cmd.exe\n", "t").as_deref(),
        Some(
            r#"{"description":"A rule.","name":"CB","query":"process_name:cmd.exe","report":"CB","severity":3,"tags":["STAGING"],"uuid":"00000000-0000-4000-8005-0000000006e1","watchlist":"Tenant List"}"#
        )
    );
}

#[test]
fn a_tenant_the_platform_does_not_have_has_no_body() {
    assert_eq!(body("    query: process_name:cmd.exe\n", "other"), None);
}

#[test]
fn a_block_with_no_query_compiles_to_no_body() {
    assert_eq!(body("", "t"), None);
}

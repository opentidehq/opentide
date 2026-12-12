//! The dry run's Exabeam entry (`preview_planned`, `preview`): the create
//! request a deploy sends each tenant the run reaches, by name, beside
//! `api_request`; with no tenant, the request compiled without one.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::{Json, Owned, Rule, preview};
use opentide_schema::platforms::PlatformKey;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const UUID: &str = "00000000-0000-4000-8003-000000000071";

fn fixture(name: &str) -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/exabeam");
    std::fs::read_to_string(dir.join(name)).unwrap()
}

fn workspace() -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/objects/rules/r.yaml",
        fixture("rule-exabeam-threshold-1.0.yaml"),
    );
    fs.write(
        "/ws/.opentide/configurations/platforms/exabeam.toml",
        fixture("tenant.toml"),
    );
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

fn entry(tenants: &[&str]) -> Json {
    let workspace = workspace();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenants: Vec<String> = tenants.iter().map(|name| (*name).to_owned()).collect();
    preview::preview_planned(&cx, &PlatformKey::new("exabeam"), &rule, &tenants, &|_| {
        None
    })
}

fn data(value: &Json) -> serde_json::Value {
    serde_json::to_value(value).unwrap()
}

#[test]
fn a_tenant_has_the_create_request_a_deploy_sends_it() {
    let shown = entry(&["exabeam-eu"]);
    assert_eq!(shown.get("uuid").and_then(Json::as_str), Some(UUID));
    assert_eq!(
        shown.get("tenant").and_then(Json::as_str),
        Some("exabeam-eu")
    );
    let golden: serde_json::Value =
        serde_json::from_str(&fixture("rule-exabeam-threshold-1.0.create.api.json")).unwrap();
    assert_eq!(data(shown.get("api_request").unwrap()), golden);
    let bodies = shown.get("bodies").unwrap().as_object().unwrap();
    assert_eq!(bodies.keys().collect::<Vec<_>>(), ["exabeam-eu"]);
    assert_eq!(data(&bodies["exabeam-eu"]), golden);
}

#[test]
fn a_run_that_reaches_no_tenant_shows_the_request_compiled_without_one() {
    let shown = entry(&[]);
    assert!(shown.get("bodies").is_none(), "{shown:?}");
    let request = data(shown.get("api_request").unwrap());
    assert_eq!(request["method"], "POST", "{request}");
    assert_eq!(
        request["body"]["name"], "Password spraying from outside the network",
        "{request}"
    );
}

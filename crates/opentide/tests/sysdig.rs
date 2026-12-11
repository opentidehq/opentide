//! A Sysdig tenant's snapshot read through the facade (#3452):
//! `Workspace::sysdig_tenants` and `Workspace::sysdig_snapshot`, and the
//! error each broken snapshot maps to.

#![cfg(feature = "workspace")]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide::{Error, Workspace};

const META: &str =
    r#"{"taken": "2026-12-10T00:00:00Z", "tenant": "eu3", "url": "https://sysdig.invalid"}"#;
const POLICIES: &str = r#"[{"enabled": true, "id": 12, "managed": false, "name": "Runtime", "type": "falco"},
    {"enabled": false, "id": 40, "managed": true, "name": "Okta", "type": "okta"}]"#;
const RULES: &str = r#"[{"ids": [3, 4], "name": "Shell", "source": "syscall", "tunings": [4]}]"#;
const MACROS: &str = r#"[{"condition": "x", "name": "m"}]"#;
const LISTS: &str = r#"[{"items": ["bash"], "name": "shells"}]"#;

fn file(tenant: &str, name: &str) -> String {
    format!(".opentide/catalogs/sysdig/{tenant}/{name}")
}

fn workspace(files: &[(String, &str)]) -> Workspace {
    let mut all: Vec<(String, String)> = vec![("objects/.keep".into(), String::new())];
    all.extend(
        files
            .iter()
            .map(|(path, text)| (path.clone(), (*text).to_owned())),
    );
    Workspace::from_files("/ws", all).unwrap()
}

fn complete(tenant: &str) -> Vec<(String, &'static str)> {
    vec![
        (file(tenant, "meta.json"), META),
        (file(tenant, "policies.json"), POLICIES),
        (file(tenant, "rules.json"), RULES),
        (file(tenant, "macros.json"), MACROS),
        (file(tenant, "lists.json"), LISTS),
    ]
}

#[test]
fn a_snapshot_reads_back_with_its_meta_and_its_parts() {
    let mut files = complete("eu3");
    files.extend(complete("lab"));
    let ws = workspace(&files);
    assert_eq!(ws.sysdig_tenants(), ["eu3", "lab"]);
    let synced = ws.sysdig_snapshot("eu3").unwrap().unwrap();
    assert_eq!(synced.meta.tenant, "eu3");
    assert_eq!(synced.meta.url, "https://sysdig.invalid");
    let custom: Vec<i64> = synced
        .snapshot
        .policies
        .iter()
        .filter(|policy| !policy.managed)
        .map(|policy| policy.id)
        .collect();
    assert_eq!(custom, [12]);
    assert_eq!(synced.snapshot.rule("Shell").unwrap().tunings, [4]);
    assert_eq!(synced.snapshot.macros[0].condition, "x");
    assert_eq!(synced.snapshot.lists[0].items, ["bash"]);
    // It serialises as the files read: meta beside the parts.
    let json = serde_json::to_value(&synced).unwrap();
    assert_eq!(json["meta"]["taken"], "2026-12-10T00:00:00Z");
    assert_eq!(json["policies"][1]["type"], "okta");
    assert_eq!(json["rules"][0]["ids"], serde_json::json!([3, 4]));
}

#[test]
fn a_meta_url_with_credentials_reads_back_without_them() {
    let mut files = complete("eu3");
    files[0].1 =
        r#"{"taken": "2026-12-10T00:00:00Z", "tenant": "eu3", "url": "https://u:p@host/?q"}"#;
    let synced = workspace(&files).sysdig_snapshot("eu3").unwrap().unwrap();
    assert_eq!(synced.meta.url, "https://host");
    let json = serde_json::to_string(&synced).unwrap();
    assert!(!json.contains("u:p"), "{json}");
}

#[test]
fn a_tenant_without_a_snapshot_is_none() {
    let ws = workspace(&[]);
    assert!(ws.sysdig_tenants().is_empty());
    assert_eq!(ws.sysdig_snapshot("eu3").unwrap(), None);
}

#[test]
fn a_folder_without_meta_json_is_not_a_tenant() {
    let mut files = complete("eu3");
    files.push((file("stale", "policies.json"), "[]"));
    let ws = workspace(&files);
    assert_eq!(ws.sysdig_tenants(), ["eu3"]);
    assert_eq!(ws.sysdig_snapshot("stale").unwrap(), None);
}

#[test]
fn each_broken_snapshot_maps_to_its_error() {
    // A tenant that cannot name a folder: a usage error.
    let ws = workspace(&complete("eu3"));
    let error = ws.sysdig_snapshot("../eu3").unwrap_err();
    assert!(matches!(error, Error::Usage { .. }), "{error:?}");
    assert_eq!(error.code(), "usage_invalid_value");

    // A data file missing beside meta.json: a file that cannot be read.
    let mut files = complete("eu3");
    files.retain(|(path, _)| !path.ends_with("lists.json"));
    let ws = workspace(&files);
    let error = ws.sysdig_snapshot("eu3").unwrap_err();
    let Error::Io { path, .. } = &error else {
        panic!("{error:?}");
    };
    // The path is the workspace's, as every other Error::Io's.
    assert_eq!(path, &ws.root().join(file("eu3", "lists.json")));
    assert_eq!(error.code(), "io_error");
    assert!(error.to_string().contains("lists.json"), "{error}");

    // A file that is not what a sync writes.
    let mut files = complete("eu3");
    files.retain(|(path, _)| !path.ends_with("rules.json"));
    files.push((file("eu3", "rules.json"), "{}"));
    let error = workspace(&files).sysdig_snapshot("eu3").unwrap_err();
    assert!(matches!(error, Error::Configuration { .. }), "{error:?}");
    assert_eq!(error.code(), opentide::sysdig::SNAPSHOT_INVALID);
    assert!(error.to_string().contains("rules.json"), "{error}");
}

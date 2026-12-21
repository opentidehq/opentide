//! `sync splunk`'s pure parts: the snapshot a listing makes, the URL it
//! records, a tenant's row.

use super::*;
use serde_json::json;

fn held(app: &str, stanza: &str, sharing: &str) -> HeldMacro {
    HeldMacro::from_entry(&json!({
        "name": stanza,
        "content": {"definition": "index=x", "args": "a, b", "iseval": "1",
                    "validation": "v", "errormsg": "e", "description": "d", "disabled": "0"},
        "acl": {"app": app, "owner": "nobody", "sharing": sharing, "removable": "0"},
    }))
    .unwrap()
}

#[test]
fn a_listing_keeps_its_shared_stanzas_sorted_and_leaves_private_ones_out() {
    let snapshot = snapshot_of(&[
        held("search", "zeta(2)", "app"),
        held("corp", "mine", "user"),
        held("corp", "alpha(2)", "global"),
        held("search", "beta(2)", "app"),
    ]);
    let stanzas: Vec<(&str, &str)> = snapshot
        .macros
        .iter()
        .map(|m| (m.app.as_str(), m.stanza.as_str()))
        .collect();
    assert_eq!(
        stanzas,
        [
            ("corp", "alpha(2)"),
            ("search", "beta(2)"),
            ("search", "zeta(2)")
        ]
    );
    let first = &snapshot.macros[0];
    assert_eq!(first.name, "alpha");
    assert_eq!(first.args, ["a", "b"]);
    assert!(first.iseval);
    assert!(!first.disabled);
    assert!(!first.removable);
    assert_eq!(first.sharing, "global");
    assert_eq!(first.owner, "nobody");
    assert_eq!(
        (
            first.validation.as_str(),
            first.errormsg.as_str(),
            first.description.as_str()
        ),
        ("v", "e", "d")
    );
}

#[test]
fn the_snapshot_of_a_listing_writes_as_the_spec_fixture_reads() {
    let fixture = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/conformance/specifications-splunk-macros/snapshot/splunk-prod/macros.json"
    ))
    .unwrap();
    let read: Snapshot = serde_json::from_str(&fixture).unwrap();
    // Each stanza back to Splunk's envelope, then through the sync.
    let entries: Vec<HeldMacro> = read
        .macros
        .iter()
        .map(|m| {
            HeldMacro::from_entry(&json!({
                "name": m.stanza,
                "content": {"definition": m.definition, "args": m.args.join(","),
                            "iseval": m.iseval, "validation": m.validation,
                            "errormsg": m.errormsg, "description": m.description,
                            "disabled": m.disabled},
                "acl": {"app": m.app, "owner": m.owner, "sharing": m.sharing,
                        "removable": m.removable},
            }))
            .unwrap()
        })
        .rev()
        .collect();
    assert_eq!(snapshot::text(&snapshot_of(&entries)), fixture);
}

#[test]
fn the_url_is_the_management_address_without_credentials() {
    assert_eq!(
        shown_url("splunk.example.com", None),
        "https://splunk.example.com:8089"
    );
    assert_eq!(
        shown_url(" https://splunk.example.com/ ", Some("8090")),
        "https://splunk.example.com:8090"
    );
    assert_eq!(
        shown_url("splunk.example.com:9000", Some("8090")),
        "https://splunk.example.com:9000"
    );
    assert_eq!(
        shown_url("user:secret@splunk.example.com", Some(" ")),
        "https://splunk.example.com:8089"
    );
}

#[test]
fn a_rows_status_follows_what_the_sync_came_to() {
    let mut synced = TenantSync::new("prod");
    assert_eq!(synced.folder, ".opentide/catalogs/splunk/prod");
    assert_eq!(synced.status(false), "unchanged");
    assert_eq!(synced.status(true), "unchanged");
    synced.came = Came::Changed;
    assert_eq!(synced.status(false), "changed");
    assert_eq!(synced.status(true), "drift");
    synced.came = Came::Failed("x".into());
    assert_eq!(synced.status(true), "failed");
    let row = synced.row(false);
    assert_eq!(row.get("error").and_then(Json::as_str), Some("x"));
    assert_eq!(row.get("counts"), Some(&Json::Null));
    synced.macros = Some(3);
    synced.seconds = 1.234_56;
    let row = synced.row(false);
    assert_eq!(row.get("counts").unwrap().to_compact(), r#"{"macros":3}"#);
    assert_eq!(row.get("seconds"), Some(&Json::Float(1.235)));
}

#[test]
fn a_tenants_line_names_its_macros_what_came_and_its_time() {
    let mut synced = TenantSync::new("prod");
    synced.seconds = 1.26;
    assert_eq!(line(&synced, false).as_plain(), "  prod  unchanged · 1.3s");
    synced.macros = Some(42);
    synced.came = Came::Changed;
    synced.changed = vec!["macros.json".to_owned(), "meta.json".to_owned()];
    assert_eq!(
        line(&synced, false).as_plain(),
        "  prod  42 macros · changed: macros.json, meta.json · 1.3s"
    );
    assert_eq!(
        line(&synced, true).as_plain(),
        "  prod  42 macros · differs: macros.json, meta.json · 1.3s"
    );
    synced.came = Came::Failed("refused".to_owned());
    assert_eq!(
        line(&synced, true).as_plain(),
        "  prod  42 macros · failed: refused · 1.3s"
    );
}

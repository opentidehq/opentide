//! #4389: which id `opentide drift` reads a HarfangLab rule under. A test of its own file: it
//! writes the deployment state it reads, and the drift command itself never writes
//! (`drift_read_only`'s `the_drift_command_reaches_no_writer`).

use super::*;

const UUID: &str = "00000000-0000-4000-8005-000000004389";

fn rule(action: &str, body: &str) -> Expected {
    Expected {
        platform: "harfanglab".into(),
        tenant: "lab".into(),
        uuid: UUID.into(),
        name: "r".into(),
        status: "STAGING".into(),
        action: action.into(),
        body: Json::parse(body).unwrap(),
        compiled: None,
        kind: "rule",
        key: None,
        policies: None,
    }
}

/// The id the shard alone gives *rule*.
fn remote_id(root: &Path, rule: &Expected) -> Option<String> {
    seen_remote_id(root, rule, false).unwrap()
}

fn write(url: &str) -> String {
    format!(
        r#"[{{"method": "PUT", "url": "https://hl.invalid/api/data/threat_intelligence/{url}", "body": {{"name": "r"}}}}]"#
    )
}

/// #4389 (harfanglab-1.0, "Drift read-back"): a YARA file with no recorded id is read under
/// its uuid, and the auditor finds it by its marker, never `not_deployed`; a deletion with no
/// recorded id has no write (`[]`) and is read the same way. A recorded id is read as itself,
/// and a Sigma rule always by its uuid. The request carries the uuid either way.
#[test]
fn a_yara_file_with_no_binding_is_read_under_its_uuid() {
    let ws = tempfile::tempdir().unwrap();
    let root = ws.path();
    let yara = rule("update", &write("YaraFile/"));
    assert_eq!(remote_id(root, &yara).as_deref(), Some(UUID));
    assert_eq!(
        remote_id(root, &rule("delete", "[]")).as_deref(),
        Some(UUID)
    );
    assert_eq!(
        remote_id(root, &rule("delete", "null")).as_deref(),
        Some(UUID)
    );
    // A write that names no kind and does not delete addresses nothing.
    assert_eq!(remote_id(root, &rule("update", "[]")), None);
    assert_eq!(
        remote_id(root, &rule("update", &write(&format!("SigmaRule/{UUID}/")))).as_deref(),
        Some(UUID)
    );
    let request = request_for(&yara, UUID);
    assert_eq!(request.uuid.as_deref(), Some(UUID));
    assert_eq!(request.rule_id, UUID);

    let states = root.join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{UUID}.json")),
        format!(
            "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"harfanglab\": {{\"lab\": \
             \"41\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    assert_eq!(remote_id(root, &yara).as_deref(), Some("41"));
    assert_eq!(
        remote_id(root, &rule("delete", "[]")).as_deref(),
        Some("41")
    );
    assert_eq!(request_for(&yara, "41").uuid.as_deref(), Some(UUID));
}

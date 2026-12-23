use super::*;

const UUID: &str = "00000000-0000-4000-8005-000000000603";

/// The marker is the value of a meta entry named `id`, of any rule of the content.
#[test]
fn the_marker_is_a_meta_entry_named_id() {
    let one = format!("rule a {{ meta: id = \"{UUID}\" condition: true }}");
    assert_eq!(marker_ids(&one), [UUID]);
    let second = format!(
        "rule a {{ condition: true }}\nrule b {{\n  meta:\n    author = \"x\"\n    id = \"{UUID}\"\n  condition: true\n}}"
    );
    assert_eq!(marker_ids(&second), [UUID]);
    // An escape in the literal is the same text.
    let rest = UUID.strip_prefix('0').unwrap();
    let escaped = format!("rule a {{ meta: id = \"\\x30{rest}\" condition: true }}");
    assert_eq!(marker_ids(&escaped), [UUID]);
}

/// A uuid anywhere else is not the marker.
#[test]
fn a_uuid_in_a_comment_a_string_or_another_meta_key_is_no_marker() {
    for content in [
        format!("// id = \"{UUID}\"\nrule a {{ condition: true }}"),
        format!("rule a {{ /* meta: id = \"{UUID}\" */ condition: true }}"),
        format!("rule a {{ strings: $id = \"id = {UUID}\" condition: $id }}"),
        format!("rule a {{ meta: uuid = \"{UUID}\" condition: true }}"),
        format!("rule a {{ meta: rule_id = \"{UUID}\" ID = \"{UUID}\" condition: true }}"),
        format!("rule a {{ meta: description = \"id = \\\"{UUID}\\\"\" condition: true }}"),
        "rule a { meta: id = 603 condition: true }".to_owned(),
        String::new(),
        format!("not yara {UUID}"),
    ] {
        assert!(
            !marker_ids(&content).iter().any(|id| id == UUID),
            "{content}"
        );
    }
}

/// A candidate has the marker and is in the tenant's source: a file of another source, of none,
/// without an id or with another rule's marker is not one.
#[test]
fn a_candidate_carries_the_marker_in_the_tenants_source() {
    let file = |id: Option<&str>, source: Option<&str>, marker: &str| YaraFile {
        id: id.map(str::to_owned),
        source_id: source.map(str::to_owned),
        markers: vec![marker.to_owned()],
    };
    let files = [
        file(Some("1"), Some("yara"), UUID),
        file(Some("2"), Some("sigma"), UUID),
        file(Some("3"), None, UUID),
        file(None, Some("yara"), UUID),
        file(Some("5"), Some("yara"), "another"),
        file(Some("6"), Some("yara"), UUID),
    ];
    assert_eq!(candidates(&files, "yara", UUID), ["1", "6"]);
}

/// The next page is asked of the tenant's own endpoint, whatever host `next` names.
#[test]
fn the_next_page_stays_on_the_tenants_endpoint() {
    let endpoint = "https://hl.invalid/api/data/threat_intelligence/YaraFile/";
    for next in [
        "http://internal:8000/api/data/threat_intelligence/YaraFile/?limit=2&offset=2",
        "?limit=2&offset=2",
    ] {
        assert_eq!(
            next_page(endpoint, next).ok().as_deref(),
            Some("https://hl.invalid/api/data/threat_intelligence/YaraFile/?limit=2&offset=2"),
            "{next}"
        );
    }
    assert!(next_page(endpoint, "https://elsewhere.invalid/page").is_err());
}

/// Nothing is listed until a rule needs it.
#[test]
fn a_listing_not_read_is_not_answered() {
    assert!(listed(&tenant_state(), "t").is_none());
    assert!(listed(&TenantState::none(), "t").is_none());
}

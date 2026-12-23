use super::*;

fn read_yaml(yaml: &str, platform: &str) -> Read {
    let document = crate::node::load(yaml).unwrap();
    read(document.root_node().unwrap(), platform)
}

fn messages(yaml: &str, platform: &str) -> Vec<String> {
    read_yaml(yaml, platform)
        .faults
        .into_iter()
        .map(|fault| fault.message)
        .collect()
}

const HEAD: &str = "- name: a\n  reason: r\n  owner: o\n";

#[test]
fn an_entry_reads_with_every_field() {
    let found = read_yaml(
        &format!(
            "{HEAD}  expires: 2027-06-30\n  ticket: T-1\n  enabled: false\n  tenants: [x, y]\n  \
             match:\n    - {{field: A, is: [p, q]}}\n    - {{field: B, contains: c}}\n    \
             - {{field: C, cidr: 10.0.0.0/8}}\n"
        ),
        "sentinel",
    );
    assert_eq!(found.faults, []);
    let entry = &found.entries[0].exclusion;
    assert_eq!(entry.expires.as_deref(), Some("2027-06-30"));
    assert!(!entry.enabled);
    assert_eq!(
        entry.tenants.as_deref(),
        Some(&["x".to_owned(), "y".to_owned()][..])
    );
    assert_eq!(
        entry.r#match.as_ref().unwrap()[2].operator,
        Operator::Cidr(vec!["10.0.0.0/8".to_owned()])
    );
}

/// `query` is `raw`, `tenant` is `tenants`, and an empty or `null` tenant
/// is every tenant.
#[test]
fn legacy_keys_are_read() {
    let legacy = |tenant: &str| {
        let found = read_yaml(
            &format!("{HEAD}  query: '| where A'\n  tenant: {tenant}\n"),
            "sentinel",
        );
        assert_eq!(found.faults, []);
        let entry = found.entries[0].exclusion.clone();
        assert_eq!(entry.raw.as_deref(), Some("| where A"));
        entry.tenants
    };
    assert_eq!(legacy("lab"), Some(vec!["lab".to_owned()]));
    assert_eq!(legacy("''"), None);
    assert_eq!(legacy("null"), None);
}

#[test]
fn a_legacy_entry_without_name_and_owner_is_told_what_to_do() {
    let found = messages("- {query: '| where A', reason: r}\n", "sentinel");
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(found[0].contains("`name` is required"), "{found:?}");
    assert!(found[0].contains("opentide migrate"), "{found:?}");
    assert!(found[1].contains("`owner` is required"), "{found:?}");
}

#[test]
fn shape_faults() {
    for (yaml, expected) in [
        ("  raw: x\n  query: y\n", "`query` is read as `raw`"),
        (
            "  raw: x\n  tenant: a\n  tenants: [a]\n",
            "`tenant` is read as `tenants`",
        ),
        ("  raw: x\n  match: [{field: A, is: 1}]\n", "not both"),
        ("", "`match` or `raw` is required"),
        ("  match: []\n", "at least one condition"),
        ("  match: [{field: A}]\n", "exactly one operator"),
        (
            "  match: [{field: A, is: 1, contains: b}]\n",
            "exactly one operator",
        ),
        ("  match: [{field: A, is: []}]\n", "at least one value"),
        ("  match: [{field: A, is: .inf}]\n", "finite number"),
        ("  match: [{field: A, is: [a, 1]}]\n", "text only"),
        ("  match: [{field: A, contains: ''}]\n", "non-empty text"),
        ("  match: [{field: A, starts_with: 1}]\n", "non-empty text"),
        ("  match: [{field: A, cidr: []}]\n", "at least one range"),
        ("  match: [{field: A, cidr: 'fe80::/10'}]\n", "not an IPv4"),
        ("  match: [{field: A, cidr: 10.0.0.0/33}]\n", "not an IPv4"),
        ("  match: [{is: 1}]\n", "`field` is required"),
        ("  match: [{field: A, regex: x}]\n", "unknown key `regex`"),
        ("  raw: x\n  scope: all\n", "unknown key `scope`"),
        ("  raw: x\n  tenants: []\n", "non-empty list"),
        ("  raw: x\n  tenants: [1]\n", "non-empty list"),
        ("  raw: x\n  enabled: yes please\n", "`enabled`"),
        ("  raw: x\n  expires: 2027-02-30\n", "`expires` is a date"),
        ("  raw: x\n  expires: 30/06/2027\n", "`expires` is a date"),
        (
            "  match: [{field: A, is: 1}]\n  let: {x: 1}\n",
            "with `raw` only",
        ),
    ] {
        let found = messages(&format!("{HEAD}{yaml}"), "sentinel");
        assert!(
            found.iter().any(|message| message.contains(expected)),
            "{yaml:?}: {found:?}"
        );
    }
}

#[test]
fn names_follow_the_pattern() {
    let long = "a".repeat(63);
    for (name, valid) in [
        ("a", true),
        ("0-a_b", true),
        (long.as_str(), true),
        (&"a".repeat(64), false),
        ("-a", false),
        ("A", false),
        ("a b", false),
    ] {
        let found = messages(
            &format!("- {{name: '{name}', reason: r, owner: o, raw: x}}\n"),
            "sentinel",
        );
        assert_eq!(found.is_empty(), valid, "{name}: {found:?}");
    }
}

/// `let` is KQL's; other platforms' conditions are not held to KQL.
#[test]
fn kql_only_rules_apply_to_kql_blocks_only() {
    let with_let = format!("{HEAD}  raw: x\n  let: {{a: 1}}\n");
    assert_eq!(messages(&with_let, "sentinel"), Vec::<String>::new());
    assert!(messages(&with_let, "splunk")[0].contains("`let` is KQL"));
    let v6 = format!("{HEAD}  match: [{{field: ip, cidr: 'fe80::/10'}}]\n");
    assert_eq!(messages(&v6, "splunk"), Vec::<String>::new());
}

#[test]
fn a_condition_serialises_as_it_is_written() {
    let condition = Condition {
        field: "A".to_owned(),
        operator: Operator::Is(vec![
            Literal::Str("x".to_owned()),
            Literal::Str("y".to_owned()),
        ]),
    };
    let text = serde_json::to_string(&condition).unwrap();
    assert_eq!(text, r#"{"field":"A","is":["x","y"]}"#);
    assert_eq!(serde_json::from_str::<Condition>(&text).unwrap(), condition);
}

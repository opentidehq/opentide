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

/// The form before exclusions 1.0 is one fault with the rewrite, never `raw`.
#[test]
fn the_legacy_form_is_refused_with_the_rewrite() {
    for yaml in [
        "- {query: '| where A', reason: r}\n",
        "- {query: '| where A', reason: r, tenant: lab, let: {a: 1}}\n",
        &format!("{HEAD}  query: '| where A'\n"),
        &format!("{HEAD}  raw: '| where A'\n  tenant: lab\n"),
        &format!("{HEAD}  raw: '| where A'\n  tenant: ''\n"),
    ] {
        let found = read_yaml(yaml, "sentinel");
        assert_eq!(found.entries, [], "{yaml}");
        assert_eq!(found.faults.len(), 1, "{yaml}: {:?}", found.faults);
        assert_eq!(found.faults[0].code, INVALID);
        for part in [
            "`raw`",
            "`tenants: [a]`",
            "opentide migrate --exclusions-owner",
        ] {
            assert!(found.faults[0].message.contains(part), "{yaml}: {found:?}");
        }
    }
}

#[test]
fn a_kql_field_is_a_name_or_a_property() {
    for (field, valid) in [
        ("A", true),
        ("_a.b_1", true),
        ("where", true),
        ("1a", false),
        ("a.", false),
        ("a..b", false),
        ("a b", false),
        ("a-b", false),
        ("A) or (1==1", false),
        ("é", false),
    ] {
        let yaml = format!("{HEAD}  match: [{{field: '{field}', is: 1}}]\n");
        let found = read_yaml(&yaml, "sentinel");
        let codes: Vec<&str> = found.faults.iter().map(|fault| fault.code).collect();
        let expected: &[&str] = if valid { &[] } else { &["exclusion_field"] };
        assert_eq!(codes, expected, "{field}");
    }
}

#[test]
fn a_network_has_no_host_bits_and_is_never_everything() {
    for (range, valid) in [
        ("10.0.0.0/24", true),
        ("10.0.0.7/32", true),
        ("10.0.0.7", true),
        ("128.0.0.0/1", true),
        ("0.0.0.0", true),
        ("10.0.0.7/24", false),
        ("0.0.0.0/0", false),
        ("10.0.0.0/33", false),
        ("10.0.0.0/+8", false),
        ("10.0.0.0/", false),
        ("2001:db8::/32", true),
        ("fe80::1", true),
        ("::1/128", true),
        ("2001:db8::1/32", false),
        ("::/0", false),
        ("::/129", false),
        ("host", false),
    ] {
        let yaml = format!("{HEAD}  match: [{{field: ip, cidr: '{range}'}}]\n");
        let found = messages(&yaml, "sentinel");
        assert_eq!(found.is_empty(), valid, "{range}: {found:?}");
    }
}

#[test]
fn shape_faults() {
    for (yaml, expected) in [
        ("  raw: '  '\n", "non-blank"),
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
        ("  match: [{field: A, is: ''}]\n", "not empty"),
        (
            "  match: [{field: A, is: [a, \"b\\n\"]}]\n",
            "control character",
        ),
        (
            "  match: [{field: A, ends_with: \"b\\t\"}]\n",
            "control character",
        ),
        ("  match: [{field: A, contains: ''}]\n", "non-empty text"),
        ("  match: [{field: A, starts_with: 1}]\n", "non-empty text"),
        ("  match: [{field: A, cidr: []}]\n", "at least one range"),
        (
            "  match: [{field: A, cidr: 10.0.0.0/33}]\n",
            "not an IPv4 or IPv6",
        ),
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
        ("0-a-b", true),
        ("a_b", false),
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

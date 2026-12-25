use std::collections::BTreeSet;

use super::*;

const EXPIRES: &str = "2027-03-23";

fn fill(taken: &BTreeSet<String>) -> Fill<'_> {
    Fill {
        owner: Some("soc"),
        expires: Some(EXPIRES),
        taken,
    }
}

fn rewritten(text: &str) -> String {
    let taken = BTreeSet::new();
    migrate(text, &fill(&taken)).unwrap().unwrap().text.unwrap()
}

fn refusal(text: &str) -> String {
    let taken = BTreeSet::new();
    migrate(text, &fill(&taken)).unwrap_err()
}

/// A rule whose Sentinel block holds `list`, indented by six.
fn rule(list: &str) -> String {
    format!("name: r\nconfigurations:\n  sentinel:\n    query: T\n    exclusions:\n{list}")
}

#[test]
fn each_key_is_rewritten_and_the_rest_of_the_file_stays() {
    let before = rule(concat!(
        "      # the build agents\n",
        "      - query: |  # keep\n",
        "          | where Host != h\n",
        "        reason: Build agent.   # why\n",
        "        tenant: fabrikam # who\n",
        "        let:\n",
        "          h: build-01\n",
        "    status: PRODUCTION\n",
    ));
    let after = rule(concat!(
        "      # the build agents\n",
        "      - name: legacy-1\n",
        "        owner: soc\n",
        "        expires: 2027-03-23\n",
        "        raw: |  # keep\n",
        "          | where Host != h\n",
        "        reason: Build agent.   # why\n",
        "        tenants: [fabrikam] # who\n",
        "        let:\n",
        "          h: build-01\n",
        "    status: PRODUCTION\n",
    ));
    assert_eq!(rewritten(&before), after);
    // A second run finds nothing left to do.
    let taken = BTreeSet::new();
    assert_eq!(migrate(&after, &fill(&taken)), Ok(None));
}

#[test]
fn an_entry_with_no_tenant_gets_no_expiry_and_keeps_what_it_has() {
    for tenant in ["", "        tenant: ~\n"] {
        let before = rule(&format!(
            "      - reason: r\n        query: '| where a'\n{tenant}        owner: me\n        name: mine\n"
        ));
        let renamed = tenant.replace("tenant:", "tenants:");
        assert_eq!(
            rewritten(&before),
            rule(&format!(
                "      - reason: r\n        raw: '| where a'\n{renamed}        owner: me\n        name: mine\n"
            ))
        );
    }
    assert_eq!(
        rewritten(&rule(
            "      - {query: '| where a', reason: r, tenant: ''}\n"
        )),
        rule("      - {name: legacy-1, owner: soc, raw: '| where a', reason: r, tenants: ~}\n")
    );
}

#[test]
fn entries_are_named_by_position_past_the_names_in_use() {
    let before = rule(concat!(
        "      - {name: legacy-2, reason: r, owner: o, match: [{field: A, is: b}]}\n",
        "      - {query: '| where a', reason: r}\n",
        "      - {query: '| where b', reason: r, tenant: \"t\"}\n",
    ));
    let taken = BTreeSet::from(["legacy-3".to_owned(), "legacy-3-2".to_owned()]);
    let migrated = migrate(&before, &fill(&taken)).unwrap().unwrap();
    assert_eq!(migrated.entries, 2);
    assert_eq!(
        migrated.text.unwrap(),
        rule(concat!(
            "      - {name: legacy-2, reason: r, owner: o, match: [{field: A, is: b}]}\n",
            "      - {name: legacy-2-2, owner: soc, raw: '| where a', reason: r}\n",
            "      - {name: legacy-3-3, owner: soc, expires: 2027-03-23, raw: '| where b', reason: r, tenants: [\"t\"]}\n",
        ))
    );
}

#[test]
fn both_blocks_line_endings_and_an_aliased_list_are_kept() {
    let before = "configurations:\r\n  sentinel:\r\n    exclusions: &x\r\n    - query: '| where a'\r\n      reason: r\r\n  microsoft_defender:\r\n    exclusions: *x\r\n";
    let taken = BTreeSet::new();
    let migrated = migrate(before, &fill(&taken)).unwrap().unwrap();
    assert_eq!(migrated.entries, 2);
    assert_eq!(
        migrated.text.unwrap(),
        before.replace(
            "    - query:",
            "    - name: legacy-1\r\n      owner: soc\r\n      raw:"
        )
    );
}

#[test]
fn an_owner_or_a_tenant_that_yaml_would_read_otherwise_is_quoted() {
    let taken = BTreeSet::new();
    for (owner, written) in [
        ("SOC team", "SOC team"),
        ("yes: no", "\"yes: no\""),
        ("true", "\"true\""),
        ("12", "\"12\""),
        ("a, b", "\"a, b\""),
    ] {
        let fill = Fill {
            owner: Some(owner),
            ..fill(&taken)
        };
        let after = migrate(&rule("      - {query: q, reason: r}\n"), &fill)
            .unwrap()
            .unwrap()
            .text
            .unwrap();
        assert!(after.contains(&format!("owner: {written}, raw")), "{after}");
    }
    let after = rewritten(&rule("      - {query: q, reason: r, tenant: a b}\n"));
    assert!(after.contains("tenants: [a b]"), "{after}");
}

#[test]
fn what_is_not_given_is_asked_for_and_nothing_is_written() {
    let taken = BTreeSet::new();
    let none = Fill {
        owner: None,
        expires: None,
        taken: &taken,
    };
    let needs = |list: &str| {
        let found = migrate(&rule(list), &none).unwrap().unwrap();
        assert_eq!(found.text, None);
        (found.needs_owner, found.needs_expires)
    };
    assert_eq!(needs("      - {query: q, reason: r}\n"), (true, false));
    assert_eq!(
        needs("      - {query: q, reason: r, tenant: a}\n"),
        (true, true)
    );
    // What the entry already has is not asked for.
    let complete = "      - {query: q, reason: r, tenant: a, owner: o, expires: 2027-01-01}\n";
    let found = migrate(&rule(complete), &none).unwrap().unwrap();
    assert!(!found.needs_owner && !found.needs_expires);
    assert!(found.text.unwrap().contains("tenants: [a]"));
    // `tenants` beside an old `query` scopes it just the same.
    assert_eq!(
        needs("      - {query: q, reason: r, owner: o, tenants: [a]}\n"),
        (false, true)
    );
}

#[test]
fn a_file_without_an_old_entry_is_none() {
    let taken = BTreeSet::new();
    for text in [
        "",
        "name: r\n",
        "configurations:\n  splunk:\n    exclusions:\n      - {query: q}\n",
        "configurations:\n  sentinel:\n    exclusions:\n      - {name: a, raw: q}\n",
    ] {
        assert_eq!(migrate(text, &fill(&taken)), Ok(None), "{text:?}");
    }
}

#[test]
fn an_entry_that_cannot_be_carried_over_is_refused() {
    for (list, part) in [
        (
            "      - {query: q, raw: q, reason: r}\n",
            "both `query` and `raw`",
        ),
        (
            "      - {tenant: a, tenants: [a], reason: r}\n",
            "both `tenant` and `tenants`",
        ),
        (
            "      - {query: q, reason: r, tenant: 7}\n",
            "not a tenant name",
        ),
        (
            "      - {query: q, reason: r, tenant: a, expires: }\n",
            "empty `expires`",
        ),
        ("      - {query: q}\n", "`reason` is required"),
        (
            "      - {query: '', reason: r}\n",
            "`raw` is non-blank text",
        ),
        (
            "      - {query: q, reason: r, note: x}\n",
            "unknown key `note`",
        ),
        (
            "      - query: q\n        reason: r\n        tenant: >-\n          a\n",
            "on one line",
        ),
    ] {
        let found = refusal(&rule(list));
        assert!(found.contains(part), "{list}: {found}");
    }
    let merged = "d: &d {query: q, reason: r}\nconfigurations:\n  sentinel:\n    exclusions:\n      - <<: *d\n        tenant: a\n";
    assert!(!refusal(merged).is_empty());
    assert!(refusal("a: [\n").starts_with("cannot parse"));
}

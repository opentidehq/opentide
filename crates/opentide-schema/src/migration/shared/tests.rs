use serde_json::Value as Plain;

use super::rule;
use crate::configuration::merge::to_json;
use crate::node;

fn json(text: &str) -> Plain {
    to_json(node::load(text).unwrap().root_node().unwrap())
}

/// `list`, the lines of an `exclusions` list, in a rule.
fn in_rule(list: &str) -> String {
    format!(
        "name: R # kept\nconfigurations:\n  sentinel:\n    status: PRODUCTION\n{list}    query: |\n      # not a comment\n      T\n"
    )
}

fn shared(list: &str) -> String {
    rule(&in_rule(list)).unwrap().unwrap()
}

const RULE: &str = "name: R # kept
configurations:
  sentinel:
    status: PRODUCTION
    tenants: [contoso, fabrikam]
    exclusions:
      # Backups, on every tenant.
      - name: backups
        reason: Nightly
        ticket: SEC-1 # the decision
        owner: soc
        # one process
        match:
          - field: Account
            is: svc_backup

      # Contoso's build agent, 10.1.2.3

      # asked by their lead
      - name: build-agent
        reason: |
          Builds.
          # Contoso
        owner: contoso
        expires: 2027-03-01
        tenants:
          - contoso
        match: [{field: Computer, is: build-01}]
        # ask Ann
      # every tenant
      - name: monitoring
        reason: Agent
        owner: soc
        raw: |
          | where Account != \"mon\"
    query: |
      T
  splunk:
    # Fabrikam only
    exclusions: # theirs
      - tenants: [fabrikam]
        name: scanner
        match: [{field: src, is: scan-01}]
      # Fabrikam wants more
    # the search
    search: index=main
";

#[test]
fn entries_that_name_tenants_go_with_their_comments_and_tickets_go() {
    let text = rule(RULE).unwrap().unwrap();
    assert_eq!(
        text,
        "name: R # kept
configurations:
  sentinel:
    status: PRODUCTION
    tenants: [contoso, fabrikam]
    exclusions:
      # Backups, on every tenant.
      - name: backups
        reason: Nightly
        owner: soc
        # one process
        match:
          - field: Account
            is: svc_backup
      # every tenant
      - name: monitoring
        reason: Agent
        owner: soc
        raw: |
          | where Account != \"mon\"
    query: |
      T
  splunk:
    # the search
    search: index=main
"
    );
    // What is published has nothing left to take out.
    assert_eq!(rule(&text).unwrap(), None);
}

#[test]
fn a_rule_with_nothing_private_is_its_file() {
    for text in [
        "name: R\n",
        "name: R\nconfigurations:\n",
        "name: R\nconfigurations:\n  sentinel:\n",
        "name: R\nconfigurations:\n  sentinel:\n    exclusions:\n    query: T\n",
        "name: R\nconfigurations:\n  sentinel:\n    exclusions: []\n",
        "name: R\nconfigurations:\n  sentinel:\n    exclusions:\n      - name: a\n        tenants:\n",
        // Not an exclusion's.
        "name: R\nticket: X\nconfigurations:\n  sentinel:\n    tenants: [a]\n    exceptions:\n      - tenants: [a]\n",
        "",
    ] {
        assert_eq!(rule(text).unwrap(), None, "{text}");
    }
}

#[test]
fn a_list_at_its_key_s_column_keeps_what_follows_it() {
    assert_eq!(
        shared("    exclusions:\n    - name: a\n      tenants: [x]\n    # the query\n"),
        in_rule("    # the query\n")
    );
    assert_eq!(
        shared(
            "    exclusions:\n    - name: a\n      tenants: [x]\n    - name: b\n    # the query\n"
        ),
        in_rule("    exclusions:\n    - name: b\n    # the query\n")
    );
    assert_eq!(
        shared(
            "    exclusions:\n    - name: b\n    # x's\n    - name: a\n      tenants: [x]\n    # the query\n"
        ),
        in_rule("    exclusions:\n    - name: b\n    # the query\n")
    );
}

#[test]
fn a_comment_above_the_list_stays_with_a_list_that_stays() {
    assert_eq!(
        shared(
            "    # known noise\n    exclusions:\n      - name: a\n        tenants: [x]\n      - name: b\n"
        ),
        in_rule("    # known noise\n    exclusions:\n      - name: b\n")
    );
    // One that does not touch the key is not the list's.
    assert_eq!(
        shared(
            "    # the block\n\n    # x's\n    exclusions:\n      - name: a\n        tenants: [x]\n"
        ),
        in_rule("    # the block\n\n")
    );
}

#[test]
fn a_deeper_comment_is_the_entry_s_above() {
    assert_eq!(
        shared(
            "    exclusions:\n      - name: b\n        # b's\n      # a's\n      - name: a\n        tenants: [x]\n        # a's too\n"
        ),
        in_rule("    exclusions:\n      - name: b\n        # b's\n")
    );
    // Before the first entry, a comment is a removed entry's wherever it starts.
    assert_eq!(
        shared(
            "    exclusions:\n        # a's\n      - name: a\n        tenants: [x]\n      - name: b\n"
        ),
        in_rule("    exclusions:\n      - name: b\n")
    );
}

#[test]
fn a_ticket_goes_wherever_the_entry_writes_it() {
    for (written, left) in [
        ("- ticket: T-1\n        name: a\n", "- name: a\n"),
        ("- name: a\n        ticket: T-1\n", "- name: a\n"),
        (
            "- name: a\n        ticket: >-\n          T-1\n\n          T-2\n        owner: o\n",
            "- name: a\n        owner: o\n",
        ),
        (
            "- name: a\n        ticket:\n        owner: o\n",
            "- name: a\n        owner: o\n",
        ),
        (
            "- {name: a, ticket: T-1, owner: o}\n",
            "- {\"name\":\"a\",\"owner\":\"o\"}\n",
        ),
        (
            "-\n        ticket: T-1\n        name: a\n",
            "-\n        name: a\n",
        ),
    ] {
        let text = shared(&format!("    exclusions:\n      {written}"));
        let want = in_rule(&format!("    exclusions:\n      {left}"));
        assert_eq!(json(&text), json(&want), "{written}");
        if !written.contains('{') {
            assert_eq!(text, want);
        }
    }
}

#[test]
fn a_flow_list_is_written_again() {
    let text = shared(
        "    exclusions: [{name: é, tenants: [x]}, # x's\n      {name: b, ticket: T-1, expires: 2027-01-01}] # kept\n",
    );
    assert!(!text.contains("x's") && !text.contains('é') && !text.contains("T-1"));
    assert_eq!(
        json(&text),
        json(&in_rule(
            "    exclusions: [{name: b, expires: '2027-01-01'}]\n"
        ))
    );
    assert_eq!(
        shared("    exclusions: [{name: a, tenants: [x]}]\n"),
        in_rule("    exclusions: []\n")
    );
}

#[test]
fn line_endings_a_bom_and_wide_characters_survive() {
    let list = "    exclusions:\n      - name: a\n        reason: 数据 𝕏\n        tenants: [x]\n      - name: b\n        ticket: é\n        reason: é𝕏\n";
    let text = format!("\u{feff}# é𝕏\n{}", in_rule(list)).replace('\n', "\r\n");
    let want = format!(
        "\u{feff}# é𝕏\n{}",
        in_rule("    exclusions:\n      - name: b\n        reason: é𝕏\n")
    )
    .replace('\n', "\r\n");
    assert_eq!(rule(&text).unwrap(), Some(want));
}

#[test]
fn a_file_without_a_last_line_break_loses_its_last_entry() {
    let text = "configurations:\n  splunk:\n    search: x\n    exclusions:\n      - name: b\n      - name: a\n        tenants: [x]";
    assert_eq!(
        rule(text).unwrap().unwrap(),
        "configurations:\n  splunk:\n    search: x\n    exclusions:\n      - name: b\n"
    );
}

#[test]
fn what_cannot_be_taken_out_is_refused() {
    // The entries another block repeats through an anchor.
    let anchored = "configurations:\n  sentinel:\n    exclusions: &shared\n      - name: a\n        tenants: [x]\n    query: T\n  splunk:\n    exclusions: *shared\n    search: x\n";
    assert!(rule(anchored).is_err());
    assert!(rule("configurations: [").is_err());
    // A block that holds nothing else.
    let alone =
        "configurations:\n  sentinel:\n    exclusions:\n      - name: a\n        tenants: [x]\n";
    let error = rule(alone).unwrap_err();
    assert!(error.contains("`tenants`"), "{error}");
    // An entry that is not in a list.
    assert_eq!(
        rule(&in_rule(
            "    exclusions:\n      name: a\n      tenants: [x]\n"
        ))
        .unwrap_err(),
        "configurations.sentinel.exclusions: not a list"
    );
    assert_eq!(rule(&in_rule("    exclusions:\n")), Ok(None));
    let ticket = in_rule("    exclusions:\n      - ticket: T\n");
    assert_eq!(
        rule(&ticket).unwrap_err(),
        "configurations.sentinel.exclusions: an entry holds nothing but its `ticket`"
    );
}

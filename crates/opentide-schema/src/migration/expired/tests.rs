use super::{Removed, expired, file, rule};

fn today() -> jiff::civil::Date {
    jiff::civil::date(2027, 1, 10)
}

#[test]
fn an_entry_expires_the_day_after_expires() {
    assert!(expired("2027-01-09", today()));
    assert!(!expired("2027-01-10", today()));
    assert!(!expired("not a date", today()));
}

const RULE: &str = "name: R # kept
configurations:
  sentinel:
    status: PRODUCTION
    exclusions:
      # the old one
      - name: old
        reason: |
          Lab.
        owner: soc
        expires: 2027-01-09
        match:
          - field: Computer
            is: lab

      # stays
      - name: new
        reason: Lab
        owner: soc
        expires: 2027-01-10
        match: [{field: Computer, is: lab}]
    query: |
      T
  splunk:
    exclusions:
      - name: gone
        reason: Lab
        owner: soc
        expires: \"2026-01-01\"
        match: [{field: host, is: lab}]
    query: search x
";

#[test]
fn only_the_expired_lines_of_a_rule_go_and_an_emptied_list_with_its_key() {
    let Removed { text, entries } = rule(RULE, today()).unwrap().unwrap();
    assert_eq!(
        entries,
        [
            ("sentinel".to_owned(), "old".to_owned()),
            ("splunk".to_owned(), "gone".to_owned())
        ]
    );
    assert_eq!(
        text,
        "name: R # kept
configurations:
  sentinel:
    status: PRODUCTION
    exclusions:
      # the old one

      # stays
      - name: new
        reason: Lab
        owner: soc
        expires: 2027-01-10
        match: [{field: Computer, is: lab}]
    query: |
      T
  splunk:
    query: search x
"
    );
    assert_eq!(rule(&text, today()).unwrap(), None);
}

#[test]
fn line_endings_and_a_compact_list_survive() {
    let text = "configurations:\r\n  sentinel:\r\n    exclusions:\r\n    - name: old\r\n      expires: 2020-01-01\r\n    - name: kept\r\n    query: T\r\n";
    let removed = rule(text, today()).unwrap().unwrap();
    assert_eq!(
        removed.text,
        "configurations:\r\n  sentinel:\r\n    exclusions:\r\n    - name: kept\r\n    query: T\r\n"
    );
}

#[test]
fn a_flow_list_is_refused_rather_than_rewritten() {
    let text = "configurations:\n  sentinel:\n    exclusions: [{name: old, expires: 2020-01-01}, {name: kept}]\n";
    assert!(rule(text, today()).is_err());
}

#[test]
fn a_rule_with_nothing_expired_is_left_alone() {
    let text = "configurations:\n  sentinel:\n    exclusions:\n      - name: kept\n";
    assert_eq!(rule(text, today()).unwrap(), None);
    assert_eq!(rule("name: R\n", today()).unwrap(), None);
}

const FILE: &str = "# The exclusions of the SOC.
schema = \"exclusions.policy::1.0\"

[settings]
warn_before = \"7d\"

[[exclusions]]
name = \"old\"
reason = \"Lab\"
expires = 2027-01-09
[exclusions.conditions]
flags = [\"lab\"]
[[exclusions.match.sentinel]]
field = \"Computer\"
is = \"lab\"

# the scanner, weekly
[[exclusions]]
name = \"kept\" # still needed
expires = 2027-01-10
[[exclusions.match.sentinel]]
field = \"Computer\"
is = \"lab\"

[[exclusions]]
name = \"older\"
expires = \"2026-01-01\"
[[exclusions.match.splunk]]
field = \"host\"
is = \"lab\"
";

#[test]
fn only_the_expired_entries_of_the_file_go_with_their_subtables() {
    let Removed { text, entries } = file(FILE, today()).unwrap().unwrap();
    assert_eq!(
        entries,
        [
            (String::new(), "old".to_owned()),
            (String::new(), "older".to_owned())
        ]
    );
    assert_eq!(
        text,
        "# The exclusions of the SOC.
schema = \"exclusions.policy::1.0\"

[settings]
warn_before = \"7d\"

# the scanner, weekly
[[exclusions]]
name = \"kept\" # still needed
expires = 2027-01-10
[[exclusions.match.sentinel]]
field = \"Computer\"
is = \"lab\"
"
    );
    assert_eq!(file(&text, today()).unwrap(), None);
}

#[test]
fn a_table_after_the_last_entry_stays() {
    let text = "[[exclusions]]\nname = \"old\"\nexpires = 2020-01-01\n\n[settings]\nwarn_before = \"7d\"\n";
    assert_eq!(
        file(text, today()).unwrap().unwrap().text,
        "[settings]\nwarn_before = \"7d\"\n"
    );
}

#[test]
fn an_inline_array_is_refused() {
    let text = "exclusions = [{name = \"old\", expires = 2020-01-01}]\n";
    assert!(file(text, today()).is_err());
}

//! A Datadog block's queries and a `system: datadog` hunt in a Tide object,
//! through `analyze_queries` (RFC `rfc-datadog-cloud-siem.md` §6.1, §6.8):
//! each `queries[].query` is the Datadog search syntax under the `rule`
//! profile, where full-text `*:term` and a calculated field are warnings,
//! and a hunt is a search, the `search` profile, where they are not.

use opentide_analysis::tide::{analyze_queries, language_for_field_path};
use opentide_core::LanguageId;

const RULE: &str = "\
name: r
response:
  procedure:
    searches:
      - purpose: look around
        system: datadog
        query: '*:mimikatz #duration_ms:>500'
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: STAGING
    queries:
      - name: failed
        query: source:okta @evt.outcome:FAILURE
      - query: '*:mimikatz'
    cases:
      - condition: failed > 5
";

/// `(field path, platform, codes)` of every Datadog query.
fn queries(source: &str) -> Vec<(String, String, Vec<String>)> {
    analyze_queries(source, &[])
        .into_iter()
        .filter(|query| query.query.language == LanguageId::Datadog)
        .map(|query| {
            (
                query.query.field_path.join("."),
                query.query.platform.to_string(),
                query.diagnostics.into_iter().map(|d| d.code).collect(),
            )
        })
        .collect()
}

#[test]
fn each_query_is_a_rule_query_and_the_hunt_a_search() {
    assert_eq!(
        queries(RULE),
        [
            (
                "response.procedure.searches.0.query".to_owned(),
                "datadog".to_owned(),
                Vec::<String>::new()
            ),
            (
                "configurations.datadog.queries.0.query".to_owned(),
                "datadog".to_owned(),
                Vec::new()
            ),
            (
                "configurations.datadog.queries.1.query".to_owned(),
                "datadog".to_owned(),
                vec!["datadog_full_text_in_rule".to_owned()]
            ),
        ]
    );
}

#[test]
fn only_a_query_s_query_is_the_search_syntax() {
    for (path, expected) in [
        (
            &["configurations", "datadog", "queries", "0", "query"][..],
            Some(LanguageId::Datadog),
        ),
        (
            &["configurations", "datadog", "queries", "x", "query"],
            None,
        ),
        (&["configurations", "datadog", "query"], None),
        (
            &["configurations", "datadog", "cases", "0", "condition"],
            None,
        ),
        (
            &["configurations", "datadog", "cases", "0", "query"],
            Some(LanguageId::Datadog),
        ),
        (&["configurations", "datadog", "message"], None),
    ] {
        assert_eq!(language_for_field_path(path), expected, "{path:?}");
    }
}

/// A scheduled rule's queries read the calculated fields it defines: `#name`
/// for one of them is not flagged, another `#name` is, and without a
/// schedule every one is.
#[test]
fn a_scheduled_rule_s_calculated_fields_are_not_flagged() {
    let scheduled = "\
name: r
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: STAGING
    schedule:
      rrule: FREQ=HOURLY
      timezone: UTC
    calculated_fields:
      - name: dom
        expression: lower(@domain)
    queries:
      - name: seen
        query: '#dom:example.com #other:x #third:y'
        group_by: ['#dom']
    cases:
      - condition: seen > 0
";
    assert_eq!(
        queries(scheduled),
        [(
            "configurations.datadog.queries.0.query".to_owned(),
            "datadog".to_owned(),
            vec![
                "datadog_calculated_field_in_rule".to_owned(),
                "datadog_calculated_field_in_rule".to_owned()
            ]
        )]
    );
    let flagged = |source: &str| -> usize {
        analyze_queries(source, &[])
            .into_iter()
            .flat_map(|query| query.diagnostics)
            .filter(|d| d.code == "datadog_calculated_field_in_rule")
            .count()
    };
    assert_eq!(flagged(scheduled), 2);
    let unscheduled = scheduled.replace(
        "    schedule:\n      rrule: FREQ=HOURLY\n      timezone: UTC\n",
        "",
    );
    assert_eq!(flagged(&unscheduled), 3);
}

/// A third-party rule's case query is the search syntax, under the rule
/// profile.
#[test]
fn a_third_party_case_query_is_a_rule_query() {
    let third_party = "\
name: r
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: STAGING
    queries:
      - query: source:guardduty
    detection:
      method: third_party
      default_severity: info
    cases:
      - severity: high
        query: '*:x'
";
    assert_eq!(
        queries(third_party)[1],
        (
            "configurations.datadog.cases.0.query".to_owned(),
            "datadog".to_owned(),
            vec!["datadog_full_text_in_rule".to_owned()]
        )
    );
}

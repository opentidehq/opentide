use serde_json::{Value, json};

use super::{
    Count, PriorityFault, Rapid7Action as A, Rapid7Priority as P, block_findings, condition,
    counts_fit, derived_problem, sent_priority, window_fits, window_minutes,
};
use crate::objects::platform::json_node;

fn block(extra: Value) -> Value {
    let mut block = json!({
        "status": "PRODUCTION",
        "query": "from(event_type = ingress_auth)\nwhere(result ISTARTS-WITH \"FAILED\")",
    });
    if let (Some(block), Value::Object(extra)) = (block.as_object_mut(), extra) {
        block.extend(extra);
    }
    block
}

fn codes(extra: Value) -> Vec<&'static str> {
    block_findings(json_node(&block(extra)).node())
        .into_iter()
        .map(|finding| finding.code)
        .collect()
}

#[test]
fn each_constraint_reports_its_code_and_nothing_else_does() {
    for (extra, expected) in [
        (json!({}), &[][..]),
        (json!({"action": "alert", "priority": "info"}), &[]),
        (json!({"action": "investigation", "priority": "low"}), &[]),
        (json!({"action": "page"}), &["rapid7_action"]),
        (json!({"action": 1}), &["rapid7_action"]),
        (
            json!({"action": "page", "priority": "high"}),
            &["rapid7_action"],
        ),
        (
            json!({"action": "page", "priority": "urgent"}),
            &["rapid7_action", "rapid7_priority"],
        ),
        (
            json!({"action": "notable", "priority": "high"}),
            &["rapid7_priority"],
        ),
        (
            json!({"action": "assess", "priority": "low"}),
            &["rapid7_priority"],
        ),
        (
            json!({"action": "investigation", "priority": "info"}),
            &["rapid7_priority"],
        ),
        (json!({"priority": "HIGH"}), &["rapid7_priority"]),
        (json!({"threshold": {"min": 1, "within": "1m"}}), &[]),
        (json!({"threshold": {"max": 5000, "within": "24h"}}), &[]),
        (
            json!({"threshold": {"within": "10m"}}),
            &["rapid7_threshold"],
        ),
        (
            json!({"threshold": {"min": 0, "within": "10m"}}),
            &["rapid7_threshold"],
        ),
        (
            json!({"threshold": {"min": 5001, "within": "10m"}}),
            &["rapid7_threshold"],
        ),
        (
            json!({"threshold": {"min": "5", "within": "10m"}}),
            &["rapid7_threshold"],
        ),
        (
            json!({"threshold": {"min": 5.0, "within": "10m"}}),
            &["rapid7_threshold"],
        ),
        (
            json!({"threshold": {"min": 50, "max": 10, "within": "10m"}}),
            &["rapid7_threshold"],
        ),
        (json!({"threshold": 5}), &["rapid7_threshold"]),
        (json!({"threshold": {"min": 5}}), &["rapid7_window"]),
        (
            json!({"threshold": {"min": 5, "within": "25h"}}),
            &["rapid7_window"],
        ),
        (
            json!({"threshold": {"min": 5, "within": "1441m"}}),
            &["rapid7_window"],
        ),
        (
            json!({"threshold": {"min": 5, "within": "30s"}}),
            &["rapid7_window"],
        ),
        (
            json!({"threshold": {"min": 5, "within": 10}}),
            &["rapid7_window"],
        ),
        (
            json!({"threshold": {"min": 5, "within": "1h", "group_by": ["a", "b", "c", "d"]}}),
            &["rapid7_group_by"],
        ),
        (
            json!({"threshold": {"min": 5, "within": "1h", "count_by": ["a", "b"]}}),
            &["rapid7_count_by"],
        ),
        (json!({"query": "where(a = 1)"}), &["leql_rule_needs_from"]),
        (
            json!({"query": "from(event_type = asset_auth)"}),
            &["leql_rule_needs_where"],
        ),
    ] {
        assert_eq!(codes(extra.clone()), expected, "{extra}");
    }
}

#[test]
fn a_derived_info_is_refused_only_for_an_investigation_without_a_priority() {
    let config =
        |extra: Value| -> super::Rapid7Config { serde_json::from_value(block(extra)).unwrap() };
    let investigation = config(json!({"action": "investigation"}));
    assert!(derived_problem(&investigation, "Informational").is_some());
    assert_eq!(derived_problem(&investigation, "Low"), None);
    // A severity Rapid7 has no priority for is not read as `INFO`.
    assert_eq!(derived_problem(&investigation, "Urgent"), None);
    for extra in [
        json!({}),
        json!({"action": "notable"}),
        json!({"action": "investigation", "priority": "high"}),
    ] {
        assert_eq!(derived_problem(&config(extra), "Informational"), None);
    }
}

#[test]
fn the_priority_sent_follows_the_action_sent() {
    let high = Some(P::High);
    assert_eq!(
        sent_priority(A::Alert, false, false, None, None),
        Ok(Some(P::Info))
    );
    assert_eq!(sent_priority(A::Alert, false, false, None, high), Ok(high));
    assert_eq!(
        sent_priority(A::Alert, false, false, Some(P::Low), high),
        Ok(Some(P::Low))
    );
    assert_eq!(sent_priority(A::Alert, true, false, None, high), Ok(None));
    assert_eq!(
        sent_priority(A::Investigation, false, true, None, high),
        Ok(None)
    );
    assert_eq!(sent_priority(A::Assess, false, false, None, high), Ok(None));
    assert_eq!(
        sent_priority(A::Investigation, true, false, None, None),
        Err(PriorityFault::InfoOnInvestigation)
    );
    assert_eq!(
        sent_priority(A::Notable, false, false, high, None),
        Err(PriorityFault::NotTaken)
    );
}

#[test]
fn a_condition_writes_each_side_or_nothing() {
    assert_eq!(condition(Some(20), Some(100)), "20..100");
    assert_eq!(condition(Some(20), None), "20..");
    assert_eq!(condition(None, Some(5)), "..5");
    assert_eq!(condition(None, None), "..");
}

#[test]
fn the_counts_are_the_tables() {
    use Count::{Absent, Number, Other};
    for (min, max, ok) in [
        (Absent, Absent, false),
        (Number(1), Absent, true),
        (Absent, Number(5000), true),
        (Number(5), Number(5), true),
        (Number(6), Number(5), false),
        (Number(0), Absent, false),
        (Absent, Number(5001), false),
        (Number(i64::MIN), Absent, false),
        (Other, Number(1), false),
        (Number(1), Other, false),
    ] {
        assert_eq!(counts_fit(min, max), ok, "{min:?} {max:?}");
    }
}

#[test]
fn a_window_is_whole_minutes_or_hours_up_to_a_day() {
    for (text, minutes, fits) in [
        ("5m", Some(5), true),
        ("1440m", Some(1440), true),
        ("1441m", Some(1441), false),
        ("24h", Some(1440), true),
        ("25h", Some(1500), false),
        ("0m", None, false),
        ("05m", None, false),
        ("+5m", None, false),
        ("5", None, false),
        ("m", None, false),
        ("", None, false),
        ("1h30m", None, false),
        ("5M", None, false),
        ("1d", None, false),
        ("5é", None, false),
        ("99999999999999999999h", None, false),
        ("9999999999999999999h", Some(u64::MAX), false),
    ] {
        assert_eq!(window_minutes(text), minutes, "{text}");
        assert_eq!(window_fits(text), fits, "{text}");
    }
}

#[test]
fn the_threshold_keys_are_read_against_the_event_type() {
    let schema = br#"{"properties": {"result": {"type": "string"}, "user": {"type": "string"}}}"#;
    let catalog = opentide_leql::sync::generate(
        "2026-01-02",
        &[("ingress_auth".to_owned(), schema.to_vec())],
    )
    .unwrap();
    let block = block(json!({"threshold": {
        "min": 2, "within": "5m", "group_by": ["user", "usr"], "count_by": ["reslt"],
    }}));
    let node = json_node(&block);
    let found = super::threshold_key_advisories(node.node(), Some(&catalog));
    let read: Vec<(&str, String)> = found
        .iter()
        .map(|advisory| (advisory.code, advisory.field_path.join(".")))
        .collect();
    assert_eq!(
        read,
        [
            (
                "leql_unknown_key",
                "configurations.rapid7.threshold.group_by.1".to_owned()
            ),
            (
                "leql_unknown_key",
                "configurations.rapid7.threshold.count_by.0".to_owned()
            ),
        ]
    );
    assert!(super::threshold_key_advisories(node.node(), None).is_empty());
}

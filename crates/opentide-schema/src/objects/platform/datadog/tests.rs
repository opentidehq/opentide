//! `DatadogConfig` and its constraint codes (RFC
//! `docs/internal/rfc-datadog-cloud-siem.md` §5.9): each block is a JSON
//! value, read as the node the YAML would give, and each finding is held at
//! its code and its path.

use std::collections::BTreeSet;

use serde_json::{Value as Json, json};

use super::*;
use crate::from_node::FromNode;
use crate::objects::platform::json_node;
use crate::tree::NodeRef;

/// A fixture of `tests/fixtures/datadog/`, compiled in (the crate does no I/O).
fn fixture(name: &str) -> &'static str {
    macro_rules! fixtures {
        ($($file:literal),* $(,)?) => {
            match name {
                $($file => include_str!(concat!("../../../../../../tests/fixtures/datadog/", $file)),)*
                other => panic!("no fixture {other}"),
            }
        };
    }
    fixtures!(
        "rule-datadog-threshold-1.0.yaml",
        "rule-datadog-minimal-1.0.yaml",
        "rule-datadog-new-value-1.0.yaml",
        "rule-datadog-impossible-travel-1.0.yaml",
        "rule-datadog-anomaly-1.0.yaml",
        "rule-datadog-distinct-1.0.yaml",
        "invalid/rule-datadog-condition-number-first.yaml",
        "invalid/rule-datadog-window.yaml",
        "invalid/rule-datadog-method-hardcoded.yaml",
        "invalid/rule-datadog-third-party-case-query.yaml",
        "invalid/rule-datadog-sequence-one-step.yaml",
        "invalid/rule-datadog-schedule-timezone.yaml",
        "invalid/rule-datadog-calculated-field-unscheduled.yaml",
        "invalid/rule-datadog-rules-not-signals.yaml",
        "rule-datadog-third-party-1.2.yaml",
        "rule-datadog-sequence-1.2.yaml",
        "rule-datadog-scheduled-1.2.yaml",
        "rule-datadog-signal-correlation-1.2.yaml",
        "invalid/rule-datadog-tag.yaml",
        "invalid/rule-datadog-case-name.yaml",
    )
}

fn base() -> Json {
    json!({
        "enabled": true,
        "schema": "platform::datadog::1.0",
        "status": "STAGING",
        "queries": [{"query": "source:okta @evt.outcome:FAILURE"}],
        "cases": [{"condition": "a > 5"}],
    })
}

fn block(keys: &Json) -> Json {
    let mut out = base();
    for (key, value) in keys.as_object().unwrap_or(&serde_json::Map::new()) {
        out[key] = value.clone();
    }
    out
}

fn findings(keys: &Json) -> Vec<(&'static str, Vec<String>)> {
    block_findings(json_node(&block(keys)).node())
        .into_iter()
        .map(|finding| (finding.code, finding.field_path()))
        .collect()
}

fn codes(keys: &Json) -> BTreeSet<&'static str> {
    block_codes(json_node(&block(keys)).node())
}

fn at(path: &[&str]) -> Vec<String> {
    path.iter().map(|part| (*part).to_owned()).collect()
}

fn yaml_block(name: &str) -> NodeRef {
    let document = crate::node::load(fixture(name)).unwrap();
    let root = document.root_node().unwrap();
    root.get("configurations")
        .and_then(|configurations| configurations.get("datadog"))
        .unwrap()
        .to_ref()
}

#[test]
fn the_rfc_s_blocks_validate() {
    for name in [
        "rule-datadog-threshold-1.0.yaml",
        "rule-datadog-minimal-1.0.yaml",
        "rule-datadog-new-value-1.0.yaml",
        "rule-datadog-impossible-travel-1.0.yaml",
        "rule-datadog-anomaly-1.0.yaml",
        "rule-datadog-distinct-1.0.yaml",
        "rule-datadog-third-party-1.2.yaml",
        "rule-datadog-sequence-1.2.yaml",
        "rule-datadog-scheduled-1.2.yaml",
        "rule-datadog-signal-correlation-1.2.yaml",
    ] {
        let node = yaml_block(name);
        assert_eq!(block_findings(node.node()), Vec::new(), "{name}");
        let mut cx = Context::new();
        let value = DatadogConfig::from_node(node.node(), &mut cx);
        assert_eq!(cx.into_errors(), Vec::new(), "{name}");
        assert!(value.is_some(), "{name}");
    }
}

#[test]
fn each_invalid_fixture_fails_with_its_code() {
    for (name, code) in [
        (
            "rule-datadog-condition-number-first.yaml",
            "datadog_condition",
        ),
        ("rule-datadog-window.yaml", "datadog_duration"),
        (
            "rule-datadog-method-hardcoded.yaml",
            "datadog_method_unsupported",
        ),
        (
            "rule-datadog-third-party-case-query.yaml",
            "datadog_third_party",
        ),
        ("rule-datadog-sequence-one-step.yaml", "datadog_sequence"),
        ("rule-datadog-schedule-timezone.yaml", "datadog_schedule"),
        (
            "rule-datadog-calculated-field-unscheduled.yaml",
            "datadog_calculated_field",
        ),
        (
            "rule-datadog-rules-not-signals.yaml",
            "datadog_rule_reference",
        ),
        ("rule-datadog-tag.yaml", "datadog_tag"),
        ("rule-datadog-case-name.yaml", "datadog_case_name"),
    ] {
        let node = yaml_block(&format!("invalid/{name}"));
        let mut cx = Context::new();
        assert!(
            DatadogConfig::from_node(node.node(), &mut cx).is_none(),
            "{name}"
        );
        let found: BTreeSet<String> = cx
            .into_errors()
            .iter()
            .map(|error| error.kind.name().unwrap_or_default().to_owned())
            .collect();
        assert_eq!(found, BTreeSet::from([code.to_owned()]), "{name}");
    }
}

#[test]
fn each_finding_is_its_own_error_at_its_path() {
    let raw = block(&json!({
        "detection": {"window": "7m"},
        "tags": ["team x"],
        "cases": [{"condition": "a > 5", "severity": "urgent"}],
    }));
    let mut cx = Context::new();
    assert!(DatadogConfig::from_node(json_node(&raw).node(), &mut cx).is_none());
    let mut errors: Vec<(String, Vec<String>)> = cx
        .into_errors()
        .iter()
        .map(|error| {
            (
                error.kind.name().unwrap_or_default().to_owned(),
                error.field_path(),
            )
        })
        .collect();
    errors.sort();
    assert_eq!(
        errors,
        vec![
            ("datadog_duration".to_owned(), at(&["detection", "window"])),
            (
                "datadog_severity".to_owned(),
                at(&["cases", "0", "severity"])
            ),
            ("datadog_tag".to_owned(), at(&["tags", "0"])),
        ]
    );
}

#[test]
fn method_unsupported() {
    for method in [
        "hardcoded",
        "signal_correlation",
        "Threshold",
        "anomaly_detection",
    ] {
        assert_eq!(
            findings(&json!({"detection": {"method": method}})),
            vec![("datadog_method_unsupported", at(&["detection", "method"]))],
            "{method}"
        );
    }
    assert!(codes(&json!({"detection": {"method": 3}})).contains("datadog_method_unsupported"));
    let message = |method: &str| {
        block_findings(json_node(&block(&json!({"detection": {"method": method}}))).node())[0]
            .message
            .clone()
    };
    assert!(message("hardcoded").contains("Datadog's own"));
    assert!(message("sequence_detection").contains("third_party, sequence"));
    assert!(!message("sequence_detection").contains("Datadog's own"));
}

#[test]
fn durations() {
    for window in ["1m", "5m", "1h", "12h", "1d"] {
        assert_eq!(
            codes(&json!({
                "detection": {"window": window},
                "signal": {"keep_alive": "1d", "max_duration": "1d"},
            })),
            BTreeSet::new(),
            "{window}"
        );
    }
    assert_eq!(
        codes(&json!({
            "detection": {"window": 0},
            "signal": {"keep_alive": "0", "max_duration": 0},
        })),
        BTreeSet::new()
    );
    for window in [
        json!("7m"),
        json!("2d"),
        json!(300),
        json!("5 m"),
        json!(""),
    ] {
        assert_eq!(
            findings(&json!({"detection": {"window": window}})),
            vec![("datadog_duration", at(&["detection", "window"]))],
            "{window}"
        );
    }
    // learning, per method.
    let new_value = |learning: &str| {
        json!({
            "queries": [{"query": "x", "new_value": ["@a"]}],
            "detection": {"method": "new_value", "learning": learning, "forget_after": "30d"},
            "cases": [{}],
        })
    };
    assert_eq!(codes(&new_value("0d")), BTreeSet::new());
    assert_eq!(codes(&new_value("30d")), BTreeSet::new());
    for bad in ["3h", "31d", "07d", "-1d", "1w"] {
        assert_eq!(
            findings(&new_value(bad)),
            vec![("datadog_duration", at(&["detection", "learning"]))],
            "{bad}"
        );
    }
    let anomaly = |learning: &str| {
        json!({
            "detection": {"method": "anomaly", "learning": learning},
            "cases": [{"condition": "a > 0.99"}],
        })
    };
    assert_eq!(codes(&anomaly("14d")), BTreeSet::new());
    assert_eq!(codes(&anomaly("1h")), BTreeSet::new());
    assert_eq!(codes(&anomaly("3d")), BTreeSet::from(["datadog_duration"]));
    let travel = |learning: &str| json!({"detection": {"method": "impossible_travel", "learning": learning}, "cases": [{}]});
    assert_eq!(codes(&travel("1d")), BTreeSet::new());
    assert_eq!(codes(&travel("0d")), BTreeSet::from(["datadog_duration"]));
    // forget_after and bucket.
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x", "new_value": ["@a"]}],
            "detection": {"method": "new_value", "forget_after": "0d"},
            "cases": [{}],
        })),
        vec![("datadog_duration", at(&["detection", "forget_after"]))]
    );
    assert_eq!(
        findings(&json!({
            "detection": {"method": "anomaly", "bucket": "2h"},
            "cases": [{"condition": "a > 0.99"}],
        })),
        vec![("datadog_duration", at(&["detection", "bucket"]))]
    );
    // keep_alive and max_duration take the window's values.
    assert_eq!(
        findings(&json!({"signal": {"keep_alive": "2d", "max_duration": "45m"}})),
        vec![
            ("datadog_duration", at(&["signal", "keep_alive"])),
            ("datadog_duration", at(&["signal", "max_duration"])),
        ]
    );
}

#[test]
fn window_order() {
    assert_eq!(
        findings(&json!({
            "detection": {"window": "1h"},
            "signal": {"keep_alive": "30m"},
        })),
        vec![("datadog_window_order", at(&["signal", "keep_alive"]))]
    );
    assert_eq!(
        findings(&json!({"detection": {"window": "12h"}})),
        vec![("datadog_window_order", at(&["detection", "window"]))],
        "12h is longer than the default keep_alive of 1h"
    );
    assert_eq!(
        findings(&json!({
            "detection": {"window": "1d"},
            "signal": {"keep_alive": "1d", "max_duration": "12h"},
        })),
        vec![("datadog_window_order", at(&["signal", "max_duration"]))]
    );
    assert_eq!(
        codes(&json!({"detection": {"window": "1h"}, "signal": {"keep_alive": "1h"}})),
        BTreeSet::new()
    );
}

#[test]
fn query_names() {
    assert_eq!(
        findings(&json!({
            "queries": [{"name": "Failed-Logins", "query": "x"}],
            "cases": [{"condition": "a > 1"}],
        }))[0],
        ("datadog_query_name", at(&["queries", "0", "name"]))
    );
    assert_eq!(
        findings(&json!({
            "queries": [{"name": "x", "query": "a"}, {"name": "x", "query": "b"}],
            "cases": [{"condition": "x > 1"}],
        })),
        vec![("datadog_query_name", at(&["queries", "1", "name"]))]
    );
    // An unnamed query is `a` by position; a query named `a` after it clashes.
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x"}, {"name": "a", "query": "y"}],
            "cases": [{"condition": "a > 1"}],
        })),
        vec![("datadog_query_name", at(&["queries", "1", "name"]))]
    );
    // #3414: Datadog's own new_value rules name their queries.
    assert_eq!(
        findings(&json!({
            "queries": [{"name": "n", "query": "x", "new_value": ["@a"]}],
            "detection": {"method": "new_value", "forget_after": "7d"},
            "cases": [{}],
        })),
        vec![]
    );
    assert_eq!(
        super::query_names(
            json_node(&block(&json!({
                "queries": [{"query": "x"}, {"name": "second", "query": "y"}, {"query": "z"}]
            })))
            .node()
        ),
        vec!["a", "second", "c"]
    );
}

#[test]
fn measures() {
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x", "count_distinct": "@a", "sum": "@b"}],
        })),
        vec![("datadog_measure", at(&["queries", "0", "sum"]))]
    );
    assert_eq!(
        findings(&json!({"queries": [{"query": "x", "new_value": ["@a"]}]})),
        vec![("datadog_measure", at(&["queries", "0", "new_value"]))],
        "new_value without method: new_value"
    );
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x"}],
            "detection": {"method": "new_value", "forget_after": "7d"},
            "cases": [{}],
        })),
        vec![("datadog_measure", at(&["queries", "0"]))],
        "method: new_value without new_value"
    );
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x", "new_value": ["@a", "@b", "@c", "@d", "@e"]}],
            "detection": {"method": "new_value", "forget_after": "7d"},
            "cases": [{}],
        })),
        vec![],
        "five fields, the most new_value lists"
    );
    for fields in [json!([]), json!(["@a", "@b", "@c", "@d", "@e", "@f"])] {
        assert_eq!(
            findings(&json!({
                "queries": [{"query": "x", "new_value": fields}],
                "detection": {"method": "new_value", "forget_after": "7d"},
                "cases": [{}],
            })),
            vec![("datadog_measure", at(&["queries", "0", "new_value"]))]
        );
    }
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x", "max": "@duration"}],
            "detection": {"method": "impossible_travel"},
            "cases": [{}],
        })),
        vec![("datadog_measure", at(&["queries", "0", "max"]))]
    );
}

#[test]
fn detection_options() {
    assert_eq!(
        findings(&json!({"detection": {"bucket": "5m"}})),
        vec![("datadog_detection_option", at(&["detection", "bucket"]))]
    );
    assert_eq!(
        findings(
            &json!({"detection": {"method": "new_value"}, "queries": [{"query": "x", "new_value": ["@a"]}], "cases": [{}]})
        ),
        vec![("datadog_detection_option", at(&["detection"]))],
        "new_value without forget_after"
    );
    assert_eq!(
        findings(&json!({
            "detection": {"method": "impossible_travel", "tolerance": 3},
            "cases": [{}],
        })),
        vec![("datadog_detection_option", at(&["detection", "tolerance"]))]
    );
    assert_eq!(
        findings(&json!({
            "detection": {"method": "anomaly", "tolerance": 6},
            "cases": [{"condition": "a > 0.99"}],
        })),
        vec![("datadog_detection_option", at(&["detection", "tolerance"]))]
    );
    // An impossible travel block may set neither learning nor
    // detect_ip_transitions (RFC §5.4).
    assert_eq!(
        codes(&json!({"detection": {"method": "impossible_travel"}, "cases": [{}]})),
        BTreeSet::new()
    );
}

#[test]
fn signal_group_by() {
    let queries = json!([{"query": "x", "group_by": ["@usr.email"]}]);
    assert_eq!(
        codes(&json!({"queries": queries, "signal": {"group_by": ["@usr.email"]}})),
        BTreeSet::new()
    );
    assert_eq!(
        findings(&json!({"queries": queries, "signal": {"group_by": ["@usr.email", "@usr.id"]}})),
        vec![("datadog_signal_group_by", at(&["signal", "group_by", "1"]))]
    );
}

#[test]
fn conditions() {
    let case = |condition: &str| json!({"cases": [{"condition": condition}]});
    assert_eq!(
        findings(&case("3 < a")),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
    assert_eq!(
        findings(&case("fail > 1")),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))],
        "no query fail"
    );
    assert_eq!(
        findings(&json!({"cases": [{"severity": "high"}]})),
        vec![("datadog_condition", at(&["cases", "0"]))],
        "threshold needs a condition"
    );
    // #3409: an anomaly case may have none (Datadog's partner rules).
    assert_eq!(
        codes(&json!({"detection": {"method": "anomaly"}, "cases": [{"severity": "high"}]})),
        BTreeSet::new()
    );
    let anomaly = |condition: &str| json!({"detection": {"method": "anomaly"}, "cases": [{"condition": condition}]});
    for percentile in ["0.95", "0.99", "0.995", "0.999", "0.9950"] {
        assert_eq!(
            codes(&anomaly(&format!("a > {percentile}"))),
            BTreeSet::new(),
            "{percentile}"
        );
    }
    // #3409: Datadog takes only these four ("Anomaly detection percentile is invalid").
    for other in ["a > 0.9", "a > 0.5", "a >= 0.996", "a > a"] {
        assert_eq!(
            findings(&anomaly(other)),
            vec![("datadog_condition", at(&["cases", "0", "condition"]))],
            "{other}"
        );
    }
    assert_eq!(
        codes(&anomaly("a > 5")),
        BTreeSet::from(["datadog_condition"])
    );
    assert_eq!(
        codes(&anomaly("a > 1")),
        BTreeSet::from(["datadog_condition"])
    );
    assert_eq!(
        codes(&anomaly("a < 0.5")),
        BTreeSet::from(["datadog_condition"])
    );
    assert_eq!(codes(&case("a < 5")), BTreeSet::new(), "threshold takes <");
    // new_value and impossible travel cases need no condition.
    assert_eq!(
        codes(
            &json!({"detection": {"method": "impossible_travel"}, "cases": [{"severity": "low"}]})
        ),
        BTreeSet::new()
    );
    assert_eq!(codes(&case("a > 1 || a > 2 && a > 3")), BTreeSet::new());
}

/// #3413: Datadog keeps a rule tag's case and takes a leading digit
/// (`Team:SecOps`, `1abc`, `technique:T1098-account-manipulation`); it refuses
/// `a b`, `env:`, `:x`, `é:x` and a tag over 200 characters.
#[test]
fn tags() {
    let longest = format!("a{}", "b".repeat(199));
    for good in [
        "team:identity",
        "env:prod",
        "a",
        "x/y.z-w_v:1",
        "Team:SecOps",
        "Team",
        "1abc",
        "technique:T1098-account-manipulation",
        "team:a/b.c-d_e",
        "a::b",
        longest.as_str(),
    ] {
        assert_eq!(codes(&json!({"tags": [good]})), BTreeSet::new(), "{good}");
    }
    let long = format!("a{}", "b".repeat(200));
    for bad in [
        ":x",
        "team identity",
        "a b",
        "env:",
        "équipe",
        "é:x",
        "team:é",
        "",
        "-x",
        "a@b",
        long.as_str(),
    ] {
        assert_eq!(
            findings(&json!({"tags": ["ok", bad]})),
            vec![("datadog_tag", at(&["tags", "1"]))],
            "{bad}"
        );
    }
}

#[test]
fn the_mixed_condition_is_a_warning() {
    let rule = json!({"configurations": {"datadog": block(&json!({
        "queries": [{"query": "a"}, {"query": "b"}, {"query": "c"}],
        "cases": [
            {"condition": "a > 1 || b > 1 && c > 1"},
            {"condition": "a > 1 || b > 1"},
        ],
    }))}});
    let found = advisories(json_node(&rule).node());
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, CONDITION_MIXED);
    assert_eq!(
        found[0].field_path,
        at(&["configurations", "datadog", "cases", "0", "condition"])
    );
}

#[test]
fn an_unlisted_conditional_or_helper_in_the_message_is_an_advisory() {
    let message = "Hi {{@usr.id}} {{service.name}} {{env}} {{#is_match \"@a\" \"b\"}}x{{/is_match}} \
                   {{#is_mtach \"a\" \"b\"}}y{{/is_mtach}} {{evl \"1+1\"}} {{evl \"2\"}} {{ item }}";
    let rule = json!({"configurations": {"datadog": block(&json!({"message": message}))}});
    let found = advisories(json_node(&rule).node());
    let words: Vec<&str> = found
        .iter()
        .map(|a| a.message.split('`').nth(1).unwrap_or(""))
        .collect();
    assert_eq!(words, ["{{#is_mtach}}", "{{/is_mtach}}", "{{evl}}"]);
    assert!(found.iter().all(|a| a.code == MESSAGE_TEMPLATE));
    assert_eq!(
        found[0].field_path,
        at(&["configurations", "datadog", "message"])
    );
    // Datadog's own default rules (measured, not vendored): tags, a conditional, closers.
    let clean = json!({"configurations": {"datadog": block(&json!({
        "message": "{{@userIdentity.arn}} {{#is_exact_match \"@evt.name\" \"x\"}}a{{/is_exact_match}} {{TeamName}} {{ var.split(\",\") }}"
    }))}});
    assert!(advisories(json_node(&clean).node()).is_empty());
}

/// Every conditional and helper the security and the monitors notification pages document, and
/// the forms around them (`else`, triple braces, comments, an escaped tag), earn no advisory.
#[test]
fn nothing_the_notification_pages_document_is_an_advisory() {
    let mut message = String::from("{{else}} {{{x}}} {{!-- a comment --}} \\{{#nonsense \"a\"}} ");
    for name in [
        "is_match",
        "is_exact_match",
        "if",
        "is_alert",
        "is_warning",
        "is_recovery",
        "is_warning_recovery",
        "is_alert_recovery",
        "is_alert_to_warning",
        "is_no_data",
        "is_no_data_recovery",
        "is_priority",
        "is_unknown",
        "is_renotify",
    ] {
        message.push_str(&format!(
            "{{{{#{name} 'P1' \"a\"}}}}x{{{{else}}}}{{{{/{name}}}}}"
        ));
        message.push_str(&format!("{{{{^{name} \"a\"}}}}y{{{{/{name}}}}} "));
    }
    for helper in ["eval", "local_time", "urlencode"] {
        message.push_str(&format!("{{{{{helper} \"x\" \"y\"}}}} "));
    }
    message.push_str(
        "{{{{raw}}}}{{ .x }}{{{{/raw}}}} {{{{is_match \"a\" \"b\"}}}}{{ .m }}{{{{/is_match}}}}",
    );
    let rule = json!({"configurations": {"datadog": block(&json!({"message": message}))}});
    let found = advisories(json_node(&rule).node());
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn every_code_has_a_message() {
    for code in constraint_codes() {
        assert!(!code_message(code).is_empty(), "{code}");
        assert!(code.starts_with("datadog_"), "{code}");
    }
}

#[test]
fn a_garde_validation_reports_the_first_finding() {
    let node = yaml_block("rule-datadog-threshold-1.0.yaml");
    let mut cx = Context::new();
    let model = DatadogConfig::from_node(node.node(), &mut cx).unwrap();
    assert!(garde::Validate::validate_with(&model, &Pins::default()).is_ok());
}

/// #1614: the rule's block advisories gather each platform's, Datadog's here.
#[test]
fn block_advisories_carry_each_platform_s_own() {
    let rule = json!({"configurations": {"datadog": block(&json!({
        "queries": [{"query": "a"}, {"query": "b"}, {"query": "c"}],
        "cases": [{"condition": "a > 1 || b > 1 && c > 1"}],
    }))}});
    let found = crate::objects::platform::block_advisories(json_node(&rule).node(), &[]);
    let codes: Vec<&str> = found.iter().map(|advisory| advisory.code).collect();
    assert_eq!(codes, [CONDITION_MIXED]);
    assert_eq!(
        found[0].field_path,
        at(&["configurations", "datadog", "cases", "0", "condition"])
    );
}

/// #3408: a new_value rule has no window (Datadog refuses one), its signal
/// keys may be 0 as on Datadog's own rules, and its forget_after is at least
/// its learning.
#[test]
fn new_value_has_no_window() {
    let new_value = |detection: Json, signal: Json| {
        json!({
            "queries": [{"query": "x", "new_value": ["@a"]}],
            "detection": detection,
            "signal": signal,
            "cases": [{}],
        })
    };
    let detection = json!({"method": "new_value", "forget_after": "7d"});
    assert_eq!(
        codes(&new_value(
            detection.clone(),
            json!({"keep_alive": 0, "max_duration": "0"})
        )),
        BTreeSet::new(),
        "Datadog's own new_value rules keep 0 and 0"
    );
    assert_eq!(
        codes(&new_value(
            detection.clone(),
            json!({"keep_alive": "5m", "max_duration": "15m"})
        )),
        BTreeSet::new()
    );
    for window in [json!("5m"), json!(0), json!("7m")] {
        assert_eq!(
            findings(&new_value(
                json!({"method": "new_value", "forget_after": "7d", "window": window}),
                json!({}),
            )),
            vec![("datadog_detection_option", at(&["detection", "window"]))],
            "{window}"
        );
    }
    // forget_after >= learning; equal is fine; learning's default (1d) never breaks it.
    assert_eq!(
        findings(&new_value(
            json!({"method": "new_value", "learning": "14d", "forget_after": "7d"}),
            json!({}),
        )),
        vec![(
            "datadog_detection_option",
            at(&["detection", "forget_after"])
        )]
    );
    assert_eq!(
        codes(&new_value(
            json!({"method": "new_value", "learning": "7d", "forget_after": "7d"}),
            json!({}),
        )),
        BTreeSet::new()
    );
    assert_eq!(
        findings(&new_value(
            json!({"method": "new_value", "forget_after": "31d"}),
            json!({}),
        )),
        vec![("datadog_duration", at(&["detection", "forget_after"]))]
    );
    // A condition on a new_value case: "This detection method requires a case without a condition".
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x", "new_value": ["@a"]}],
            "detection": detection,
            "cases": [{"condition": "a > 0"}],
        })),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
}

/// #3414: learningMethod threshold, 0 or 1, instead of a learning duration.
#[test]
fn new_value_learning_threshold() {
    let new_value = |detection: Json| {
        json!({
            "queries": [{"query": "x", "new_value": ["@a"]}],
            "detection": detection,
            "cases": [{}],
        })
    };
    for threshold in [0, 1] {
        assert_eq!(
            codes(&new_value(json!({
                "method": "new_value", "forget_after": "30d", "learning_threshold": threshold,
            }))),
            BTreeSet::new()
        );
    }
    for bad in [json!(2), json!(-1), json!("0"), json!(true)] {
        assert_eq!(
            findings(&new_value(json!({
                "method": "new_value", "forget_after": "30d", "learning_threshold": bad,
            }))),
            vec![(
                "datadog_detection_option",
                at(&["detection", "learning_threshold"])
            )],
            "{bad}"
        );
    }
    assert_eq!(
        findings(&new_value(json!({
            "method": "new_value", "forget_after": "30d", "learning": "7d", "learning_threshold": 0,
        }))),
        vec![(
            "datadog_detection_option",
            at(&["detection", "learning_threshold"])
        )]
    );
    assert_eq!(
        findings(&json!({"detection": {"learning_threshold": 0}})),
        vec![(
            "datadog_detection_option",
            at(&["detection", "learning_threshold"])
        )],
        "threshold rules take no learning_threshold"
    );
}

/// #3409: Datadog stores 30 minutes on every anomaly rule, so that is the
/// one window an anomaly block takes, and its default.
#[test]
fn anomaly_window_is_thirty_minutes() {
    let anomaly = |window: Json| {
        json!({
            "detection": {"method": "anomaly", "window": window},
            "cases": [{"condition": "a > 0.99"}],
        })
    };
    assert_eq!(codes(&anomaly(json!("30m"))), BTreeSet::new());
    assert_eq!(
        codes(&json!({"detection": {"method": "anomaly"}, "cases": [{"condition": "a > 0.99"}]})),
        BTreeSet::new()
    );
    for window in [json!("5m"), json!("15m"), json!("1h"), json!(0)] {
        assert_eq!(
            findings(&anomaly(window.clone())),
            vec![("datadog_duration", at(&["detection", "window"]))],
            "{window}"
        );
    }
    assert_eq!(
        findings(&anomaly(json!("7m"))),
        vec![("datadog_duration", at(&["detection", "window"]))],
        "one finding for a window that is no window at all"
    );
    // The order check uses 30m: a keep_alive of 15m is shorter.
    assert_eq!(
        findings(&json!({
            "detection": {"method": "anomaly"},
            "cases": [{"condition": "a > 0.99"}],
            "signal": {"keep_alive": "15m"},
        })),
        vec![("datadog_window_order", at(&["signal", "keep_alive"]))]
    );
}

/// What Datadog refuses about signal durations (#1918): keepAlive at most
/// maxSignalDuration, and a threshold window of 0 with both at 0.
#[test]
fn signal_durations_in_order() {
    // Each key out of order is its own finding, and a default is named as one.
    let messages: Vec<(Vec<String>, String)> = block_findings(
        json_node(&block(&json!({
            "detection": {"window": "1h"},
            "signal": {"keep_alive": "10m", "max_duration": "30m"},
        })))
        .node(),
    )
    .into_iter()
    .map(|finding| (finding.field_path(), finding.message))
    .collect();
    assert_eq!(
        messages
            .iter()
            .map(|(path, _)| path.clone())
            .collect::<Vec<_>>(),
        [
            at(&["signal", "keep_alive"]),
            at(&["signal", "max_duration"])
        ]
    );
    assert!(messages[0].1.contains("10m"), "{}", messages[0].1);
    let defaulted =
        block_findings(json_node(&block(&json!({"signal": {"max_duration": "30m"}}))).node());
    assert!(
        defaulted[0].message.contains("1h (the default)"),
        "{}",
        defaulted[0].message
    );
    assert_eq!(
        findings(&json!({"signal": {"keep_alive": "6h", "max_duration": "3h"}})),
        vec![("datadog_window_order", at(&["signal", "max_duration"]))]
    );
    assert_eq!(
        findings(&json!({"signal": {"max_duration": "30m"}})),
        vec![("datadog_window_order", at(&["signal", "max_duration"]))],
        "one finding where the window and keep_alive both outlast max_duration"
    );
    assert_eq!(
        findings(&json!({"signal": {"keep_alive": "1d", "max_duration": "1d"}})),
        vec![]
    );
    assert_eq!(
        findings(&json!({"signal": {"keep_alive": "12h"}, "detection": {"window": "1m"}})),
        vec![],
        "12h fits in the default max_duration of 1d"
    );
    assert_eq!(
        findings(
            &json!({"signal": {"keep_alive": "1d", "max_duration": "12h"}, "detection": {"window": "1m"}})
        ),
        vec![("datadog_window_order", at(&["signal", "max_duration"]))]
    );
    assert_eq!(
        findings(
            &json!({"detection": {"window": 0}, "signal": {"keep_alive": 0, "max_duration": 0}})
        ),
        vec![]
    );
    assert_eq!(
        findings(&json!({"detection": {"window": "0"}})),
        vec![("datadog_window_order", at(&["detection", "window"]))],
        "the defaults, 1h and 1d, are not 0"
    );
    assert_eq!(
        findings(
            &json!({"detection": {"window": 0}, "signal": {"keep_alive": 0, "max_duration": "1h"}})
        ),
        vec![("datadog_window_order", at(&["signal", "max_duration"]))]
    );
    // Impossible travel keeps signals open with a window of 0 (Datadog's own rules).
    assert_eq!(
        codes(&json!({
            "detection": {"method": "impossible_travel", "window": 0},
            "cases": [{}],
            "signal": {"keep_alive": "6h"},
        })),
        BTreeSet::new()
    );
}

/// #3413, #3414: parentheses, a query on the right, THEN, and what Datadog
/// refuses that the grammar takes.
#[test]
fn conditions_datadog_takes_and_refuses() {
    let two = |condition: &str| {
        json!({
            "queries": [{"query": "x"}, {"query": "y"}],
            "cases": [{"condition": condition}],
        })
    };
    for good in [
        "(a > 1 || b > 1) && a > 2",
        "a > b",
        "a>1&&b>1",
        "a > 4 THEN b > 0",
        "a > 4 THEN b > 0 && a > 5",
        "(a > 4) THEN (b > 0)",
    ] {
        assert_eq!(codes(&two(good)), BTreeSet::new(), "{good}");
    }
    for bad in [
        "a > 0.5 && b > 1",
        "a >= 1.5 && b > 1",
        "a > 1 then b > 1",
        "a > 1 THEN b > 1 THEN a > 2",
        "a == 1 && b > 1",
        "a != 1 && b > 1",
        "a > 1 AND b > 1",
        "!(a > 0) && b > 1",
        "a > c && b > 1",
    ] {
        assert_eq!(
            findings(&two(bad)),
            vec![("datadog_condition", at(&["cases", "0", "condition"]))],
            "{bad}"
        );
    }
    // THEN when the window is 0: "the roll-up window is 0".
    let then_at_zero = json!({
        "queries": [{"query": "x"}, {"query": "y"}],
        "detection": {"window": 0},
        "signal": {"keep_alive": 0, "max_duration": 0},
        "cases": [{"condition": "a > 4 THEN b > 0"}],
    });
    assert_eq!(
        findings(&then_at_zero),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
}

/// "Query b must be used at least once in a case" (#1918).
#[test]
fn every_query_is_used_by_a_condition() {
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x"}, {"query": "y"}, {"name": "third", "query": "z"}],
            "cases": [{"name": "one", "condition": "a > 1"}],
        })),
        vec![
            ("datadog_condition", at(&["queries", "1"])),
            ("datadog_condition", at(&["queries", "2", "name"])),
        ]
    );
    // A query used by any case, on either side, counts.
    assert_eq!(
        codes(&json!({
            "queries": [{"query": "x"}, {"query": "y"}, {"query": "z"}],
            "cases": [{"name": "one", "condition": "a > 1"}, {"name": "two", "condition": "c > b"}],
        })),
        BTreeSet::new()
    );
    // A condition that does not parse says nothing of what is used.
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x"}, {"query": "y"}],
            "cases": [{"condition": "a > 1 &&"}],
        })),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
    // An anomaly rule without conditions uses no query by name.
    assert_eq!(
        codes(&json!({"detection": {"method": "anomaly"}, "cases": [{}]})),
        BTreeSet::new()
    );
}

/// #3414: impossible travel's field, and a location baseline without a duration.
#[test]
fn impossible_travel_location_and_baseline() {
    let travel = |query: Json, detection: Json| {
        let mut detection = detection;
        detection["method"] = json!("impossible_travel");
        json!({"queries": [query], "detection": detection, "cases": [{}]})
    };
    for location in ["@network.client.ip", "@network.client.geoip.as.domain"] {
        assert_eq!(
            codes(&travel(
                json!({"query": "x", "location": location}),
                json!({})
            )),
            BTreeSet::new()
        );
    }
    for bad in [json!(""), json!("  "), json!(["@a"])] {
        assert!(
            findings(&travel(json!({"query": "x", "location": bad}), json!({})))
                .iter()
                .any(|found| found == &("datadog_measure", at(&["queries", "0", "location"]))),
            "{bad}"
        );
    }
    // A condition on a travel case: "This detection method requires a case without a condition".
    assert_eq!(
        findings(&json!({
            "queries": [{"query": "x"}],
            "detection": {"method": "impossible_travel"},
            "cases": [{"condition": "a > 0"}],
        })),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
    assert_eq!(
        findings(&json!({"queries": [{"query": "x", "location": "@a"}]})),
        vec![("datadog_measure", at(&["queries", "0", "location"]))],
        "location goes with impossible_travel"
    );
    for detection in [
        json!({"baseline_user_locations": true}),
        json!({"baseline_user_locations": true, "learning": "7d"}),
        json!({"baseline_user_locations": false}),
        json!({"learning": "30d", "detect_ip_transitions": true}),
    ] {
        assert_eq!(
            codes(&travel(json!({"query": "x"}), detection.clone())),
            BTreeSet::new(),
            "{detection}"
        );
    }
    assert_eq!(
        findings(&travel(
            json!({"query": "x"}),
            json!({"baseline_user_locations": false, "learning": "7d"}),
        )),
        vec![("datadog_detection_option", at(&["detection", "learning"]))]
    );
    assert_eq!(
        findings(&json!({"detection": {"baseline_user_locations": true}})),
        vec![(
            "datadog_detection_option",
            at(&["detection", "baseline_user_locations"])
        )]
    );
}

/// #3413: the mixed-operator advisory does not fire where parentheses order
/// `&&` and `||`, nor across THEN.
#[test]
fn the_mixed_advisory_respects_parentheses() {
    let rule = json!({"configurations": {"datadog": block(&json!({
        "queries": [{"query": "a"}, {"query": "b"}, {"query": "c"}],
        "cases": [
            {"name": "x", "condition": "(a > 1 || b > 1) && c > 1"},
            {"name": "y", "condition": "a > 1 || b > 1 THEN c > 1 && a > 2"},
            {"name": "z", "condition": "(a > 1 || b > 1 && c > 1)"},
        ],
    }))}});
    let found = advisories(json_node(&rule).node());
    let paths: Vec<_> = found
        .iter()
        .map(|advisory| advisory.field_path.clone())
        .collect();
    assert_eq!(
        paths,
        vec![at(&[
            "configurations",
            "datadog",
            "cases",
            "2",
            "condition"
        ])]
    );
}

/// The model reads the new keys.
#[test]
fn the_new_keys_are_part_of_the_model() {
    let raw = block(&json!({
        "queries": [{"query": "x", "location": "@network.client.ip"}],
        "detection": {"method": "impossible_travel", "baseline_user_locations": true},
        "cases": [{}],
    }));
    let mut cx = Context::new();
    let model = DatadogConfig::from_node(json_node(&raw).node(), &mut cx).unwrap();
    assert_eq!(
        model.queries[0].location.as_deref(),
        Some("@network.client.ip")
    );
    assert_eq!(
        model
            .detection
            .and_then(|detection| detection.baseline_user_locations),
        Some(true)
    );
    let raw = block(&json!({
        "queries": [{"name": "seen", "query": "x", "new_value": ["@a"]}],
        "detection": {"method": "new_value", "learning_threshold": 1, "forget_after": "7d"},
        "cases": [{}],
    }));
    let mut cx = Context::new();
    let model = DatadogConfig::from_node(json_node(&raw).node(), &mut cx).unwrap();
    assert_eq!(cx.into_errors(), Vec::new());
    assert_eq!(
        model
            .detection
            .and_then(|detection| detection.learning_threshold),
        Some(1)
    );
}

#[test]
fn case_names() {
    // One case may go unnamed (Datadog's own rules have many such).
    assert!(codes(&json!({"cases": [{"condition": "a > 5"}]})).is_empty());
    // With more than one, Datadog refuses an empty, a blank and a repeated
    // name (#1918's probes: "Case name cannot be empty when there are
    // multiple cases", "Case name must be unique").
    assert_eq!(
        findings(&json!({"cases": [
            {"condition": "a > 5"},
            {"name": "many", "condition": "a > 50"},
        ]})),
        vec![("datadog_case_name", at(&["cases", "0"]))]
    );
    assert_eq!(
        findings(&json!({"cases": [
            {"name": " ", "condition": "a > 5"},
            {"name": "many", "condition": "a > 50"},
        ]})),
        vec![("datadog_case_name", at(&["cases", "0", "name"]))]
    );
    assert_eq!(
        findings(&json!({"cases": [
            {"name": "many", "condition": "a > 5"},
            {"name": "many", "condition": "a > 50"},
        ]})),
        vec![("datadog_case_name", at(&["cases", "1", "name"]))]
    );
    assert!(
        codes(&json!({"cases": [
            {"name": "some", "condition": "a > 5"},
            {"name": "many", "condition": "a > 50"},
        ]}))
        .is_empty()
    );
}

#[test]
fn a_condition_under_new_value_or_impossible_travel_names_that_method_s_signal() {
    for (method, signal, other) in [
        ("new_value", "a new value is the signal", "the travel"),
        (
            "impossible_travel",
            "the travel is the signal",
            "a new value",
        ),
    ] {
        let block = block(&json!({
            "queries": [{"query": "x", "new_value": ["@a"]}],
            "detection": {"method": method, "forget_after": "7d"},
            "cases": [{"condition": "a > 0"}],
        }));
        let messages: Vec<String> = block_findings(json_node(&block).node())
            .into_iter()
            .filter(|finding| finding.code == "datadog_condition")
            .map(|finding| finding.message)
            .collect();
        assert_eq!(messages.len(), 1, "{method}: {messages:?}");
        assert!(
            messages[0].contains(&format!("method: {method} takes no condition")),
            "{method}: {messages:?}"
        );
        assert!(messages[0].contains(signal), "{method}: {messages:?}");
        assert!(!messages[0].contains(other), "{method}: {messages:?}");
    }
}

fn third_party(keys: &Json) -> Vec<(&'static str, Vec<String>)> {
    let mut all = json!({
        "detection": {"method": "third_party"},
        "queries": [{"query": "source:guardduty", "group_by": ["@host"]}],
        "cases": [{"query": "@severity:high", "severity": "high"}],
    });
    for (key, value) in keys.as_object().unwrap_or(&serde_json::Map::new()) {
        all[key] = value.clone();
    }
    findings(&all)
}

#[test]
fn third_party_rules() {
    assert_eq!(third_party(&json!({})), Vec::new());
    // Unnamed and alike cases are Datadog's to take.
    assert_eq!(
        third_party(&json!({"cases": [{"query": "x"}, {"query": "y"}]})),
        Vec::new()
    );
    assert_eq!(
        third_party(&json!({"cases": [{"query": "x", "name": "a"}, {"query": "y", "name": "a"}]})),
        Vec::new()
    );
    assert_eq!(
        third_party(&json!({"cases": [{"severity": "high"}]})),
        vec![("datadog_third_party", at(&["cases", "0"]))]
    );
    assert_eq!(
        third_party(&json!({"cases": [{"query": "  "}]})),
        vec![("datadog_third_party", at(&["cases", "0", "query"]))]
    );
    assert_eq!(
        third_party(&json!({"cases": [{"query": 3}]})),
        vec![("datadog_third_party", at(&["cases", "0", "query"]))]
    );
    assert_eq!(
        third_party(&json!({"cases": [{"query": "x", "condition": "a > 1"}]})),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
    assert_eq!(
        third_party(&json!({"queries": [{"query": "x", "name": "a", "from": "logs"}]})),
        vec![
            ("datadog_third_party", at(&["queries", "0", "from"])),
            ("datadog_third_party", at(&["queries", "0", "name"])),
        ]
    );
    assert_eq!(
        third_party(
            &json!({"detection": {"method": "third_party", "signal_title": "t",
            "default_severity": "low", "default_notify": ["soc"]}})
        ),
        Vec::new()
    );
    assert_eq!(
        third_party(&json!({"detection": {"method": "third_party", "default_severity": "Low"}})),
        vec![("datadog_severity", at(&["detection", "default_severity"]))]
    );
    assert_eq!(
        findings(&json!({"detection": {"signal_title": "t"}})),
        vec![(
            "datadog_detection_option",
            at(&["detection", "signal_title"])
        )]
    );
    assert_eq!(
        findings(&json!({"cases": [{"condition": "a > 5", "query": "x"}]})),
        vec![("datadog_third_party", at(&["cases", "0", "query"]))]
    );
    let message = &block_findings(
        json_node(&block(
            &json!({"cases": [{"condition": "a > 5", "query": "x"}]}),
        ))
        .node(),
    )[0]
    .message;
    assert!(message.contains("not threshold"), "{message}");
}

fn sequence(steps: &Json, cases: &Json) -> Vec<(&'static str, Vec<String>)> {
    findings(&json!({
        "detection": {"method": "sequence", "steps": steps},
        "queries": [{"query": "x", "name": "failed"}, {"query": "y"}],
        "cases": cases,
    }))
}

fn two_steps() -> Json {
    json!([
        {"name": "first", "condition": "failed > 5", "window": "5m"},
        {"name": "second", "condition": "b > 0", "window": "1h", "within": "2h"},
    ])
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one case per sequence constraint, each a block and its findings"
)]
fn sequence_rules() {
    let cases = json!([{"condition": "second > 0"}]);
    assert_eq!(sequence(&two_steps(), &cases), Vec::new());
    assert_eq!(
        sequence(
            &two_steps(),
            &json!([{"condition": "first > 0 && second > 0"}])
        ),
        Vec::new()
    );
    let mut one = two_steps();
    one.as_array_mut().unwrap().truncate(1);
    assert_eq!(
        sequence(&one, &json!([{"condition": "first > 0"}])),
        vec![
            ("datadog_sequence", at(&["detection", "steps"])),
            ("datadog_sequence", at(&["queries", "1"])),
        ]
    );
    let eleven: Vec<Json> = (0..11)
        .map(|index| {
            json!({"name": format!("s{index}"), "condition": "failed > 0 && b > 0",
                "window": "5m", "within": if index == 0 { Json::Null } else { json!("5m") }})
        })
        .collect();
    let ten = Json::Array(eleven[..10].to_vec());
    assert_eq!(
        sequence(&ten, &json!([{"condition": "s9 > 0"}])),
        Vec::new()
    );
    assert_eq!(
        sequence(&Json::Array(eleven), &json!([{"condition": "s9 > 0"}])),
        vec![("datadog_sequence", at(&["detection", "steps"]))]
    );
    assert_eq!(
        sequence(&json!("x"), &cases)[0],
        ("datadog_sequence", at(&["detection", "steps"]))
    );
    // A case condition names steps, not queries, with whole numbers.
    assert_eq!(
        sequence(&two_steps(), &json!([{"condition": "failed > 0"}])),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
    assert_eq!(
        sequence(&two_steps(), &json!([{"condition": "second > 0.5"}])),
        vec![("datadog_condition", at(&["cases", "0", "condition"]))]
    );
    assert_eq!(
        sequence(&two_steps(), &json!([{"severity": "low"}])),
        vec![("datadog_condition", at(&["cases", "0"]))]
    );
    let steps = |change: &dyn Fn(&mut Vec<Json>)| {
        let mut steps = two_steps();
        change(steps.as_array_mut().unwrap());
        sequence(&steps, &cases)
    };
    assert_eq!(
        steps(&|steps| steps[0]["name"] = json!("second")),
        vec![("datadog_sequence", at(&["detection", "steps", "1", "name"])),]
    );
    assert_eq!(
        steps(&|steps| steps[0]["name"] = json!("First")),
        vec![("datadog_sequence", at(&["detection", "steps", "0", "name"]))]
    );
    assert_eq!(
        steps(&|steps| steps[1]["condition"] = json!("c > 0")),
        vec![
            (
                "datadog_sequence",
                at(&["detection", "steps", "1", "condition"])
            ),
            ("datadog_sequence", at(&["queries", "1"])),
        ]
    );
    assert_eq!(
        steps(&|steps| steps[1]["condition"] = json!("b > 0.5")),
        vec![
            (
                "datadog_sequence",
                at(&["detection", "steps", "1", "condition"])
            ),
            ("datadog_sequence", at(&["queries", "1"])),
        ]
    );
    assert_eq!(
        steps(&|steps| steps[1]["condition"] = json!("b >")),
        vec![
            (
                "datadog_sequence",
                at(&["detection", "steps", "1", "condition"])
            ),
            ("datadog_sequence", at(&["queries", "1"])),
        ]
    );
    assert_eq!(
        steps(&|steps| steps[1]["condition"] = json!(3)),
        vec![
            (
                "datadog_sequence",
                at(&["detection", "steps", "1", "condition"])
            ),
            ("datadog_sequence", at(&["queries", "1"])),
        ]
    );
    // A query compared with a query is read on both sides.
    assert_eq!(
        steps(&|steps| steps[1]["condition"] = json!("failed > b")),
        Vec::new()
    );
    assert_eq!(
        steps(&|steps| steps[0]["within"] = json!("1h")),
        vec![(
            "datadog_sequence",
            at(&["detection", "steps", "0", "within"])
        )]
    );
    assert_eq!(
        steps(&|steps| {
            steps[1].as_object_mut().unwrap().remove("within");
        }),
        vec![("datadog_sequence", at(&["detection", "steps", "1"]))]
    );
    for bad in [json!(0), json!("0"), json!("2d"), json!("7m")] {
        assert_eq!(
            steps(&|steps| steps[0]["window"] = bad.clone()),
            vec![(
                "datadog_duration",
                at(&["detection", "steps", "0", "window"])
            )],
            "{bad}"
        );
        assert_eq!(
            steps(&|steps| steps[1]["within"] = bad.clone()),
            vec![(
                "datadog_duration",
                at(&["detection", "steps", "1", "within"])
            )],
            "{bad}"
        );
    }
    assert_eq!(steps(&|steps| steps[0]["window"] = json!("1d")), Vec::new());
    assert_eq!(
        findings(&json!({"detection": {"method": "sequence"}, "cases": [{"condition": "x > 0"}]}))
            [0],
        ("datadog_detection_option", at(&["detection"]))
    );
    assert_eq!(
        findings(&json!({
            "detection": {"method": "sequence", "window": "5m", "steps": two_steps()},
            "queries": [{"query": "x", "name": "failed"}, {"query": "y"}],
            "cases": cases,
        })),
        vec![("datadog_detection_option", at(&["detection", "window"]))]
    );
    assert_eq!(
        findings(&json!({"detection": {"steps": two_steps()}})),
        vec![("datadog_detection_option", at(&["detection", "steps"]))]
    );
    let message = &block_findings(
        json_node(&block(&json!({
            "detection": {"method": "sequence", "steps": two_steps()},
            "queries": [{"query": "x", "name": "failed"}, {"query": "y"}],
            "cases": [{"condition": "failed > 0"}],
        })))
        .node(),
    )[0]
    .message;
    assert!(
        message.contains("names no step: the steps are first, second"),
        "{message}"
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one case per schedule and calculated-field constraint"
)]
fn schedules_and_calculated_fields() {
    let schedule = |schedule: Json| findings(&json!({"schedule": schedule}));
    for good in [
        "FREQ=HOURLY;INTERVAL=1",
        "FREQ=MINUTELY;INTERVAL=5",
        "FREQ=DAILY;BYHOUR=3;BYMINUTE=0",
        "FREQ=WEEKLY;BYDAY=MO",
        "FREQ=YEARLY;COUNT=3",
        "FREQ=HOURLY",
    ] {
        assert_eq!(
            schedule(json!({"rrule": good, "timezone": "Europe/Brussels"})),
            Vec::new(),
            "{good}"
        );
    }
    for bad in [
        "RRULE:FREQ=HOURLY",
        "freq=hourly",
        "FREQ=hourly",
        "FREQ=HOURLY;FREQ=DAILY",
        "FREQ=FORTNIGHTLY",
        "INTERVAL=1",
        "FREQ=HOURLY;INTERVAL=0",
        "FREQ=HOURLY;INTERVAL=01",
        "FREQ=HOURLY;COUNT=-1",
        "FREQ=HOURLY;INTERVAL=",
        "FREQ=HOURLY;DTSTART=20270101",
        "FREQ",
        "",
    ] {
        assert_eq!(
            schedule(json!({"rrule": bad, "timezone": "UTC"})),
            vec![("datadog_schedule", at(&["schedule", "rrule"]))],
            "{bad}"
        );
    }
    assert_eq!(
        schedule(json!({"rrule": 5, "timezone": "UTC"})),
        vec![("datadog_schedule", at(&["schedule", "rrule"]))]
    );
    let start = "2027-01-04T00:00:00";
    for (rrule, ok) in [
        ("FREQ=MINUTELY;INTERVAL=5", false),
        ("FREQ=MINUTELY;INTERVAL=29", false),
        ("FREQ=MINUTELY;INTERVAL=30", true),
        ("FREQ=SECONDLY;INTERVAL=1799", false),
        ("FREQ=SECONDLY;INTERVAL=1800", true),
        ("FREQ=MINUTELY", false),
        ("FREQ=HOURLY", true),
    ] {
        assert_eq!(
            schedule(json!({"rrule": rrule, "timezone": "UTC", "start": start})).is_empty(),
            ok,
            "{rrule}"
        );
    }
    for zone in ["Mars/Base", "", "utc", "Europe/brussels"] {
        assert_eq!(
            schedule(json!({"rrule": "FREQ=HOURLY", "timezone": zone})),
            vec![("datadog_schedule", at(&["schedule", "timezone"]))],
            "{zone}"
        );
    }
    for zone in ["UTC", "Etc/UTC", "America/New_York"] {
        assert_eq!(
            schedule(json!({"rrule": "FREQ=HOURLY", "timezone": zone})),
            Vec::new(),
            "{zone}"
        );
    }
    for bad in [
        "2027-01-04T00:00:00Z",
        "2027-01-04",
        "2027-01-04 00:00:00",
        "2027-02-30T00:00:00",
        "2027-01-04T24:00:00",
        "2027-01-04T00:00:00.5",
    ] {
        assert_eq!(
            schedule(json!({"rrule": "FREQ=HOURLY", "timezone": "UTC", "start": bad})),
            vec![("datadog_schedule", at(&["schedule", "start"]))],
            "{bad}"
        );
    }
    let fields = |fields: Json, scheduled: bool| {
        let mut keys = json!({"calculated_fields": fields});
        if scheduled {
            keys["schedule"] = json!({"rrule": "FREQ=HOURLY", "timezone": "UTC"});
        }
        findings(&keys)
    };
    let one = json!([{"name": "dom", "expression": "lower(@x)"}]);
    assert_eq!(fields(one.clone(), true), Vec::new());
    assert_eq!(
        fields(one, false),
        vec![("datadog_calculated_field", at(&["calculated_fields"]))]
    );
    assert_eq!(
        fields(
            json!([{"name": "my-dom.x_1", "expression": "a"}, {"name": "my-dom.x_1", "expression": "b"}]),
            true
        ),
        vec![(
            "datadog_calculated_field",
            at(&["calculated_fields", "1", "name"])
        )]
    );
    for bad in [
        json!("1dom"),
        json!("@dom"),
        json!(""),
        json!("d om"),
        json!(3),
    ] {
        assert_eq!(
            fields(json!([{"name": bad, "expression": "a"}]), true),
            vec![(
                "datadog_calculated_field",
                at(&["calculated_fields", "0", "name"])
            )],
            "{bad}"
        );
    }
    for bad in [json!(" "), json!(3)] {
        assert_eq!(
            fields(json!([{"name": "d", "expression": bad}]), true),
            vec![(
                "datadog_calculated_field",
                at(&["calculated_fields", "0", "expression"])
            )],
            "{bad}"
        );
    }
    let block = block(&json!({"calculated_fields": [{"name": "a"}, {"name": "b"}, 3]}));
    assert_eq!(
        calculated_field_names(json_node(&block).node()),
        vec!["a", "b"]
    );
}

#[test]
fn rule_references() {
    let query = |query: Json| findings(&json!({"queries": [query]}));
    let uuid = "00000000-0000-4000-8003-000000000110";
    assert_eq!(
        query(json!({"query": "*", "from": "signals", "rules": [uuid]})),
        Vec::new()
    );
    assert_eq!(
        query(json!({"query": "*", "rules": [uuid]})),
        vec![("datadog_rule_reference", at(&["queries", "0", "rules"]))]
    );
    assert_eq!(
        query(json!({"query": "*", "from": "logs", "rules": [uuid]})),
        vec![("datadog_rule_reference", at(&["queries", "0", "rules"]))]
    );
    for empty in [json!([]), json!(uuid)] {
        assert_eq!(
            query(json!({"query": "*", "from": "signals", "rules": empty})),
            vec![("datadog_rule_reference", at(&["queries", "0", "rules"]))]
        );
    }
    for bad in [
        json!("00000000-0000-4000-8003-00000000011"),
        json!("00000000-0000-4000-8003-0000000001100"),
        json!("00000000-0000-4000-8003-00000000011G"),
        json!("00000000-0000-4000-8003-00000000011A"),
        json!("00000000000040008003000000000110"),
        json!("00000000-0000-4000-8003-000000000110-0"),
        json!(3),
    ] {
        assert_eq!(
            query(json!({"query": "*", "from": "signals", "rules": [uuid, bad]})),
            vec![(
                "datadog_rule_reference",
                at(&["queries", "0", "rules", "1"])
            )],
            "{bad}"
        );
    }
    assert_eq!(
        query(json!({"query": "*", "from": "signals", "rules": [uuid, uuid]})),
        vec![(
            "datadog_rule_reference",
            at(&["queries", "0", "rules", "1"])
        )]
    );
}

/// One step converted on its own (`DatadogStep`, without the block's
/// checks): the window it read, and the kinds of the conversion's errors.
fn step_window(window: &Json) -> (Option<String>, Vec<crate::error::ErrorKind>) {
    let raw = json!({"name": "first", "condition": "failed > 5", "window": window});
    let mut cx = Context::new();
    let read = DatadogStep::from_node(json_node(&raw).node(), &mut cx).map(|step| step.window);
    let kinds = cx
        .into_errors()
        .into_iter()
        .map(|error| error.kind)
        .collect();
    (read, kinds)
}

/// A step's `window` is read as written, and the number `0` as `"0"`, so
/// the block's own check names the value (`datadog_duration`). A value of
/// another type is a type error.
#[test]
fn a_step_window_is_read_as_written_and_zero_as_text() {
    use crate::error::ErrorKind;
    for written in ["5m", "1h", "1d"] {
        assert_eq!(
            step_window(&json!(written)),
            (Some(written.to_owned()), Vec::new())
        );
    }
    assert_eq!(step_window(&json!(0)), (Some("0".to_owned()), Vec::new()));
    for other in [json!(true), json!(5), json!(null)] {
        let (read, kinds) = step_window(&other);
        assert_eq!(read, None, "{other}");
        assert!(
            matches!(kinds.as_slice(), [ErrorKind::InvalidType(_)]),
            "{other}: {kinds:?}"
        );
    }
}

/// A step's `window` is one of the windows but `0`; its `within` is that
/// or null.
#[test]
fn a_step_window_schema_lists_every_window_but_zero() {
    let schema = schemars::schema_for!(DatadogStep).to_value();
    let properties = &schema["properties"];
    let values: Vec<&str> = WINDOWS
        .iter()
        .map(|(text, _)| *text)
        .filter(|text| *text != "0")
        .collect();
    assert_eq!(values.len(), WINDOWS.len() - 1);
    assert_eq!(properties["window"]["type"], json!("string"));
    assert_eq!(properties["window"]["enum"], json!(values));
    assert_eq!(
        properties["within"]["anyOf"],
        json!([{"type": "string", "enum": values}, {"type": "null"}])
    );
}

/// The rules a rule names: each well-formed UUID under a `from: signals`
/// query, by query and item index; every other `rules` is a
/// `datadog_rule_reference` finding at its path, and names no rule.
#[test]
fn rule_references_lists_the_uuids_of_signals_queries() {
    let first = "00000000-0000-4000-8003-000000000110";
    let second = "00000000-0000-4000-8003-000000000111";
    let named = |queries: Json| {
        // The case condition names every query (a, b, ...), so the only
        // findings are those of rules.
        let names: Vec<String> = (0..queries.as_array().map_or(0, Vec::len))
            .map(|index| format!("{} > 0", default_query_name(index)))
            .collect();
        let keys = json!({"queries": queries, "cases": [{"condition": names.join(" && ")}]});
        let rule = json!({"configurations": {"datadog": block(&keys)}});
        let references = super::rule_references(json_node(&rule).node());
        (references, findings(&keys))
    };
    let reference = |query: usize, item: usize, uuid: &str| (query, item, uuid.to_owned());
    // No Datadog block, no references.
    assert_eq!(
        super::rule_references(json_node(&json!({"configurations": {}})).node()),
        Vec::new()
    );
    // A valid list, after a query that is not from signals.
    assert_eq!(
        named(json!([
            {"query": "*"},
            {"query": "*", "from": "signals", "rules": [first, second]},
        ])),
        (
            vec![reference(1, 0, first), reference(1, 1, second)],
            Vec::new()
        )
    );
    // rules on a query that is not from signals.
    for from in [json!({}), json!({"from": "logs"})] {
        let mut query = json!({"query": "*", "rules": [first]});
        for (key, value) in from.as_object().unwrap() {
            query[key] = value.clone();
        }
        assert_eq!(
            named(json!([query])),
            (
                Vec::new(),
                vec![("datadog_rule_reference", at(&["queries", "0", "rules"]))]
            ),
            "{from}"
        );
    }
    // An empty list.
    assert_eq!(
        named(json!([{"query": "*", "from": "signals", "rules": []}])),
        (
            Vec::new(),
            vec![("datadog_rule_reference", at(&["queries", "0", "rules"]))]
        )
    );
    // A UUID listed twice: both are read, the second is the finding.
    assert_eq!(
        named(json!([{"query": "*", "from": "signals", "rules": [first, first]}])),
        (
            vec![reference(0, 0, first), reference(0, 1, first)],
            vec![(
                "datadog_rule_reference",
                at(&["queries", "0", "rules", "1"])
            )]
        )
    );
    // Not a UUID: skipped, and the items after it keep their index.
    for bad in [json!("00000000-0000-4000-8003-00000000011A"), json!(3)] {
        assert_eq!(
            named(json!([{"query": "*", "from": "signals", "rules": [first, bad, second]}])),
            (
                vec![reference(0, 0, first), reference(0, 2, second)],
                vec![(
                    "datadog_rule_reference",
                    at(&["queries", "0", "rules", "1"])
                )]
            ),
            "{bad}"
        );
    }
}

/// A step name that is not of a query name's form says so, even when it
/// repeats; a well-formed name written twice is named as a repeat.
#[test]
fn a_step_name_finding_tells_a_malformed_name_from_a_repeat() {
    let messages = |names: [&str; 2]| -> Vec<(Vec<String>, String)> {
        let raw = block(&json!({
            "detection": {"method": "sequence", "steps": [
                {"name": names[0], "condition": "failed > 5", "window": "5m"},
                {"name": names[1], "condition": "b > 0", "window": "1h", "within": "2h"},
            ]},
            "queries": [{"query": "x", "name": "failed"}, {"query": "y"}],
            "cases": [{"condition": format!("{} > 0", names[1])}],
        }));
        block_findings(json_node(&raw).node())
            .into_iter()
            .filter(|finding| finding.code == "datadog_sequence")
            .map(|finding| (finding.field_path(), finding.message))
            .collect()
    };
    assert_eq!(messages(["first", "second"]), Vec::new());
    assert_eq!(
        messages(["second", "second"]),
        vec![(
            at(&["detection", "steps", "1", "name"]),
            "two steps go by the name \"second\"".to_owned()
        )]
    );
    let malformed = messages(["First", "First"]);
    assert_eq!(
        malformed
            .iter()
            .map(|(path, _)| path.clone())
            .collect::<Vec<_>>(),
        vec![
            at(&["detection", "steps", "0", "name"]),
            at(&["detection", "steps", "1", "name"]),
        ]
    );
    for (_, message) in &malformed {
        assert!(message.contains("is not a step name"), "{message}");
    }
}

/// A calculated field name that is not of the form says so, even when it
/// repeats; a well-formed name written twice is named as a repeat.
#[test]
fn a_calculated_field_finding_tells_a_malformed_name_from_a_repeat() {
    let messages = |names: [&str; 2]| -> Vec<(Vec<String>, String)> {
        let raw = block(&json!({
            "schedule": {"rrule": "FREQ=HOURLY", "timezone": "UTC"},
            "calculated_fields": [
                {"name": names[0], "expression": "lower(@a)"},
                {"name": names[1], "expression": "lower(@b)"},
            ],
        }));
        block_findings(json_node(&raw).node())
            .into_iter()
            .filter(|finding| finding.code == "datadog_calculated_field")
            .map(|finding| (finding.field_path(), finding.message))
            .collect()
    };
    assert_eq!(messages(["dom", "host"]), Vec::new());
    assert_eq!(
        messages(["dom", "dom"]),
        vec![(
            at(&["calculated_fields", "1", "name"]),
            "two calculated fields go by the name \"dom\"".to_owned()
        )]
    );
    let malformed = messages(["1dom", "1dom"]);
    assert_eq!(
        malformed
            .iter()
            .map(|(path, _)| path.clone())
            .collect::<Vec<_>>(),
        vec![
            at(&["calculated_fields", "0", "name"]),
            at(&["calculated_fields", "1", "name"]),
        ]
    );
    for (_, message) in &malformed {
        assert!(
            message.contains("is not a calculated field name"),
            "{message}"
        );
    }
}

#[test]
fn window_message_lists_every_window_choice() {
    let findings =
        block_findings(json_node(&block(&json!({"detection": {"window": "7m"}}))).node());
    let message = &findings[0].message;
    let every: Vec<&str> = WINDOWS.iter().map(|(text, _)| *text).collect();
    assert_eq!(
        *message,
        format!("window is {}, not \"7m\"", every.join(", ")),
        "{message}"
    );
}

#[test]
fn a_rule_has_a_datadog_block_enabled_or_not() {
    for (yaml, has) in [
        ("configurations:\n  datadog: {enabled: false}\n", true),
        ("configurations:\n  sentinel: {}\n", false),
        ("name: A\n", false),
    ] {
        let document = crate::node::load(yaml).unwrap();
        assert_eq!(has_block(document.root_node().unwrap()), has, "{yaml}");
    }
}

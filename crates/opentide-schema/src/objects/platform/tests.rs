//! The platform blocks' tests: the shared fields, Elastic's and Sysdig's
//! named checks, Sentinel's techniques and durations, and Splunk's
//! `advanced` table. Each block is a JSON value, read as the node the YAML
//! would give.

use garde::Validate;
use serde_json::{Value as Json, json};

use super::*;
use crate::Pins;

/// The block's errors, as a `ValidationError` shows them: each error's path
/// and message.
fn errors(platform: &str, block: &Json) -> String {
    match parse_platform_config(platform, json_node(block).node()) {
        Ok(_) => String::new(),
        Err(ParseError::Invalid(errors)) => errors
            .iter()
            .map(|error| {
                format!(
                    "{}: {}",
                    error.field_path().join("."),
                    crate::support::sdk_message(error)
                )
            })
            .collect::<Vec<_>>()
            .join("\n"),
        Err(ParseError::UnknownPlatform(message)) => message,
    }
}

fn valid(platform: &str, block: &Json) -> PlatformConfig {
    match parse_platform_config(platform, json_node(block).node()) {
        Ok(config) => config,
        Err(error) => panic!("{block}: {error:?}"),
    }
}

fn merged(base: &Json, overrides: &Json) -> Json {
    let mut out = base.clone();
    for (key, value) in overrides.as_object().unwrap() {
        out[key] = value.clone();
    }
    out
}

// ---------------------------------------------------------------------------
// The registry, the shared fields, QueryText.
// ---------------------------------------------------------------------------

#[test]
fn the_registry_is_closed_and_in_the_containers_order() {
    let keys: Vec<&str> = PLATFORM_CONFIG_MODELS
        .iter()
        .map(|entry| entry.key)
        .collect();
    assert_eq!(keys, crate::objects::RuleConfigurations::PLATFORMS);
    for entry in PLATFORM_CONFIG_MODELS {
        // Sysdig's newest revision is 1.1, which still reads a 1.0 block
        // (sysdig-1.1); every other platform has one revision, 1.0.
        if entry.key == "sysdig" {
            assert_eq!(entry.schema, "platform::sysdig::1.1");
            assert_eq!(entry.earlier, ["platform::sysdig::1.0"]);
        } else {
            assert_eq!(entry.schema, format!("platform::{}::1.0", entry.key));
            assert!(entry.earlier.is_empty(), "{}", entry.key);
        }
    }
    assert_eq!(registered_model("sysdig").unwrap().model, "SysdigConfig");
    assert_eq!(registered_model("sentinal"), None);
    assert_eq!(SysdigConfig::platform(), "sysdig");
    assert_eq!(MicrosoftDefenderConfig::platform(), "microsoft_defender");
    assert_eq!(
        parse_platform_config("sentinal", json_node(&json!({})).node()),
        Err(ParseError::UnknownPlatform(
            "Unknown platform \"sentinal\"".to_owned()
        ))
    );
}

#[test]
fn a_block_names_its_own_schema_or_none() {
    let block = json!({"status": "STAGING", "query": "q", "schema": "platform::splunk::1.0"});
    assert!(matches!(valid("splunk", &block), PlatformConfig::Splunk(_)));
    let wrong = merged(&block, &json!({"schema": "splunk::2.1"}));
    assert_eq!(
        errors("splunk", &wrong),
        "schema: unknown platform schema \"splunk::2.1\": this block's schema is \
         \"platform::splunk::1.0\""
    );
    let other = merged(&block, &json!({"schema": "platform::sentinel::1.0"}));
    assert!(errors("splunk", &other).contains("this block's schema is \"platform::splunk::1.0\""));
    let PlatformConfig::Splunk(splunk) = valid("splunk", &merged(&block, &json!({"schema": null})))
    else {
        unreachable!()
    };
    assert_eq!(splunk.platform_schema, None);
    // `populate_by_name`: the field's own name reads too.
    let PlatformConfig::Splunk(splunk) = valid(
        "splunk",
        &json!({"status": "S", "query": "q", "platform_schema": "platform::splunk::1.0"}),
    ) else {
        unreachable!()
    };
    assert_eq!(
        splunk.platform_schema.as_deref(),
        Some("platform::splunk::1.0")
    );
}

#[test]
fn status_is_required_on_every_block() {
    for entry in PLATFORM_CONFIG_MODELS {
        let found = errors(entry.key, &json!({}));
        assert!(
            found.contains("status: Field required"),
            "{}: {found}",
            entry.key
        );
    }
}

#[test]
fn crowdstrike_trigger_and_outcome_take_what_deploy_takes() {
    // B2 (smoke test): `trigger: sometimes` and `outcome: banana` passed
    // `validate` and the dry run, and failed the deploy.
    let block = |trigger: &str, outcome: &str| {
        json!({"status": "S", "query": "x",
               "details": {"trigger": trigger, "outcome": outcome},
               "schedule": {"frequency": "1h", "lookback": "1h"}})
    };
    assert_eq!(
        errors("crowdstrike", &block("sometimes", "banana")),
        "details.trigger: deploy takes verbose or summary (any case), not \"sometimes\"\n\
         details.outcome: deploy takes detection or incident (any case), not \"banana\""
    );
    for (trigger, outcome) in [("verbose", "detection"), ("Summary", "INCIDENT")] {
        assert_eq!(
            errors("crowdstrike", &block(trigger, outcome)),
            "",
            "{trigger}"
        );
    }
}

#[test]
fn a_block_severity_takes_what_deploy_maps() {
    // #1751: CrowdStrike's `details.severity: low` and Defender's
    // `alert.severity: medium` passed `validate`, and the deploy (and its
    // dry run) refused them ("Invalid Severity", "\"medium\"").
    let crowdstrike = |severity: Json| {
        json!({"status": "S", "query": "x",
               "details": {"trigger": "verbose", "outcome": "detection", "severity": severity},
               "schedule": {"frequency": "1h", "lookback": "1h"}})
    };
    let defender = |severity: Json| {
        json!({"status": "S", "query": "x", "schedule": {"frequency": "1H"},
               "alert": {"severity": severity}})
    };
    let expected = "deploy takes Informational, Low, Medium, High or Critical (exact case)";
    assert_eq!(
        errors("crowdstrike", &crowdstrike(json!("low"))),
        format!("details.severity: {expected}, not \"low\"; did you mean \"Low\"?")
    );
    // Defender's is its own constraint (microsoft-defender-1.0).
    assert_eq!(
        errors("microsoft_defender", &defender(json!("Severe"))),
        "alert.severity: alert.severity \"Severe\" is not Informational, Low, Medium, High or \
         Critical (exact case)"
    );
    // The five names, `null` and an empty string (deploy reads both as
    // unset: the rule's `response.alert_severity`) pass.
    let mut accepted: Vec<Json> = SEVERITIES.iter().map(|name| json!(name)).collect();
    accepted.extend([json!(null), json!("")]);
    for severity in accepted {
        assert_eq!(
            errors("crowdstrike", &crowdstrike(severity.clone())),
            "",
            "{severity}"
        );
        assert_eq!(
            errors("microsoft_defender", &defender(severity.clone())),
            "",
            "{severity}"
        );
    }
    // garde says the same of a model built another way.
    let pins = Pins::default();
    assert!(garde_optional_severity(&Some("HIGH".into()), &pins).is_err());
    assert!(garde_optional_severity(&Some("High".into()), &pins).is_ok());
    assert!(garde_optional_severity(&None, &pins).is_ok());
}

#[test]
fn every_query_text_refuses_a_blank_query() {
    for (platform, block) in [
        ("splunk", json!({"status": "S"})),
        ("carbon_black_cloud", json!({"status": "S"})),
        (
            "crowdstrike",
            json!({"status": "S", "details": {"trigger": "verbose", "outcome": "detection"},
                   "schedule": {"frequency": "1h", "lookback": "1h"}}),
        ),
        (
            "sentinel",
            json!({"status": "S", "scheduling": {}, "alert": {}}),
        ),
        (
            "microsoft_defender",
            json!({"status": "S", "schedule": {"frequency": "NRT"}}),
        ),
    ] {
        for blank in ["", "   ", "\n\t", "\r\n", "\u{a0}"] {
            let found = errors(platform, &merged(&block, &json!({"query": blank})));
            assert_eq!(found, "query: query must not be empty", "{platform}");
        }
        assert_eq!(
            errors(platform, &merged(&block, &json!({"query": "x"}))),
            ""
        );
    }
    assert_eq!(check_query_text(" x "), Ok(()));
}

#[test]
fn legacy_keys_are_declared_empty_and_the_pre_pass_keeps_the_block() {
    assert_eq!(legacy_keys("ElasticConfig"), &[]);
    assert_eq!(legacy_keys("SysdigConfig"), &[]);
    assert_eq!(legacy_keys("SentinelConfig"), &[]);
    let block = json_node(&json!({"status": "S", "interval": "5m"}));
    let filled = fill_legacy_keys("ElasticConfig", block.node());
    assert!(filled.node().same_value(block.node()));
}

#[test]
fn legacy_external_id_keys_are_superseded_by_external_id_in_rule() {
    for key in ["rule_id", "rule_id_bundle", "rule_id::prod"] {
        assert!(is_legacy_external_id_key(key), "{key}");
        let path = [
            "configurations".to_owned(),
            "splunk".to_owned(),
            key.to_owned(),
        ];
        assert!(is_superseded(&path), "{key}");
    }
    for key in ["rule", "rule_ids", "id"] {
        assert!(!is_legacy_external_id_key(key), "{key}");
    }
    let deeper: Vec<String> = ["configurations", "splunk", "rule_id", "x"]
        .map(str::to_owned)
        .to_vec();
    assert!(!is_superseded(&deeper));
}

#[test]
fn named_checks_are_registered_by_name() {
    assert_eq!(
        named_check("elastic_rule_shape").unwrap().model,
        "ElasticConfig"
    );
    assert_eq!(
        named_check("sysdig_rule_shape").unwrap().model,
        "SysdigConfig"
    );
    assert!(named_check("splunk_rule_shape").is_none());
    let codes: BTreeSet<&str> = ["b", "a"].into_iter().collect();
    assert_eq!(
        codes_message("ElasticConfig", &codes),
        "ElasticConfig validation failed with code(s): a, b"
    );
}

// ---------------------------------------------------------------------------
// elastic_rule_shape.
// ---------------------------------------------------------------------------

const ELASTIC: &str = "configurations.elastic";

#[test]
fn elastic_omitted_status_is_the_missing_field() {
    let found = errors(
        "elastic",
        &json!({"type": "query", "query": "process.name: *", "index": ["logs-*"]}),
    );
    assert_eq!(found, "status: Field required");
    let _ = ELASTIC;
}

#[test]
fn elastic_invalid_rfc_block_reports_all_three_codes() {
    let found = errors(
        "elastic",
        &json!({"enabled": true, "schema": "platform::elastic::1.0", "status": "STAGING",
                "type": "esql", "language": "kuery", "query": "FROM logs-* | LIMIT 10",
                "index": ["logs-*"], "suppression": {"duration": "1h"}}),
    );
    assert!(
        found.starts_with(
            ": ElasticConfig validation failed with code(s): esql_source, language, \
                          suppression_shape ("
        ),
        "{found}"
    );
    assert!(
        found.contains("`language` (`kuery` or `lucene`) applies to `type: query`, `threshold`"),
        "{found}"
    );
    assert!(found.contains("`index` set on `type: esql`"), "{found}");
}

/// #1950: the codes a before-validator found are data on the error
/// (`SchemaError::codes`, sorted), not only words in its message; every other
/// error carries none.
#[test]
fn a_coded_before_validator_carries_its_codes_as_data() {
    let block = json!({"enabled": true, "schema": "platform::elastic::1.0", "status": "STAGING",
        "type": "esql", "language": "kuery", "query": "FROM logs-* | LIMIT 10",
        "index": ["logs-*"], "suppression": {"duration": "1h"}});
    let Err(ParseError::Invalid(found)) =
        parse_platform_config("elastic", json_node(&block).node())
    else {
        panic!("the block is invalid");
    };
    let [error] = found.as_slice() else {
        panic!("one error: {found:?}");
    };
    assert_eq!(
        error.codes,
        ["esql_source", "language", "suppression_shape"]
    );
    assert_eq!(
        error.kind,
        crate::ErrorKind::InvalidValue(crate::ValueRule::Invalid)
    );
    assert!(error.message.starts_with(
        "ElasticConfig validation failed with code(s): esql_source, language, suppression_shape"
    ));
    // A lone duration is placed at its value and still carries its code.
    let block = merged(
        &elastic_base(),
        &json!({"scheduling": {"lookback": "soon"}}),
    );
    let Err(ParseError::Invalid(found)) =
        parse_platform_config("elastic", json_node(&block).node())
    else {
        panic!("the block is invalid");
    };
    assert_eq!(found[0].codes, ["duration"]);
    // A field error is not a coded finding.
    let Err(ParseError::Invalid(found)) =
        parse_platform_config("elastic", json_node(&json!({"type": "query"})).node())
    else {
        panic!("the block is invalid");
    };
    assert!(
        found.iter().all(|error| error.codes.is_empty()),
        "{found:?}"
    );
}

#[test]
fn elastic_language_on_another_type_says_why_and_what_to_do() {
    // E2E-3 (#1729): `language: eql` on a `type: eql` rule was "code(s):
    // language" with no reason.
    for (rule_type, extra) in [
        ("eql", json!({"eql": {"query": "any where true"}})),
        ("esql", json!({"query": "FROM logs-* | LIMIT 10"})),
        (
            "machine_learning",
            json!({"machine_learning": {"job_id": ["j"], "anomaly_threshold": 50}}),
        ),
    ] {
        let block = merged(
            &elastic_base(),
            &merged(&json!({"type": rule_type, "language": rule_type}), &extra),
        );
        let found = errors("elastic", &block);
        assert!(
            found.contains(
                "ElasticConfig validation failed with code(s): language (`language` (`kuery` or \
                 `lucene`) applies to `type: query`, `threshold`, `new_terms` and `threat_match`, \
                 not to `type: "
            ),
            "{rule_type}: {found}"
        );
        let why = match rule_type {
            "eql" => "whose query is EQL",
            "esql" => "whose query is ES|QL",
            _ => "which has no query",
        };
        assert!(
            found.contains(&format!(
                "not to `type: {rule_type}`, {why}: remove `language` from the block)"
            )),
            "{rule_type}: {found}"
        );
    }
}

/// `language` is the event query's language on the types the message names:
/// it is not refused there (the first wording said it applied to `query` only).
#[test]
fn elastic_language_is_accepted_where_the_message_says_it_applies() {
    for block in [
        json!({"type": "query", "language": "lucene"}),
        json!({"type": "threshold", "language": "lucene",
               "threshold": {"field": ["user.name"], "value": 5}}),
        json!({"type": "new_terms", "language": "kuery",
               "new_terms": {"fields": ["user.name"], "history_window_start": "14d"}}),
    ] {
        let found = errors("elastic", &merged(&elastic_base(), &block));
        assert!(!found.contains("language"), "{block}: {found}");
    }
}

#[test]
fn elastic_sources_on_an_esql_rule_say_which_and_where_the_events_come_from() {
    let block = merged(
        &elastic_base(),
        &json!({"type": "esql", "query": "FROM logs-* | LIMIT 10",
                "index": ["logs-*"], "data_view_id": "dv"}),
    );
    let found = errors("elastic", &block);
    assert!(
        found.contains(
            "`index`, `data_view_id` set on `type: esql`, where the query's `FROM` command \
             names the sources: remove them"
        ),
        "{found}"
    );
}

#[test]
fn elastic_constraint_codes() {
    for (code, block) in [
        (
            "type_block",
            json!({"type": "query", "query": "x", "threshold": {"field": [], "value": 1}}),
        ),
        (
            "type_block",
            json!({"type": "query", "query": "x", "interval": "5m"}),
        ),
        (
            "type_block",
            json!({"type": "query", "query": "x", "alert_suppression": {"duration": "1h"}}),
        ),
        (
            "language",
            json!({"type": "eql", "query": "x", "language": "kuery"}),
        ),
        (
            "esql_source",
            json!({"type": "esql", "query": "FROM x", "data_view_id": "d"}),
        ),
        (
            "index_xor_data_view",
            json!({"type": "query", "query": "x", "index": ["a"], "data_view_id": "d"}),
        ),
        (
            "index_list",
            json!({"type": "query", "query": "x", "index": "logs-*"}),
        ),
        (
            "suppression_shape",
            json!({"type": "threshold", "query": "x",
            "threshold": {"field": [], "value": 1},
            "suppression": {"group_by": ["a"], "duration": "1h"}}),
        ),
        (
            "new_terms_fields",
            json!({"type": "new_terms", "query": "x",
            "new_terms": {"fields": ["a", "b", "c", "d"], "history_window_start": "7d"}}),
        ),
        (
            "threshold_fields",
            json!({"type": "threshold", "query": "x", "threshold": {"field": [], "value": 0}}),
        ),
        (
            "risk_score",
            json!({"type": "query", "query": "x", "risk": {"score": 101}}),
        ),
        (
            "duration",
            json!({"type": "query", "query": "x", "scheduling": {"interval": "5min", "lookback": "1m"}}),
        ),
        (
            "filter_shape",
            json!({"type": "query", "query": "x", "filters": [{"field": "a", "value": "b", "meta": {}}]}),
        ),
        (
            "exception_type",
            json!({"type": "query", "query": "x", "exceptions": {"lists": [
            {"id": "1", "list_id": "l1", "namespace_type": "single", "type": "invalid_type"}]}}),
        ),
        (
            "response_action",
            json!({"type": "query", "query": "x", "actions": {"respond": [{"endpoint": "reboot-now"}]}}),
        ),
    ] {
        let block = merged(&json!({"status": "STAGING"}), &block);
        let codes = elastic::block_codes(json_node(&block).node());
        assert!(codes.contains(code), "{code}: {block} gave {codes:?}");
        assert!(errors("elastic", &block).contains(code), "{code}");
    }
}

/// A boolean is no integer (`true` is not `1`): in
/// `threshold.value`, `risk` or `risk.score` it is the field type's
/// `expected_integer` on the value (for the `int | ElasticRisk` union, one error naming
/// an integer), never read as 0 or 1 by the block's constraints.
#[test]
fn elastic_booleans_are_not_integers() {
    for (overrides, path) in [
        (
            json!({"type": "threshold", "query": "x", "threshold": {"value": false}}),
            "threshold.value",
        ),
        (
            json!({"type": "threshold", "query": "x", "threshold": {"value": true}}),
            "threshold.value",
        ),
        (json!({"type": "query", "query": "x", "risk": true}), "risk"),
        (
            json!({"type": "query", "query": "x", "risk": {"score": true}}),
            "risk",
        ),
    ] {
        let block = merged(&json!({"status": "STAGING"}), &overrides);
        assert!(
            elastic::block_codes(json_node(&block).node()).is_empty(),
            "{block}"
        );
        let found = errors("elastic", &block);
        assert!(
            found.lines().any(|line| line.starts_with(path)
                && (line.contains("valid integer") || line.contains("expected an integer"))),
            "{block}: {found}"
        );
    }
}

#[test]
fn elastic_machine_learning_job_id_passthrough() {
    for job_id in [json!("rare_process_by_host"), json!(["job_one", "job_two"])] {
        let PlatformConfig::Elastic(config) = valid(
            "elastic",
            &json!({"status": "STAGING", "type": "machine_learning",
                    "machine_learning": {"job_id": job_id, "anomaly_threshold": 50}}),
        ) else {
            unreachable!()
        };
        assert_eq!(
            serde_json::to_value(config.machine_learning.unwrap().job_id).unwrap(),
            job_id
        );
    }
}

fn elastic_base() -> Json {
    json!({"status": "STAGING", "type": "query", "query": "process.name: *"})
}

#[test]
fn elastic_rejects_with_a_code_not_a_crash() {
    for (overrides, code) in [
        (
            json!({"actions": {"respond": [{"osquery": {"timeout": 60}}]}}),
            "response_action",
        ),
        (
            json!({"actions": {"respond": [{"endpoint": "isolate", "bogus": 1}]}}),
            "response_action",
        ),
        (
            json!({"actions": {"respond": [{"action_type_id": ".osquery", "params": {}}]}}),
            "response_action",
        ),
        (json!({"filters": [{}]}), "filter_shape"),
        (json!({"filters": [{"meta": {}}]}), "filter_shape"),
        (
            json!({"filters": [{"meta": {"negate": false}, "query": {"match_all": {}}, "negate": true}]}),
            "filter_shape",
        ),
        (json!({"severity": "Hgh"}), "severity"),
        (json!({"severity": {"default": "urgent"}}), "severity"),
        (json!({"suppression": "1h"}), "suppression_shape"),
        (
            json!({"suppression": {"group_by": "host.name"}}),
            "suppression_shape",
        ),
        (
            json!({"type": "threshold", "threshold": {"value": "x"}, "suppression": {"duration": "1h"}}),
            "threshold_fields",
        ),
        (
            json!({"type": "new_terms", "new_terms": {"fields": "user.name", "history_window_start": "14d"}}),
            "new_terms_fields",
        ),
    ] {
        let block = merged(&elastic_base(), &overrides);
        assert!(errors("elastic", &block).contains(code), "{code}: {block}");
    }
}

/// The block's constraints read a value by its type, not by whether it is
/// empty or zero: `false` and `0` are values a key is set to, an osquery
/// action's `query` and a `group_by` field are names (non-empty strings),
/// and only a sequence's items are judged (the field's type refuses any
/// other value).
#[test]
fn elastic_block_codes_read_values_by_type() {
    let codes = |overrides: Json| {
        elastic::block_codes(
            json_node(&merged(
                &json!({"status": "STAGING", "type": "query", "query": "x"}),
                &overrides,
            ))
            .node(),
        )
    };
    for (overrides, code) in [
        (json!({"type": "eql", "language": false}), "language"),
        (json!({"type": "esql", "index": 0}), "esql_source"),
        (
            json!({"index": ["a"], "data_view_id": 0}),
            "index_xor_data_view",
        ),
        (json!({"query": ""}), "type_block"),
        (
            json!({"actions": {"respond": [{"osquery": {"query": 1}}]}}),
            "response_action",
        ),
        (
            json!({"suppression": {"group_by": [1], "duration": "1h"}}),
            "suppression_shape",
        ),
    ] {
        assert!(
            codes(overrides.clone()).contains(code),
            "{code}: {overrides}"
        );
    }
    for overrides in [
        json!({"query": 0}),
        json!({"query": false}),
        json!({"actions": {"respond": [{"osquery": {"query": "select 1"}}]}}),
        json!({"exceptions": {"lists": "ab"}}),
        json!({"actions": {"respond": {"endpoint": "isolate"}}}),
    ] {
        assert!(codes(overrides.clone()).is_empty(), "{overrides}");
    }
}

#[test]
fn elastic_accepts_the_alert_severity_vocabulary() {
    for severity in [
        json!("Informational"),
        json!("low"),
        json!("High"),
        json!({"default": "Critical"}),
    ] {
        valid(
            "elastic",
            &merged(&elastic_base(), &json!({"severity": severity})),
        );
    }
}

#[test]
fn elastic_empty_duration_reports_duration() {
    for overrides in [
        json!({"scheduling": {"interval": ""}}),
        json!({"scheduling": {"lookback": ""}}),
        json!({"suppression": {"group_by": ["host.name"], "duration": ""}}),
        json!({"type": "threshold", "threshold": {"field": ["host.name"], "value": 5},
               "suppression": {"duration": ""}}),
        json!({"type": "new_terms", "new_terms": {"fields": ["user.name"], "history_window_start": ""}}),
    ] {
        let block = merged(&elastic_base(), &overrides);
        assert!(errors("elastic", &block).contains("duration"), "{block}");
    }
}

#[test]
fn elastic_bad_duration_names_its_field_value_and_form() {
    // B3 (smoke test): `history_window_start: now-14d` was "ElasticConfig
    // validation failed with code(s): duration" at the block, with no hint
    // of the form (`14d`; deploy adds `now-`).
    let block = merged(
        &elastic_base(),
        &json!({"type": "new_terms",
                "new_terms": {"fields": ["user.name"], "history_window_start": "now-14d"}}),
    );
    assert_eq!(
        errors("elastic", &block),
        "new_terms.history_window_start: ElasticConfig validation failed with code(s): duration \
         (\"now-14d\" is not a duration: a number and a unit, s, m, h or d, such as `14d`; \
         deploy adds `now-`)"
    );
    // Two at once, or with another code: named, and placed at the block.
    let block = merged(
        &elastic_base(),
        &json!({"scheduling": {"interval": "5 minutes", "lookback": "soon"}}),
    );
    let found = errors("elastic", &block);
    assert!(
        found.starts_with(": ElasticConfig validation failed with code(s): duration ("),
        "{found}"
    );
    assert!(found.contains("scheduling.lookback \"soon\""), "{found}");
    assert!(
        found.contains("scheduling.interval \"5 minutes\""),
        "{found}"
    );
}

#[test]
fn elastic_durations_past_the_deployable_bound_report_duration() {
    // #1982: the seconds of a 40-digit lookback saturate at `u128::MAX`, and
    // deploy wrote `now-340282366920938463463374607431768211455s`.
    let huge = "9".repeat(40) + "s";
    let block = merged(&elastic_base(), &json!({"scheduling": {"lookback": huge}}));
    assert_eq!(
        errors("elastic", &block),
        format!(
            "scheduling.lookback: ElasticConfig validation failed with code(s): duration \
             (\"{huge}\" is longer than a rule can be deployed with: at most \
             9223372036854775807 seconds)"
        )
    );
    // The bound itself is a duration; a second more is not, in every field.
    let max = "9223372036854775807s";
    let over = "9223372036854775808s";
    for (field, overrides) in [
        ("lookback", json!({"scheduling": {"lookback": max}})),
        ("interval", json!({"scheduling": {"interval": max}})),
    ] {
        let block = merged(&elastic_base(), &overrides);
        assert!(!errors("elastic", &block).contains("duration"), "{field}");
    }
    for overrides in [
        json!({"scheduling": {"lookback": over}}),
        json!({"scheduling": {"interval": over}}),
        json!({"scheduling": {"interval": "106751991167301d"}}),
        json!({"suppression": {"group_by": ["host.name"], "duration": over}}),
        json!({"type": "new_terms", "new_terms": {"fields": ["user.name"], "history_window_start": over}}),
    ] {
        let block = merged(&elastic_base(), &overrides);
        assert!(errors("elastic", &block).contains("duration"), "{block}");
    }
}

#[test]
fn elastic_non_object_scheduling_is_a_shape_error() {
    for scheduling in [json!("5m"), json!(["5m"]), json!(5)] {
        let found = errors(
            "elastic",
            &merged(&elastic_base(), &json!({"scheduling": scheduling})),
        );
        assert!(found.contains("scheduling"), "{found}");
        assert!(!found.contains("duration"), "{found}");
    }
}

#[test]
fn elastic_non_ascii_digits_report_duration() {
    for overrides in [
        json!({"scheduling": {"interval": "\u{ff15}m"}}),
        json!({"scheduling": {"lookback": "\u{663}h"}}),
        json!({"suppression": {"group_by": ["host.name"], "duration": "PT\u{661}H"}}),
    ] {
        let block = merged(&elastic_base(), &overrides);
        assert!(errors("elastic", &block).contains("duration"), "{block}");
    }
}

#[test]
fn elastic_round_trips_through_its_serialised_form() {
    let block = merged(
        &elastic_base(),
        &json!({"scheduling": {"interval": "5m"}, "severity": {"default": "High"},
                "risk": 30, "integration": ["windows", {"package": "endpoint"}],
                "suppression": {"group_by": ["host.name"]}}),
    );
    let PlatformConfig::Elastic(config) = valid("elastic", &block) else {
        unreachable!()
    };
    let again = serde_json::to_value(&config).unwrap();
    let PlatformConfig::Elastic(reread) = valid("elastic", &again) else {
        unreachable!()
    };
    assert_eq!(reread, config);
    assert!(config.validate_with(&Pins::default()).is_ok());
}

// ---------------------------------------------------------------------------
// sysdig_rule_shape.
// ---------------------------------------------------------------------------

fn rule() -> Json {
    json!({"status": "STAGING", "condition": "spawned_process and container"})
}

fn tuning() -> Json {
    json!({"status": "STAGING", "append_to_rule": "Terminal shell in container"})
}

#[test]
fn sysdig_specification_invalid_fixture_reports_both_codes() {
    let block = merged(
        &tuning(),
        &json!({"condition": "and not proc.pname = sshd", "output": "Shell spawned",
                "priority": "ERROR",
                "exceptions": [{"name": "misaligned", "fields": ["proc.name", "proc.pname"], "comps": ["="]}]}),
    );
    let found = errors("sysdig", &block);
    assert!(found.contains("sysdig_tuning_keys"), "{found}");
    assert!(found.contains("sysdig_exception_shape"), "{found}");
}

#[test]
fn sysdig_omitted_status_is_the_missing_field_not_a_code() {
    assert_eq!(
        errors("sysdig", &json!({"condition": "x"})),
        "status: Field required"
    );
}

fn sysdig_shape_and_tuning_cases() -> Vec<(&'static str, Json)> {
    let (r, t) = (rule(), tuning());
    vec![
        ("sysdig_rule_shape", json!({"status": "STAGING"})),
        (
            "sysdig_rule_shape",
            json!({"status": "STAGING", "condition": "   "}),
        ),
        ("sysdig_rule_shape", t.clone()),
        ("sysdig_rule_shape", merged(&t, &json!({"exceptions": []}))),
        (
            "sysdig_rule_shape",
            merged(&t, &json!({"append_to_rule": " ", "condition": "and x"})),
        ),
        (
            "sysdig_tuning_keys",
            merged(&t, &json!({"condition": "and x", "source": "syscall"})),
        ),
        (
            "sysdig_tuning_keys",
            merged(&t, &json!({"condition": "and x", "policies": ["p"]})),
        ),
        (
            "sysdig_tuning_keys",
            merged(&t, &json!({"condition": "and x", "name": "Renamed"})),
        ),
        (
            "sysdig_priority",
            merged(&r, &json!({"priority": "SEVERE"})),
        ),
        (
            "sysdig_exception_shape",
            merged(&r, &json!({"exceptions": [{"name": "", "fields": "a"}]})),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": "a", "comps": "="}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": "a", "values": [["x"]]}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": ["a", "b"], "values": [["x"]]}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": ["a"], "comps": ["like"]}]}),
            ),
        ),
        (
            "sysdig_definition_name",
            merged(&r, &json!({"lists": [{"name": "my-list", "items": ["a"]}]})),
        ),
        (
            "sysdig_definition_name",
            merged(&r, &json!({"macros": [{"name": "and", "condition": "x"}]})),
        ),
        (
            "sysdig_definition_duplicate",
            merged(
                &r,
                &json!({"macros": [{"name": "dup", "condition": "x"}],
            "lists": [{"name": "dup", "items": ["a"]}]}),
            ),
        ),
    ]
}

fn sysdig_exception_and_definition_cases() -> Vec<(&'static str, Json)> {
    let r = rule();
    vec![
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": "a", "comps": ["in"]}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": "a", "comps": "exists"}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": ["a"], "comps": ["in oneof"]}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": ["a"], "comps": ["startswith  anyof"]}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": ["a"], "values": [[{"k": "v"}]]}]}),
            ),
        ),
        (
            "sysdig_exception_shape",
            merged(
                &r,
                &json!({"exceptions": [{"name": "e", "fields": ["a"], "values": [[["x", ["y"]]]]}]}),
            ),
        ),
        (
            "sysdig_definition_order",
            merged(
                &r,
                &json!({"condition": "loop_a", "macros": [
            {"name": "loop_a", "condition": "loop_b"}, {"name": "loop_b", "condition": "x.y = 1"}]}),
            ),
        ),
        (
            "sysdig_definition_order",
            merged(
                &r,
                &json!({"macros": [{"name": "self", "condition": "self and x.y = 1"}]}),
            ),
        ),
        (
            "sysdig_list_in_value",
            merged(
                &r,
                &json!({"lists": [{"name": "shells", "items": ["bash"]}],
            "exceptions": [{"name": "e", "fields": ["proc.name"], "values": [["shells"]]}]}),
            ),
        ),
        (
            "sysdig_list_in_value",
            merged(
                &r,
                &json!({"lists": [{"name": "shells", "items": ["bash"]}],
            "exceptions": [{"name": "e", "fields": "proc.cmdline", "values": ["run shells"]}]}),
            ),
        ),
    ]
}

#[test]
fn sysdig_each_constraint_reports_its_code() {
    let mut cases = sysdig_shape_and_tuning_cases();
    cases.extend(sysdig_exception_and_definition_cases());
    for (code, block) in cases {
        let codes = sysdig::block_codes(json_node(&block).node());
        assert!(codes.contains(code), "{code}: {block} gave {codes:?}");
        assert!(errors("sysdig", &block).contains(code), "{code}");
    }
}

/// #3446: a source Sysdig does not run is refused at `source`, with the
/// source to write; one only Sysdig-managed policies hold is refused too.
/// Neither is a named-check code, so a block whose only fault it is converts.
#[test]
fn sysdig_source_is_one_sysdig_runs() {
    let r = rule();
    let upstream = merged(&r, &json!({"source": "aws_cloudtrail"}));
    let found = errors("sysdig", &upstream);
    assert!(
        found.starts_with("source: ") && found.contains("`awscloudtrail`"),
        "{found}"
    );
    let issue = sysdig::source_issue(json_node(&upstream).node()).unwrap();
    assert_eq!(issue.code, "sysdig_source_unknown");
    assert_eq!(issue.suggestion, Some("awscloudtrail"));
    assert!(sysdig::block_codes(json_node(&upstream).node()).is_empty());
    let errors_of = |block: &Json| match parse_platform_config("sysdig", json_node(block).node()) {
        Err(ParseError::Invalid(errors)) => errors,
        other => panic!("{block}: {other:?}"),
    };
    let [error] = errors_of(&upstream).try_into().unwrap();
    assert_eq!(
        error.kind,
        crate::ErrorKind::Constraint("sysdig_source_unknown")
    );
    assert_eq!(error.field_path(), ["source"]);
    assert_eq!(error.input.as_deref(), Some("aws_cloudtrail"));
    assert_eq!(
        error.context.get("suggestion").map(String::as_str),
        Some("awscloudtrail")
    );

    let typo = merged(&r, &json!({"source": "gcp_auditlogs"}));
    let issue = sysdig::source_issue(json_node(&typo).node()).unwrap();
    assert_eq!(issue.suggestion, Some("gcp_auditlog"));
    let plugin = merged(&r, &json!({"source": "my_plugin"}));
    let issue = sysdig::source_issue(json_node(&plugin).node()).unwrap();
    assert_eq!(issue.suggestion, None);
    assert!(
        issue.message.contains("`awscloudtrail`"),
        "{}",
        issue.message
    );

    let managed = merged(&r, &json!({"source": "observation"}));
    let [error] = errors_of(&managed).try_into().unwrap();
    assert_eq!(
        error.kind,
        crate::ErrorKind::Constraint("sysdig_source_managed_only")
    );
    assert!(!error.context.contains_key("suggestion"));

    // A malformed name is unknown too (sysdig-1.1 retires `sysdig_source`),
    // with the source it spells.
    let shape = merged(&r, &json!({"source": "K8s-Audit"}));
    let issue = sysdig::source_issue(json_node(&shape).node()).unwrap();
    assert_eq!(issue.code, "sysdig_source_unknown");
    assert_eq!(issue.suggestion, Some("k8s_audit"));
    assert!(sysdig::block_codes(json_node(&shape).node()).is_empty());
    // A block without `status` is left to the missing field.
    assert!(sysdig::source_issue(json_node(&json!({"source": "x"})).node()).is_none());

    for source in opentide_core::sysdig::SOURCES
        .iter()
        .filter(|s| s.custom_rules)
    {
        let block = merged(&r, &json!({"source": source.name}));
        let PlatformConfig::Sysdig(config) = valid("sysdig", &block) else {
            unreachable!()
        };
        assert!(config.validate_with(&Pins::default()).is_ok(), "{block}");
    }
}

/// A tuning must not set `source` at all: it is `sysdig_tuning_keys`, and no
/// source is suggested for a key the block must drop (#3446 review).
#[test]
fn sysdig_a_tuning_source_is_only_a_tuning_key() {
    let block = merged(
        &tuning(),
        &json!({"condition": "and x", "source": "aws_cloudtrail"}),
    );
    assert!(sysdig::source_issue(json_node(&block).node()).is_none());
    let found = errors("sysdig", &block);
    assert!(found.contains("sysdig_tuning_keys"), "{found}");
    assert!(!found.contains("sysdig_source_unknown"), "{found}");
}

/// A block built in memory (the SDK's) is judged the same way.
#[test]
fn sysdig_source_in_memory_is_judged_too() {
    let PlatformConfig::Sysdig(mut config) = valid("sysdig", &rule()) else {
        unreachable!()
    };
    config.source = Some("aws_cloudtrail".to_owned());
    let error = config
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(error.contains("sysdig_source_unknown"), "{error}");
    config.source = Some("observation".to_owned());
    let error = config
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(error.contains("sysdig_source_managed_only"), "{error}");
    config.source = Some("awscloudtrail".to_owned());
    assert!(config.validate_with(&Pins::default()).is_ok());
    // A tuning's source is `sysdig_tuning_keys`' alone, not a source finding.
    let PlatformConfig::Sysdig(mut tuned) =
        valid("sysdig", &merged(&tuning(), &json!({"condition": "and x"})))
    else {
        unreachable!()
    };
    tuned.source = Some(String::new());
    assert!(tuned.validate_with(&Pins::default()).is_ok());
    tuned.source = Some("aws_cloudtrail".to_owned());
    let error = tuned
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(!error.contains("sysdig_source_unknown"), "{error}");
}

#[test]
fn sysdig_valid_blocks_pass() {
    let (r, t) = (rule(), tuning());
    for block in [
        merged(&r, &json!({"priority": "info"})),
        merged(&r, &json!({"priority": "Informational"})),
        merged(&r, &json!({"source": "k8s_audit"})),
        merged(
            &t,
            &json!({"exceptions": [{"name": "e", "fields": "proc.name", "values": ["a", "b"]}]}),
        ),
        merged(&t, &json!({"condition": "and not proc.pname = x"})),
        merged(
            &r,
            &json!({"exceptions": [{"name": "e", "fields": ["proc.name", "fd.name"],
            "comps": ["=", "pmatch"], "values": [["bash", ["/etc", "/tmp"]]]}]}),
        ),
        merged(
            &r,
            &json!({"exceptions": [{"name": "values_later", "fields": ["proc.name"]}]}),
        ),
    ] {
        let PlatformConfig::Sysdig(config) = valid("sysdig", &block) else {
            unreachable!()
        };
        assert!(config.validate_with(&Pins::default()).is_ok(), "{block}");
    }
    let PlatformConfig::Sysdig(tuned) =
        valid("sysdig", &merged(&t, &json!({"condition": "and x"})))
    else {
        unreachable!()
    };
    assert!(tuned.is_tuning());
}

#[test]
fn sysdig_unknown_and_external_id_keys_are_rejected() {
    let found = errors(
        "sysdig",
        &merged(&rule(), &json!({"override": {"condition": "append"}})),
    );
    assert_eq!(found, "override: Extra inputs are not permitted");
    let found = errors(
        "sysdig",
        &merged(&rule(), &json!({"rule_id_bundle": {"tenant": 1}})),
    );
    assert_eq!(found, "rule_id_bundle: Extra inputs are not permitted");
    for key in ["required_engine_version", "required_plugin_versions"] {
        assert!(errors("sysdig", &merged(&rule(), &json!({key: "0.39.0"}))).contains(key));
    }
}

#[test]
fn sysdig_exception_forms_falco_accepts_validate() {
    for exceptions in [
        json!([{"name": "e", "fields": "a"}, {"name": "e", "fields": "b"}]),
        json!([{"name": "e", "fields": ["a", "a"], "values": [["x", "y"]]}]),
        json!([{"name": "e", "fields": ["a", "b"], "comps": ["=", "in"], "values": [["x", "y"]]}]),
        json!([{"name": "e", "fields": ["a", "b", "c"], "comps": ["exists", " startswith oneof ", "== allof"],
                "values": [["x", ["p", "q"], "z"]]}]),
        json!([{"name": "e", "fields": "a", "comps": "contains anyof", "values": ["x", "y"]}]),
        json!([{"name": "e", "fields": "a", "comps": " pmatch ", "values": ["/tmp"]}]),
        json!([{"name": "e", "fields": ["a"], "comps": ["<"], "values": [[1]]}]),
    ] {
        valid(
            "sysdig",
            &merged(&rule(), &json!({"exceptions": exceptions})),
        );
    }
}

#[test]
fn sysdig_list_order_is_never_a_model_error() {
    for lists in [
        json!([{"name": "l1", "items": ["l2", "bash"]}, {"name": "l2", "items": ["zsh"]}]),
        json!([{"name": "l1", "items": ["bash", "l1"]}]),
    ] {
        valid(
            "sysdig",
            &merged(
                &rule(),
                &json!({"condition": "proc.name in (l1)", "lists": lists}),
            ),
        );
    }
}

#[test]
fn sysdig_a_block_list_in_an_exception_value_validates_where_falco_expands_it() {
    valid(
        "sysdig",
        &merged(
            &rule(),
            &json!({"lists": [{"name": "shells", "items": ["bash", "sh"]}],
            "exceptions": [
                {"name": "single", "fields": "proc.name", "values": ["shells", "zsh"]},
                {"name": "listop", "fields": ["proc.name"], "comps": ["in"], "values": [["shells"]]},
                {"name": "member", "fields": ["proc.name"], "comps": ["in"], "values": [[["shells"]]]},
            ]}),
        ),
    );
}

#[test]
fn sysdig_minimum_engine_version() {
    for version in [0, 17, 35] {
        let PlatformConfig::Sysdig(config) = valid(
            "sysdig",
            &merged(&rule(), &json!({"minimum_engine_version": version})),
        ) else {
            unreachable!()
        };
        assert_eq!(config.minimum_engine_version, Some(version));
    }
    for version in [
        json!("17"),
        json!("0.39.0"),
        json!(0.37),
        json!(-1),
        json!(true),
    ] {
        let found = errors(
            "sysdig",
            &merged(&rule(), &json!({"minimum_engine_version": version})),
        );
        assert!(
            found.starts_with("minimum_engine_version: "),
            "{version}: {found}"
        );
    }
    assert_eq!(
        errors(
            "sysdig",
            &merged(&rule(), &json!({"minimum_engine_version": -1}))
        ),
        "minimum_engine_version: Input should be greater than or equal to 0"
    );
}

// ---------------------------------------------------------------------------
// garde: the same checks on a block built in memory.
// ---------------------------------------------------------------------------

#[test]
fn garde_runs_the_named_checks_and_the_field_checks() {
    let PlatformConfig::Sysdig(mut sysdig) = valid("sysdig", &rule()) else {
        unreachable!()
    };
    assert!(sysdig.validate_with(&Pins::default()).is_ok());
    sysdig.priority = Some("LOUD".to_owned());
    sysdig.minimum_engine_version = Some(-1);
    let report = sysdig
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(
        report.contains("SysdigConfig validation failed with code(s): sysdig_priority"),
        "{report}"
    );
    assert!(report.contains("must be 0 or more"), "{report}");

    let PlatformConfig::Elastic(mut elastic) = valid("elastic", &elastic_base()) else {
        unreachable!()
    };
    elastic.risk = Some(elastic::RiskChoice::Score(101));
    elastic.query = Some(" ".to_owned());
    elastic.platform_schema = Some("platform::splunk::1.0".to_owned());
    let report = elastic
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(report.contains("risk_score"), "{report}");
    assert!(report.contains("query must not be empty"), "{report}");
    assert!(report.contains("unknown platform schema"), "{report}");

    let PlatformConfig::Sentinel(mut sentinel) = valid(
        "sentinel",
        &json!({"status": "S", "query": "q", "scheduling": {}, "alert": {}}),
    ) else {
        unreachable!()
    };
    sentinel.alert.techniques = Some(vec![sentinel::SentinelTechnique("T9999".to_owned())]);
    sentinel.scheduling.frequency = Some("hourly".to_owned());
    let report = sentinel
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(
        report.contains("is not an ATT&CK v18 technique"),
        "{report}"
    );
    assert!(report.contains("Duration \"hourly\""), "{report}");
}

// ---------------------------------------------------------------------------
// Sentinel: techniques, and the durations deploy converts.
// ---------------------------------------------------------------------------

fn sentinel_with(alert: &Json, scheduling: &Json) -> Json {
    json!({"status": "S", "query": "q", "scheduling": scheduling, "alert": alert})
}

#[test]
fn sentinel_techniques_are_attack_v18_ids() {
    valid(
        "sentinel",
        &sentinel_with(
            &json!({"techniques": ["T1059", "T1059.001", "T0800"]}),
            &json!({}),
        ),
    );
    let found = errors(
        "sentinel",
        &sentinel_with(&json!({"techniques": ["T9999"]}), &json!({})),
    );
    assert_eq!(
        found,
        "alert.techniques.0: \"T9999\" is not an ATT&CK v18 technique or sub-technique id, which \
         is what Sentinel is aligned to"
    );
    let found = errors(
        "sentinel",
        &sentinel_with(&json!({"techniques": ["t1086"]}), &json!({})),
    );
    assert!(found.contains("ATT&CK retired T1086"), "{found}");
}

#[test]
fn sentinel_frequency_must_be_a_duration_deploy_converts() {
    for frequency in ["PT1H", "1h", "1h10m", "P1D", ""] {
        valid(
            "sentinel",
            &sentinel_with(
                &json!({}),
                // At least every frequency: a shorter lookback is
                // `sentinel_lookback` (#1916).
                &json!({"frequency": frequency, "lookback": "P2D"}),
            ),
        );
    }
    let found = errors(
        "sentinel",
        &sentinel_with(&json!({}), &json!({"frequency": "hourly"})),
    );
    assert_eq!(
        found,
        "scheduling.frequency: Duration \"hourly\" is not an ISO 8601 duration \
         (PT1H, PT30M, P1D) or a shorthand duration (30m, 1h, 1d, 1h10m)"
    );
    assert!(
        errors(
            "sentinel",
            &sentinel_with(&json!({"suppression": "soon"}), &json!({}))
        )
        .starts_with("alert.suppression: Duration \"soon\"")
    );
    valid(
        "sentinel",
        &sentinel_with(&json!({"suppression": false}), &json!({})),
    );
    valid(
        "sentinel",
        &sentinel_with(&json!({"suppression": "PT5H"}), &json!({})),
    );
}

// ---------------------------------------------------------------------------
// Bounds: a crafted block cannot make a named check run away.
// ---------------------------------------------------------------------------

#[test]
fn lists_that_double_at_each_step_stay_bounded() {
    // l0 = [a, a], l1 = [l0, l0], ... l59 = [l58, l58]: 2^60 items unbounded.
    let mut lists = vec![json!({"name": "l0", "items": ["a", "a"]})];
    for index in 1..60 {
        let earlier = format!("l{}", index - 1);
        lists.push(json!({"name": format!("l{index}"), "items": [earlier, earlier]}));
    }
    let block = merged(
        &rule(),
        &json!({"lists": lists, "macros": [{"name": "m", "condition": "proc.name in (l59)"}],
                "exceptions": [{"name": "e", "fields": ["proc.name"], "comps": ["in"], "values": [["l59"]]}]}),
    );
    let started = std::time::Instant::now();
    assert!(sysdig::block_codes(json_node(&block).node()).is_empty());
    assert!(started.elapsed() < std::time::Duration::from_secs(20));
}

#[test]
fn a_block_larger_than_the_budget_is_left_to_the_conversion() {
    // Past the conversion's budget, yet within the loader's alias budget
    // (#1927): 21,000 written items, then five aliases of them (about
    // 126,000 nodes expanded, under ten times what is written).
    let items = vec!["x"; 21_000].join(", ");
    let text = format!(
        "a: &a [{items}]\n\
         block:\n  status: S\n  priority: LOUD\n  tags: [*a, *a, *a, *a, *a]\n"
    );
    let document = crate::node::load(&text).unwrap();
    let block = document.root_node().unwrap().get("block").unwrap();
    assert!(!within_budget(block));
    assert!(sysdig::block_codes(block).is_empty());
    // The conversion reports the block's own errors, within its budget.
    let Err(ParseError::Invalid(errors)) = parse_platform_config("sysdig", block) else {
        panic!("the block converted");
    };
    assert!(!errors.is_empty());
}

/// An optional `Literal` is `anyOf [literal, null]`: its `enum`
/// holds the literal's values only, never a `null`.
#[test]
fn an_optional_literal_keeps_null_out_of_its_enum() {
    let schema = serde_json::to_value(schemars::schema_for!(ElasticConfig)).unwrap();
    let language = &schema["properties"]["language"];
    assert_eq!(
        language["anyOf"],
        json!([{"type": "string", "enum": ["kuery", "lucene"]}, {"type": "null"}]),
        "{language}"
    );
    let threat = &schema["$defs"]["ElasticThreatMatch"]["properties"]["language"];
    assert_eq!(threat["anyOf"], language["anyOf"], "{threat}");
}

#[test]
fn sysdig_items_are_the_text_the_file_writes() {
    for (written, text) in sysdig::ITEM_TEXT_CASES {
        let document = crate::node::load(&format!("[{written}]")).unwrap();
        let root = document.root_node().unwrap();
        let Value::Seq(items) = root.value() else {
            panic!("{written}")
        };
        assert_eq!(sysdig::item_text(items.get(0).unwrap()), *text, "{written}");
    }
}

#[test]
fn sysdig_a_null_exception_value_is_refused() {
    for values in [
        json!(["sh", null]),
        json!([["sh", null]]),
        json!([["sh", ["a", null]]]),
    ] {
        let fields = if values[0].is_array() {
            json!(["proc.name", "proc.pname"])
        } else {
            json!("proc.name")
        };
        let found = errors(
            "sysdig",
            &merged(
                &rule(),
                &json!({"exceptions": [{"name": "e", "fields": fields, "values": values}]}),
            ),
        );
        assert!(
            found.contains(&format!(": {}", sysdig::NULL_VALUE)),
            "{values}: {found}"
        );
    }
    assert_eq!(
        errors(
            "sysdig",
            &merged(
                &rule(),
                &json!({"exceptions": [{"name": "e", "fields": "proc.name", "values": ["sh", null]}]})
            )
        ),
        format!("exceptions.0.values.1: {}", sysdig::NULL_VALUE)
    );
}

// ---------------------------------------------------------------------------
// Splunk's `advanced` table.
// ---------------------------------------------------------------------------

fn splunk_block() -> Json {
    json!({"status": "STAGING", "query": "index=main | head 1"})
}

/// A custom alert action's parameters: what `advanced` exists for.
fn advanced() -> Json {
    json!({
        "action.misp_alert_create_event.param.title": "Canary token triggered",
        "action.misp_alert_create_event.param.distribution": 0,
        "action.misp_alert_create_event.param.ratio": 0.5,
        "action.misp_alert_create_event.param.publish_on_creation": true,
        "action.misp_alert_create_event.param.tags": null,
    })
}

/// 0.21.0 refused `advanced` as a splunk::2.x key; it is a key of the
/// current layout, and the only place a rule can set keys no other field
/// sets.
#[test]
fn splunk_advanced_is_part_of_the_layout() {
    use splunk::SavedSearchValue as V;
    // From YAML, which keeps the document's order (`json!` sorts its keys).
    let document = crate::node::load(
        "status: STAGING\nquery: index=main | head 1\nadvanced:\n  \
         action.misp_alert_create_event.param.title: Canary token triggered\n  \
         action.misp_alert_create_event.param.distribution: 0\n  \
         action.misp_alert_create_event.param.ratio: 0.5\n  \
         action.misp_alert_create_event.param.publish_on_creation: true\n  \
         action.misp_alert_create_event.param.tags:\n",
    )
    .unwrap();
    let Ok(PlatformConfig::Splunk(config)) =
        parse_platform_config("splunk", document.root_node().unwrap())
    else {
        panic!("the block does not read")
    };
    let table = config.advanced.clone().unwrap();
    let values: Vec<(&str, Option<V>)> = table
        .iter()
        .map(|(key, value)| (key.as_str(), value.clone()))
        .collect();
    assert_eq!(
        values,
        [
            (
                "action.misp_alert_create_event.param.title",
                Some(V::Text("Canary token triggered".to_owned()))
            ),
            (
                "action.misp_alert_create_event.param.distribution",
                Some(V::Int(0))
            ),
            (
                "action.misp_alert_create_event.param.ratio",
                Some(V::Float(0.5))
            ),
            (
                "action.misp_alert_create_event.param.publish_on_creation",
                Some(V::Bool(true))
            ),
            ("action.misp_alert_create_event.param.tags", None),
        ]
    );
    assert!(config.validate_with(&Pins::default()).is_ok());
    // Written back as it was read.
    assert_eq!(
        serde_json::to_value(&config).unwrap()["advanced"],
        advanced()
    );
    let block = merged(&splunk_block(), &json!({"advanced": advanced()}));
    assert!(matches!(valid("splunk", &block), PlatformConfig::Splunk(_)));
    let PlatformConfig::Splunk(none) = valid(
        "splunk",
        &merged(&splunk_block(), &json!({"advanced": null})),
    ) else {
        unreachable!()
    };
    assert_eq!(none.advanced, None);
}

/// `savedsearches.conf` holds text: a list or a table is refused, and so is
/// a blank key.
#[test]
fn splunk_advanced_refuses_what_savedsearches_conf_cannot_hold() {
    for (advanced, expected) in [
        (
            json!({"action.x.param.y": ["a", "b"]}),
            "advanced.action.x.param.y",
        ),
        (
            json!({"action.x.param.y": {"a": 1}}),
            "advanced.action.x.param.y",
        ),
        (
            json!("text"),
            "advanced: Input should be a valid dictionary",
        ),
        (
            json!({" ": "value"}),
            "advanced. .[key]: a savedsearches.conf key must not be empty",
        ),
    ] {
        let block = merged(&splunk_block(), &json!({"advanced": advanced}));
        let report = errors("splunk", &block);
        assert!(report.contains(expected), "{advanced}: {report}");
    }
    // The same check on a block built in memory.
    let PlatformConfig::Splunk(mut config) = valid("splunk", &splunk_block()) else {
        unreachable!()
    };
    config.advanced = Some([("\t".to_owned(), None)].into_iter().collect());
    let report = config
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(
        report.contains("a savedsearches.conf key must not be empty"),
        "{report}"
    );
}

/// The editor schema offers `advanced`, not deprecated; the template leaves
/// it out.
#[test]
fn splunk_advanced_is_in_the_schema_and_hidden_from_the_template() {
    let schema = schemars::schema_for!(splunk::SplunkConfig).to_value();
    let property = &schema["properties"]["advanced"];
    assert_eq!(property["tide.template.hide"], true);
    assert!(property.get("deprecated").is_none());
    assert!(property.get(crate::keys::META_DEPRECATION).is_none());
    let template = crate::generate::workspace::platform_template("splunk")
        .unwrap()
        .unwrap();
    assert!(template.contains("query:"), "{template}");
    assert!(!template.contains("advanced"), "{template}");
}

/// The node readers the platform checks share: a null is the key not written,
/// a text is a string and nothing else, and a list's items are a sequence's.
#[test]
fn the_shared_node_readers_read_what_the_checks_expect() {
    let node = json_node(&json!({
        "name": "n",
        "empty": "",
        "none": null,
        "count": 3,
        "list": ["a", 1, "é"],
    }));
    assert_eq!(text(field(node.node(), "name")), Some("n"));
    assert_eq!(text(field(node.node(), "empty")), Some(""));
    assert_eq!(text(field(node.node(), "count")), None);
    assert_eq!(text(None), None);
    assert!(field(node.node(), "none").is_none());
    assert!(field(node.node(), "missing").is_none());
    assert!(get(Some(node.node()), "none").is_some());
    assert_eq!(keys(node.node()), ["count", "empty", "list", "name"]);
    assert_eq!(items(field(node.node(), "list")).len(), 3);
    assert!(items(field(node.node(), "name")).is_empty());
    assert!(items(None).is_empty());
    assert!(keys(field(node.node(), "name").unwrap()).is_empty());
}

/// #1614: a key is filled when it holds a value: not null, not an empty
/// string, list or mapping; `false` and `0` are values.
#[test]
fn filled_tells_a_value_from_an_empty_one() {
    let read = |value: Json| filled(Some(json_node(&value).node()));
    assert!(!filled(None));
    assert!(!read(Json::Null));
    assert!(!read(json!("")));
    assert!(!read(json!([])));
    assert!(!read(json!({})));
    assert!(read(json!("a")));
    assert!(read(json!([1])));
    assert!(read(json!({"a": 1})));
    assert!(read(json!(false)));
    assert!(read(json!(0)));
}

/// #1614: a float's schema is a plain number, the same wherever a model
/// takes one (Splunk's `advanced` values, Sysdig's exception values).
#[test]
fn a_float_is_a_number_in_the_schema() {
    let schema = schemars::schema_for!(splunk::SplunkConfig).to_value();
    let value = &schema["$defs"]["SavedSearchValue"]["anyOf"];
    assert_eq!(value[2], json!({"type": "number"}), "{value}");
}

/// #1614: `minimum_engine_version` is null or at least 0, read and built in
/// memory; a block without `append_to_rule` tunes nothing.
#[test]
fn sysdig_engine_version_and_tuning() {
    let PlatformConfig::Sysdig(read) = valid(
        "sysdig",
        &merged(&rule(), &json!({"minimum_engine_version": null})),
    ) else {
        unreachable!()
    };
    assert_eq!(read.minimum_engine_version, None);
    assert!(!read.is_tuning());
    let mut built = read;
    for (version, ok) in [(Some(0), true), (Some(-1), false), (None, true)] {
        built.minimum_engine_version = version;
        assert_eq!(
            built.validate_with(&Pins::default()).is_ok(),
            ok,
            "{version:?}"
        );
    }
}

/// #1614: a macro that uses a later macro through a block list is out of
/// order; the lists are resolved up to the expansion cap (16 times the
/// engine's limit), the cap's length itself included.
#[test]
fn sysdig_definition_order_resolves_lists_up_to_the_cap() {
    let order = |condition: &str| {
        let block = merged(
            &rule(),
            &json!({
                "lists": [{"name": "later", "items": ["m2"]}],
                "macros": [{"name": "m1", "condition": condition},
                           {"name": "m2", "condition": "x.y = 1"}],
            }),
        );
        sysdig::block_codes(json_node(&block).node()).contains("sysdig_definition_order")
    };
    assert!(order("later"));
    let cap = opentide_core::falco::EXPANSION_LIMIT * 16;
    let head = "later and ";
    let tail = "x.y = 1";
    let long = format!("{head}{}{tail}", " ".repeat(cap - head.len() - tail.len()));
    assert_eq!(long.len(), cap);
    assert!(order(&long));
}

/// #1614: garde checks a suppression duration built in memory; `false` and
/// a duration pass.
#[test]
fn sentinel_garde_checks_an_in_memory_suppression() {
    let PlatformConfig::Sentinel(mut sentinel) =
        valid("sentinel", &sentinel_with(&json!({}), &json!({})))
    else {
        unreachable!()
    };
    for (suppression, ok) in [
        (sentinel::Suppression::Flag(false), true),
        (sentinel::Suppression::Duration("5h".to_owned()), true),
        (sentinel::Suppression::Duration("soon".to_owned()), false),
    ] {
        sentinel.alert.suppression = suppression.clone();
        assert_eq!(
            sentinel.validate_with(&Pins::default()).is_ok(),
            ok,
            "{suppression:?}"
        );
    }
}

/// #1614: `treat_as_threat` read back from JSON (a dump, the SDK) takes the
/// same three values as from YAML.
#[test]
fn sentinel_one_treat_as_threat_deserializes_its_three_values() {
    use sentinel_one::TreatAsThreat;
    let read = |value: Json| serde_json::from_value::<TreatAsThreat>(value);
    assert_eq!(read(json!(false)).unwrap(), TreatAsThreat::No);
    assert_eq!(read(json!("Malicious")).unwrap(), TreatAsThreat::Malicious);
    assert_eq!(
        read(json!("Suspicious")).unwrap(),
        TreatAsThreat::Suspicious
    );
    for refused in [json!(true), json!("malicious"), json!("Benign"), json!(1)] {
        assert!(read(refused.clone()).is_err(), "{refused}");
    }
    // #1614: the tree reader (YAML) takes the same three values.
    let tree = |yaml: &str| {
        let document = crate::node::load(yaml).unwrap_or_else(|error| panic!("{error:?}"));
        crate::from_node::from_document::<TreatAsThreat>(&document)
    };
    assert_eq!(tree("false").unwrap(), TreatAsThreat::No);
    assert_eq!(tree("Malicious").unwrap(), TreatAsThreat::Malicious);
    assert_eq!(tree("Suspicious").unwrap(), TreatAsThreat::Suspicious);
    for refused in ["true", "malicious", "Benign", "1"] {
        assert!(tree(refused).is_err(), "{refused}");
    }
}

/// #1614: `elastic_rule_shape` runs on a mapping with a `status` only.
#[test]
fn elastic_block_codes_wait_for_a_status() {
    let codes = |block: &Json| elastic::block_codes(json_node(block).node());
    assert!(!codes(&json!({"status": "STAGING", "type": "nonsense"})).is_empty());
    assert!(codes(&json!({"type": "nonsense"})).is_empty());
    assert!(codes(&json!({"status": null, "type": "nonsense"})).is_empty());
    assert!(codes(&json!(["status"])).is_empty());
}

/// #1614: a `new_terms` or `machine_learning` block needs each of its two
/// keys; either one alone is a `type_block`.
#[test]
fn elastic_typed_blocks_need_both_of_their_keys() {
    let type_block = |rule_type: &str, body: Json| {
        let mut block = json!({"status": "STAGING", "type": rule_type, "query": "x"});
        block[rule_type] = body;
        elastic::block_codes(json_node(&block).node()).contains("type_block")
    };
    assert!(!type_block(
        "new_terms",
        json!({"fields": ["user.name"], "history_window_start": "now-7d"})
    ));
    assert!(type_block(
        "new_terms",
        json!({"history_window_start": "now-7d"})
    ));
    assert!(type_block("new_terms", json!({"fields": ["user.name"]})));
    assert!(!type_block(
        "machine_learning",
        json!({"job_id": ["auth_rare_user"], "anomaly_threshold": 75})
    ));
    assert!(type_block(
        "machine_learning",
        json!({"anomaly_threshold": 75})
    ));
    assert!(type_block(
        "machine_learning",
        json!({"job_id": ["auth_rare_user"]})
    ));
}

/// #1614: an exception's `fields` list is not empty, and none of its names
/// is blank.
#[test]
fn sysdig_exception_fields_are_non_empty_and_non_blank() {
    for fields in [json!([]), json!(["proc.name", " "])] {
        let block = merged(
            &rule(),
            &json!({"exceptions": [{"name": "e", "fields": fields}]}),
        );
        let codes = sysdig::block_codes(json_node(&block).node());
        assert!(
            codes.contains("sysdig_exception_shape"),
            "{block}: {codes:?}"
        );
    }
}

/// A SentinelOne correlation block with `time_window` and `cool_off`.
fn sentinel_one_correlation(time_window: &str, cool_off: &str) -> Json {
    json!({
        "status": "STAGING",
        "condition": {
            "type": "Correlation",
            "correlation": {
                "entity": "host",
                "match_in_order": true,
                "time_window": time_window,
                "sub_queries": [{"query": "a", "matches_required": 1}],
            },
            "cool_off": cool_off,
        },
    })
}

/// #2594: `validate` refuses a SentinelOne window or renotify count that is
/// not positive, as deploy does; any other shape stays deploy's to judge.
#[test]
fn sentinel_one_refuses_a_window_that_is_not_positive() {
    for refused in [
        "0m",
        "-5m",
        "0h",
        "-0m",
        "+0h",
        " -5 m",
        "-99999999999999999999m",
    ] {
        let found = errors("sentinel_one", &sentinel_one_correlation(refused, "30m"));
        assert_eq!(
            found,
            format!(
                "condition.correlation.time_window: time_window {} must be a \
                 positive number of minutes (30m) or hours (2h)",
                repr::quote(refused)
            ),
        );
        let found = errors("sentinel_one", &sentinel_one_correlation("1h", refused));
        assert_eq!(
            found,
            format!(
                "condition.cool_off: cool_off {} must be a positive number of \
                 minutes (30m) or hours (2h)",
                repr::quote(refused)
            ),
        );
    }
    // A positive count, and every shape deploy judges itself, still pass.
    for passed in [
        "1m",
        "30m",
        "2h",
        "+5m",
        "007h",
        "30s",
        "xm",
        "m",
        "99999999999999999999m",
    ] {
        let block = sentinel_one_correlation(passed, passed);
        assert_eq!(errors("sentinel_one", &block), "", "{passed:?}");
    }
    let mut block = sentinel_one_correlation("1h", "30m");
    block["condition"]["cool_off"] = Json::Null;
    assert_eq!(errors("sentinel_one", &block), "");

    // garde, on a model built without the conversion (the SDK, a dump).
    let PlatformConfig::SentinelOne(mut config) =
        valid("sentinel_one", &sentinel_one_correlation("1h", "30m"))
    else {
        unreachable!()
    };
    assert!(config.validate_with(&Pins::default()).is_ok());
    config.condition.cool_off = Some("0m".to_owned());
    if let Some(correlation) = config.condition.correlation.as_mut() {
        correlation.time_window = "-5m".to_owned();
    }
    let report = config
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(
        report.contains("time_window \"-5m\" must be a positive number"),
        "{report}"
    );
    assert!(
        report.contains("cool_off \"0m\" must be a positive number"),
        "{report}"
    );
}

// ---------------------------------------------------------------------------
// Sysdig's revisions and policy ids (sysdig-1.1, #3447).
// ---------------------------------------------------------------------------

/// Each error of a Sysdig block: its path, its code and its message.
fn sysdig_findings(block: &Json) -> Vec<(String, String, String)> {
    match parse_platform_config("sysdig", json_node(block).node()) {
        Ok(_) => Vec::new(),
        Err(ParseError::Invalid(errors)) => errors
            .iter()
            .map(|error| {
                (
                    error.field_path().join("."),
                    error.code(crate::error::Surface::Object).to_owned(),
                    crate::support::sdk_message(error),
                )
            })
            .collect(),
        Err(ParseError::UnknownPlatform(message)) => panic!("{message}"),
    }
}

fn sysdig_block(policies: &Json) -> Json {
    json!({"status": "STAGING", "condition": "proc.name = sh", "policies": policies})
}

/// A Sysdig block declares 1.1, or 1.0, which is read under 1.1's rules;
/// any other identifier is refused, naming both.
#[test]
fn a_sysdig_block_declares_1_1_or_1_0_read_as_1_1() {
    for schema in ["platform::sysdig::1.1", "platform::sysdig::1.0"] {
        let block = merged(&sysdig_block(&json!([101])), &json!({"schema": schema}));
        let PlatformConfig::Sysdig(sysdig) = valid("sysdig", &block) else {
            unreachable!()
        };
        assert_eq!(sysdig.platform_schema.as_deref(), Some(schema));
        assert_eq!(sysdig.policies, Some(vec![101]));
    }
    let wrong = merged(
        &sysdig_block(&json!([101])),
        &json!({"schema": "platform::sysdig::2.0"}),
    );
    assert_eq!(
        errors("sysdig", &wrong),
        "schema: unknown platform schema \"platform::sysdig::2.0\": this block's schema is \
         \"platform::sysdig::1.0\" or \"platform::sysdig::1.1\""
    );
    // A 1.0 block is held to 1.1's rules: a policy name is refused.
    let old = merged(
        &sysdig_block(&json!(["opentide managed detections"])),
        &json!({"schema": "platform::sysdig::1.0"}),
    );
    assert_eq!(sysdig_findings(&old)[0].1, "sysdig_policy_id");
    let entry = registered_model("sysdig").unwrap();
    assert_eq!(
        schema::schema_identifiers(entry),
        ["platform::sysdig::1.1", "platform::sysdig::1.0"]
    );
    assert_eq!(
        schema::schema_identifiers(registered_model("splunk").unwrap()),
        ["platform::splunk::1.0"]
    );
    assert_eq!(
        schema::root_extras(entry)["property_extras"]["schema"]["default"],
        "platform::sysdig::1.1"
    );
}

/// `policies` is a non-empty list of distinct positive ids: a name, a
/// numeric string, any other item or an id twice is `sysdig_policy_id`,
/// each where it is; an empty list is `sysdig_policy_required`, a scalar a
/// type error.
#[test]
fn sysdig_policies_are_distinct_positive_ids() {
    assert!(sysdig_findings(&sysdig_block(&json!([101, 102]))).is_empty());
    assert!(sysdig_findings(&sysdig_block(&Json::Null)).is_empty());
    assert_eq!(
        sysdig_findings(&sysdig_block(&json!([
            101,
            "opentide managed detections",
            "102"
        ]))),
        [
            (
                "policies.1".to_owned(),
                "sysdig_policy_id".to_owned(),
                "policy \"opentide managed detections\" is not a Sysdig policy id: an integer \
                 of at least 1"
                    .to_owned()
            ),
            (
                "policies.2".to_owned(),
                "sysdig_policy_id".to_owned(),
                "policy \"102\" is not a Sysdig policy id: an integer of at least 1".to_owned()
            ),
        ]
    );
    let refused = sysdig_findings(&sysdig_block(&json!([0, 101, 101, true, -3, 1.5])));
    let at: Vec<(&str, &str)> = refused
        .iter()
        .map(|(path, code, _)| (path.as_str(), code.as_str()))
        .collect();
    assert_eq!(
        at,
        [
            ("policies.0", "sysdig_policy_id"),
            ("policies.2", "sysdig_policy_id"),
            ("policies.3", "sysdig_policy_id"),
            ("policies.4", "sysdig_policy_id"),
            ("policies.5", "sysdig_policy_id"),
        ]
    );
    assert_eq!(refused[1].2, "policy 101 is named twice");
    assert_eq!(
        refused[0].2,
        "a Sysdig policy id is an integer of at least 1, not integer"
    );
    assert_eq!(
        refused[2].2,
        "a Sysdig policy id is an integer of at least 1, not boolean"
    );
    let empty = sysdig_findings(&sysdig_block(&json!([])));
    assert_eq!(
        (empty[0].0.as_str(), empty[0].1.as_str()),
        ("policies", "sysdig_policy_required")
    );
    let scalar = sysdig_findings(&sysdig_block(&json!(101)));
    assert_eq!(
        (scalar[0].0.as_str(), scalar[0].1.as_str()),
        ("policies", "schema_validation")
    );
}

/// garde holds a block built in memory to the same rules.
#[test]
fn sysdig_policies_garde_refuses_what_the_reader_refuses() {
    let pins = Pins::default();
    assert!(garde_policies_ok(None, &pins));
    assert!(garde_policies_ok(Some(vec![1, 2]), &pins));
    for refused in [vec![], vec![0], vec![-1], vec![5, 5]] {
        assert!(
            !garde_policies_ok(Some(refused.clone()), &pins),
            "{refused:?}"
        );
    }
}

fn garde_policies_ok(value: Option<Vec<i64>>, pins: &Pins) -> bool {
    super::sysdig::garde_policies(&value, pins).is_ok()
}

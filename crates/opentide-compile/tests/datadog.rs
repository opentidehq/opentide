//! The Datadog compiler (RFC `docs/internal/rfc-datadog-cloud-siem.md` §7):
//! the request body of `tests/fixtures/datadog/*.api.json`, as data and in
//! the RFC's key order, and each derivation: the methods' options, the
//! derived message and tags, the preview strategy and the aliases.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace here opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::datadog::{
    self, compile_rule, create_request, live_search_request, search_body, update_request,
    validation_request,
};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Json, Owned, Rule};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/datadog")
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(fixtures().join(name)).unwrap()
}

fn workspace(rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/r.yaml", rule.to_owned());
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

fn uuid_of(text: &str) -> String {
    text.lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap()
        .to_owned()
}

fn with_rule<T>(text: &str, f: impl FnOnce(&opentide_compile::Context<'_>, &Rule) -> T) -> T {
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", &uuid_of(text)).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    f(&cx, &rule)
}

fn tenant() -> opentide_compile::config::Tenant {
    let table: Json = {
        serde_json::from_value::<Json>(serde_json::json!({
            "name": "datadog-eu",
            "setup": {
                "site": "datadoghq.eu",
                "tags": ["managed-by:opentide"],
                "notifications": {"soc": "@slack-soc-alerts"},
            },
        }))
        .unwrap()
    };
    opentide_compile::config::Tenant::from_json(&table).unwrap()
}

fn json(value: &Json) -> serde_json::Value {
    serde_json::to_value(value).unwrap()
}

fn keys(value: &Json) -> Vec<String> {
    value.as_object().unwrap().keys().cloned().collect()
}

fn body(
    text: &str,
    strategy: StatusStrategy,
    tenant: Option<&opentide_compile::config::Tenant>,
) -> Json {
    with_rule(text, |cx, rule| {
        compile_rule(cx, rule, strategy, tenant).unwrap().body
    })
}

/// A rule whose `datadog` block is `block` (YAML, indented under the block).
fn block_rule(block: &str, top: &str) -> String {
    format!(
        "name: Failed logins\nmetadata:\n  uuid: 11111111-2222-4333-8444-555555555555\n  \
         schema: rule::1.0\n  version: 1\n  created: \"2026-01-01\"\n  modified: \
         \"2026-01-02\"\n  tlp: clear\n  author: Detection Engineering\ndescription: Failed \
         logins.\n{top}configurations:\n  datadog:\n    schema: platform::datadog::1.0\n    \
         status: PRODUCTION\n{block}"
    )
}

/// The RFC's §7.2: the complete block's first deploy, on a tenant whose `soc`
/// alias is `@slack-soc-alerts`, byte for byte in the RFC's key order (the
/// fixture's tenant has no tags).
#[test]
fn the_complete_block_compiles_to_the_rfc_s_request() {
    let text = fixture("rule-datadog-threshold-1.0.yaml");
    let golden: Json =
        serde_json::from_str(&fixture("rule-datadog-threshold-1.0.create.api.json")).unwrap();
    let tenant = opentide_compile::config::Tenant::from_json(
        &serde_json::from_value(serde_json::json!({
            "name": "datadog-eu",
            "setup": {"site": "datadoghq.eu", "notifications": {"soc": "@slack-soc-alerts"}},
        }))
        .unwrap(),
    )
    .unwrap();
    let request = with_rule(&text, |cx, rule| {
        let compiled = datadog::compile_deployment(cx, rule, Some(&tenant)).unwrap();
        create_request(&compiled)
    });
    assert_eq!(json(&request), json(&golden));
    // The key order is the RFC's, at every level.
    let body = request.get("body").unwrap();
    assert_eq!(keys(body), keys(golden.get("body").unwrap()));
    let golden_body = golden.get("body").unwrap();
    assert_eq!(
        keys(body.get("options").unwrap()),
        keys(golden_body.get("options").unwrap())
    );
    for list in ["queries", "cases"] {
        let ours = body.get(list).unwrap().as_array().unwrap();
        let theirs = golden_body.get(list).unwrap().as_array().unwrap();
        assert_eq!(ours.len(), theirs.len());
        for (ours, theirs) in ours.iter().zip(theirs) {
            assert_eq!(keys(ours), keys(theirs), "{list}");
        }
    }
}

/// Under `PREVIEW` the same body has no notifications and the preview tag
/// (RFC §7.2, §8.3); the tenant's tags follow the derived ones.
#[test]
fn a_preview_deploy_notifies_nobody_and_says_so_in_a_tag() {
    let text = fixture("rule-datadog-threshold-1.0.yaml");
    let preview = body(&text, StatusStrategy::Preview, Some(&tenant()));
    assert_eq!(
        json(preview.get("cases").unwrap())[0]["notifications"],
        serde_json::json!([])
    );
    let tags = json(preview.get("tags").unwrap());
    let tags: Vec<&str> = tags
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t.as_str().unwrap())
        .collect();
    assert_eq!(tags.last(), Some(&"opentide_strategy:preview"));
    assert!(tags.contains(&"managed-by:opentide"));
    let release = body(&text, StatusStrategy::Release, Some(&tenant()));
    assert!(
        !json(release.get("tags").unwrap())
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t == "opentide_strategy:preview")
    );
    let disabled = body(&text, StatusStrategy::Disablement, Some(&tenant()));
    assert_eq!(disabled.get("isEnabled"), Some(&Json::Bool(false)));
}

#[test]
fn an_alias_the_tenant_lacks_fails_and_a_dry_run_shows_a_placeholder() {
    let text = fixture("rule-datadog-threshold-1.0.yaml");
    let other: Json = serde_json::from_value(serde_json::json!({
        "name": "datadog-us", "setup": {"site": "datadoghq.com"},
    }))
    .unwrap();
    let other = opentide_compile::config::Tenant::from_json(&other).unwrap();
    let error = with_rule(&text, |cx, rule| {
        compile_rule(cx, rule, StatusStrategy::Release, Some(&other)).unwrap_err()
    });
    assert_eq!(
        error.code,
        opentide_compile::CompileCode::DatadogNotificationAlias
    );
    assert!(error.reason.contains("\"soc\""), "{}", error.reason);
    let dry = body(&text, StatusStrategy::Release, None);
    assert_eq!(
        json(dry.get("cases").unwrap())[0]["notifications"],
        serde_json::json!(["<tenant:notifications.soc>"])
    );
    // A raw handle is sent as written.
    let raw = block_rule(
        "    queries:\n      - query: source:x\n    cases:\n      - condition: a > 1\n        \
         notify: ['@pagerduty-sec']\n",
        "",
    );
    let compiled = body(&raw, StatusStrategy::Release, Some(&other));
    assert_eq!(
        json(compiled.get("cases").unwrap())[0]["notifications"],
        serde_json::json!(["@pagerduty-sec"])
    );
}

/// The one compile the dry run and the deploy share (#1952) compiles a rule
/// to disable without the tenant, as the deploy always has: an alias the
/// tenant lacks does not fail it, and the dry run shows the body the deploy
/// compiles, with the alias's placeholder and no tenant tag.
#[test]
fn the_shared_compile_leaves_the_tenant_out_of_a_rule_to_disable() {
    use opentide_compile::compiler::{Compiler, Datadog};
    let disabled = block_rule(
        "    queries:\n      - query: source:x @usr.name:\"é😀\"\n    cases:\n      - condition: \
         a > 1\n        notify: [pager]\n",
        "",
    )
    .replace("status: PRODUCTION", "status: DISABLED");
    let (shared, alone) = with_rule(&disabled, |cx, rule| {
        (
            Datadog::body(&Datadog::compile(cx, rule, Some(&tenant())).unwrap()),
            compile_rule(cx, rule, StatusStrategy::Disablement, None)
                .unwrap()
                .body,
        )
    });
    assert_eq!(shared.to_compact(), alone.to_compact());
    assert_eq!(
        json(shared.get("cases").unwrap())[0]["notifications"],
        serde_json::json!(["<tenant:notifications.pager>"])
    );
    assert!(!shared.to_compact().contains("managed-by:opentide"));
    // Any other status is compiled for the tenant, whose aliases resolve.
    let released = disabled.replace("status: DISABLED", "status: PRODUCTION");
    let error = with_rule(&released, |cx, rule| {
        Datadog::compile(cx, rule, Some(&tenant())).unwrap_err()
    });
    assert_eq!(
        error.code,
        opentide_compile::CompileCode::DatadogNotificationAlias
    );
}

#[test]
fn a_block_tag_a_modifier_could_have_written_is_checked_as_sent() {
    let text = block_rule(
        "    queries:\n      - query: source:x\n    cases:\n      - condition: a > 1\n    tags: \
         [\"upper case\"]\n",
        "",
    );
    let error = with_rule(&text, |cx, rule| {
        compile_rule(cx, rule, StatusStrategy::Release, None).unwrap_err()
    });
    assert_eq!(error.code, opentide_compile::CompileCode::DatadogTag);
}

#[test]
fn a_tenant_tag_datadog_would_refuse_fails() {
    let text = fixture("rule-datadog-minimal-1.0.yaml");
    for bad in ["managed by:opentide", "env:", "équipe:x"] {
        let tenant = opentide_compile::config::Tenant::from_json(
            &serde_json::from_value(serde_json::json!({
                "name": "t", "setup": {"tags": [bad]},
            }))
            .unwrap(),
        )
        .unwrap();
        let error = with_rule(&text, |cx, rule| {
            compile_rule(cx, rule, StatusStrategy::Release, Some(&tenant)).unwrap_err()
        });
        assert_eq!(
            error.code,
            opentide_compile::CompileCode::DatadogTag,
            "{bad}"
        );
    }
}

/// #3413: Datadog keeps a rule tag's case, so a block's or a tenant's tag in
/// upper case is sent as written.
#[test]
fn tags_keep_their_case() {
    let text = block_rule(
        "    queries:\n      - query: source:x\n    cases:\n      - condition: a > 1\n    tags: \
         [\"Team:SecOps\", \"technique:T1098-account-manipulation\", \"1abc\"]\n",
        "",
    );
    let tenant = opentide_compile::config::Tenant::from_json(
        &serde_json::from_value(serde_json::json!({
            "name": "t", "setup": {"tags": ["Managed-By:opentide"]},
        }))
        .unwrap(),
    )
    .unwrap();
    let value = json(&body(&text, StatusStrategy::Release, Some(&tenant)));
    let tags: Vec<&str> = value["tags"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(serde_json::Value::as_str)
        .collect();
    assert_eq!(
        tags[..3],
        [
            "Team:SecOps",
            "technique:T1098-account-manipulation",
            "1abc"
        ]
    );
    assert_eq!(tags.last(), Some(&"Managed-By:opentide"));
}

/// `security:` is Datadog's rule category: a block that names one keeps it
/// alone, and `security:attack` is derived only when it names none.
#[test]
fn a_block_s_security_category_replaces_the_derived_one() {
    let tags = |block_tags: &str| -> Vec<String> {
        let text = block_rule(
            &format!(
                "    queries:\n      - query: source:x\n    cases:\n      - condition: a > 1\n{block_tags}"
            ),
            "",
        );
        let value = json(&body(&text, StatusStrategy::Release, None));
        value["tags"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|tag| tag.as_str().map(str::to_owned))
            .collect()
    };
    let compliance = tags("    tags: [\"security:compliance\"]\n");
    assert!(
        compliance.contains(&"security:compliance".to_owned()),
        "{compliance:?}"
    );
    assert!(
        !compliance.contains(&"security:attack".to_owned()),
        "{compliance:?}"
    );
    let upper = tags("    tags: [\"Security:Compliance\"]\n");
    assert!(!upper.contains(&"security:attack".to_owned()), "{upper:?}");
    // `securityteam:x` is no category.
    let other = tags("    tags: [\"securityteam:x\"]\n");
    assert!(other.contains(&"security:attack".to_owned()), "{other:?}");
    let none = tags("");
    assert_eq!(
        none.iter()
            .filter(|tag| tag.as_str() == "security:attack")
            .count(),
        1,
        "{none:?}"
    );
}

/// The minimal block (RFC §5.1): the defaults fill the rest.
#[test]
fn the_minimal_block_takes_the_defaults() {
    let compiled = body(
        &fixture("rule-datadog-minimal-1.0.yaml"),
        StatusStrategy::Release,
        None,
    );
    let value = json(&compiled);
    assert_eq!(value["name"], "Console login failures");
    assert_eq!(
        value["queries"],
        serde_json::json!([{
            "name": "a",
            "query": "source:cloudtrail @evt.name:ConsoleLogin @evt.outcome:Failure",
            "dataSource": "logs", "aggregation": "count", "groupByFields": [], "distinctFields": [],
        }])
    );
    assert_eq!(
        value["cases"],
        serde_json::json!([{"name": "", "status": "info", "condition": "a > 5", "notifications": []}])
    );
    assert_eq!(
        value["options"],
        serde_json::json!({
            "detectionMethod": "threshold", "evaluationWindow": 300, "keepAlive": 3600,
            "maxSignalDuration": 86400, "decreaseCriticalityBasedOnEnv": false,
        })
    );
    assert!(value.get("groupSignalsBy").is_none());
    assert_eq!(value["hasExtendedTitle"], false);
    // The derived message (RFC §7.3).
    let message = value["message"].as_str().unwrap();
    assert!(
        message.starts_with("## Goal\nMore than five failed AWS console logins"),
        "{message}"
    );
    assert!(
        message.contains("## Strategy\n- Query `a` searches logs"),
        "{message}"
    );
    assert!(!message.contains("## Triage and response"), "{message}");
    assert_eq!(
        value["tags"],
        serde_json::json!([
            "source:cloudtrail",
            "security:attack",
            "opentide_uuid:00000000-0000-4000-8004-000000000001"
        ])
    );
}

#[test]
fn each_method_s_options_are_in_the_unit_their_property_takes() {
    let new_value = json(&body(
        &fixture("rule-datadog-new-value-1.0.yaml"),
        StatusStrategy::Release,
        None,
    ));
    assert_eq!(
        new_value["queries"][0],
        serde_json::json!({
            "query": "source:okta @evt.name:user.session.start @evt.outcome:SUCCESS",
            "dataSource": "logs", "aggregation": "new_value", "groupByFields": ["@usr.email"],
            "distinctFields": [], "metrics": ["@network.client.geoip.country.name"],
        }),
        "a new_value query has no name"
    );
    assert_eq!(new_value["options"]["detectionMethod"], "new_value");
    assert_eq!(
        new_value["options"]["evaluationWindow"], 0,
        "#3408: Datadog refuses a new value rule's window, and its own store 0"
    );
    assert_eq!(
        new_value["options"]["newValueOptions"],
        serde_json::json!({"forgetAfter": 30, "learningMethod": "duration", "learningDuration": 7})
    );
    assert_eq!(new_value["cases"][0]["status"], "medium");
    assert!(new_value["cases"][0].get("condition").is_none());

    let travel = json(&body(
        &fixture("rule-datadog-impossible-travel-1.0.yaml"),
        StatusStrategy::Release,
        None,
    ));
    assert_eq!(travel["queries"][0]["aggregation"], "geo_data");
    assert_eq!(
        travel["queries"][0]["metrics"],
        serde_json::json!(["@network.client.geoip"])
    );
    assert_eq!(
        travel["options"]["impossibleTravelOptions"],
        serde_json::json!({"baselineUserLocations": true, "baselineUserLocationsDuration": 7}),
        "detectIpTransition is sent only when true"
    );

    let anomaly = json(&body(
        &fixture("rule-datadog-anomaly-1.0.yaml"),
        StatusStrategy::Release,
        None,
    ));
    assert_eq!(anomaly["options"]["detectionMethod"], "anomaly_detection");
    assert_eq!(
        anomaly["options"]["evaluationWindow"], 1800,
        "#3409: the window Datadog stores on every anomaly rule"
    );
    assert_eq!(
        anomaly["options"]["anomalyDetectionOptions"],
        serde_json::json!({"bucketDuration": 900, "learningDuration": 168}),
        "the unverified tolerance default is not sent"
    );

    let distinct = json(&body(
        &fixture("rule-datadog-distinct-1.0.yaml"),
        StatusStrategy::Release,
        None,
    ));
    assert_eq!(distinct["queries"][0]["aggregation"], "cardinality");
    assert_eq!(
        distinct["queries"][0]["distinctFields"],
        serde_json::json!(["@usr.email"])
    );
    assert!(distinct["queries"][0].get("metrics").is_none());
}

/// #3408, #3414: a new_value rule sends window 0 and no window in its message,
/// names a query when the block names it, and learns until a count with
/// `learning_threshold`.
#[test]
fn new_value_windows_names_and_threshold_learning() {
    let text = block_rule(
        "    queries:\n      - name: seen\n        query: source:x\n        new_value: \
         ['@usr.id']\n    detection:\n      method: new_value\n      learning_threshold: \
         1\n      forget_after: 7d\n    signal:\n      keep_alive: 0\n      max_duration: \
         0\n    cases:\n      - severity: low\n",
        "",
    );
    let value = json(&body(&text, StatusStrategy::Release, None));
    assert_eq!(value["queries"][0]["name"], "seen");
    assert_eq!(
        value["options"],
        serde_json::json!({
            "detectionMethod": "new_value", "evaluationWindow": 0, "keepAlive": 0,
            "maxSignalDuration": 0, "decreaseCriticalityBasedOnEnv": false,
            "newValueOptions": {"forgetAfter": 7, "learningMethod": "threshold", "learningThreshold": 1},
        })
    );
    let message = value["message"].as_str().unwrap();
    assert!(
        message.contains("- Detection method: new_value.\n"),
        "{message}"
    );
    // What validate refuses, the compile refuses rather than send.
    for (detection, says) in [
        (
            "      window: 5m\n      forget_after: 7d\n",
            "has no window",
        ),
        (
            "      learning: 1d\n      learning_threshold: 0\n      forget_after: 7d\n",
            "not both",
        ),
    ] {
        let text = block_rule(
            &format!(
                "    queries:\n      - query: source:x\n        new_value: ['@usr.id']\n    \
                 detection:\n      method: new_value\n{detection}    cases:\n      - \
                 severity: low\n"
            ),
            "",
        );
        let error = with_rule(&text, |cx, rule| {
            compile_rule(cx, rule, StatusStrategy::Release, None).unwrap_err()
        });
        assert!(error.reason.contains(says), "{}", error.reason);
    }
}

/// #3409: an anomaly window other than 30m is refused, and a case may have no
/// condition.
#[test]
fn anomaly_windows_and_cases() {
    let text = |window: &str| {
        block_rule(
            &format!(
                "    queries:\n      - query: source:x\n    detection:\n      method: \
                 anomaly\n{window}    cases:\n      - severity: high\n"
            ),
            "",
        )
    };
    let value = json(&body(
        &text("      window: 30m\n"),
        StatusStrategy::Release,
        None,
    ));
    assert_eq!(value["options"]["evaluationWindow"], 1800);
    assert!(value["cases"][0].get("condition").is_none());
    let message = value["message"].as_str().unwrap();
    assert!(message.contains("over a 30m window"), "{message}");
    let error = with_rule(&text("      window: 1h\n"), |cx, rule| {
        compile_rule(cx, rule, StatusStrategy::Release, None).unwrap_err()
    });
    assert!(error.reason.contains("30m"), "{}", error.reason);
}

/// #3414: impossible travel on another field, and a baseline with Datadog's
/// own duration.
#[test]
fn impossible_travel_location_and_baseline() {
    let text = block_rule(
        "    queries:\n      - query: source:x\n        location: '@network.client.ip'\n    \
         detection:\n      method: impossible_travel\n      window: 0\n      \
         baseline_user_locations: true\n    cases:\n      - severity: high\n",
        "",
    );
    let value = json(&body(&text, StatusStrategy::Release, None));
    assert_eq!(
        value["queries"][0]["metrics"],
        serde_json::json!(["@network.client.ip"])
    );
    assert_eq!(value["options"]["evaluationWindow"], 0);
    assert_eq!(
        value["options"]["impossibleTravelOptions"],
        serde_json::json!({"baselineUserLocations": true})
    );
    let off = block_rule(
        "    queries:\n      - query: source:x\n    detection:\n      method: \
         impossible_travel\n      baseline_user_locations: false\n      learning: 7d\n    \
         cases:\n      - severity: high\n",
        "",
    );
    let error = with_rule(&off, |cx, rule| {
        compile_rule(cx, rule, StatusStrategy::Release, None).unwrap_err()
    });
    assert!(error.reason.contains("baseline"), "{}", error.reason);
}

/// #3414: a THEN condition, parentheses and a query on the right are sent as
/// written.
#[test]
fn conditions_are_sent_as_written() {
    let text = block_rule(
        "    queries:\n      - name: failed\n        query: source:x\n      - name: \
         success\n        query: source:y\n    cases:\n      - name: then\n        \
         condition: ' failed > 4 THEN (success > 0 || success > failed) '\n",
        "",
    );
    let value = json(&body(&text, StatusStrategy::Release, None));
    assert_eq!(
        value["cases"][0]["condition"],
        "failed > 4 THEN (success > 0 || success > failed)"
    );
}

#[test]
fn the_other_measures_and_switches() {
    let text = block_rule(
        "    queries:\n      - query: source:x\n        from: signals\n        sum: \
         '@bytes'\n        keep_missing_groups: true\n      - query: source:y\n        max: \
         '@duration'\n    detection:\n      method: impossible_travel\n      \
         detect_ip_transitions: true\n    cases:\n      - severity: low\n",
        "",
    );
    // impossible_travel's aggregation wins over the measures the model
    // refuses; the compiler is held here on the switches only.
    let value = json(&body(&text, StatusStrategy::Release, None));
    assert_eq!(value["queries"][0]["dataSource"], "security_signals");
    assert_eq!(value["queries"][0]["hasOptionalGroupByFields"], true);
    assert!(
        value["queries"][1]
            .get("hasOptionalGroupByFields")
            .is_none()
    );
    assert_eq!(
        value["options"]["impossibleTravelOptions"],
        serde_json::json!({"baselineUserLocations": false, "detectIpTransition": true})
    );
    let sums = block_rule(
        "    queries:\n      - query: source:x\n        sum: '@bytes'\n      - query: \
         source:y\n        max: '@duration'\n    cases:\n      - condition: a > 1\n",
        "",
    );
    let value = json(&body(&sums, StatusStrategy::Release, None));
    assert_eq!(value["queries"][0]["aggregation"], "sum");
    assert_eq!(
        value["queries"][0]["metrics"],
        serde_json::json!(["@bytes"])
    );
    assert_eq!(value["queries"][1]["aggregation"], "max");
    assert_eq!(value["queries"][1]["name"], "b");
}

#[test]
fn the_severity_comes_from_the_case_then_the_rule() {
    for (top, case, expected) in [
        ("response:\n  alert_severity: Critical\n", "", "critical"),
        ("response:\n  alert_severity: Informational\n", "", "info"),
        ("", "", "info"),
        (
            "response:\n  alert_severity: Low\n",
            "        severity: high\n",
            "high",
        ),
    ] {
        let text = block_rule(
            &format!(
                "    queries:\n      - query: source:x\n    cases:\n      - condition: a > \
                 1\n{case}"
            ),
            top,
        );
        let value = json(&body(&text, StatusStrategy::Release, None));
        assert_eq!(value["cases"][0]["status"], expected, "{top}{case}");
    }
}

#[test]
fn the_derived_message_escapes_templates_and_holds_the_procedure() {
    let text = block_rule(
        "    queries:\n      - query: source:x\n    cases:\n      - name: many\n        \
         condition: a > 1\n",
        "response:\n  procedure:\n    analysis: Look at {{the user}}.\n",
    )
    .replace(
        "description: Failed logins.",
        "description: Uses {{x}} braces.",
    );
    let value = json(&body(&text, StatusStrategy::Release, None));
    let message = value["message"].as_str().unwrap();
    assert!(message.contains("Uses { {x} } braces."), "{message}");
    assert!(message.contains("- many: `a > 1`"), "{message}");
    assert!(
        message.contains("## Triage and response\n### analysis\nLook at { {the user} }."),
        "{message}"
    );
}

#[test]
fn the_calls_around_the_body() {
    let text = fixture("rule-datadog-minimal-1.0.yaml");
    with_rule(&text, |cx, rule| {
        let compiled = compile_rule(cx, rule, StatusStrategy::Release, None).unwrap();
        let validation = json(&validation_request(&compiled));
        assert_eq!(validation["method"], "POST");
        assert_eq!(
            validation["path"],
            "/api/v2/security_monitoring/rules/validation"
        );
        let update = json(&update_request(&compiled, "abc-def-ghi", Json::Int(4)));
        assert_eq!(update["method"], "PUT");
        assert_eq!(
            update["path"],
            "/api/v2/security_monitoring/rules/abc-def-ghi"
        );
        assert_eq!(update["body"]["version"], 4);
        assert!(
            update["body"].get("type").is_none(),
            "the update takes no type"
        );
        assert_eq!(update["body"]["name"], "Console login failures");
    });
}

#[test]
fn the_logs_search_bodies() {
    let start: jiff::Timestamp = "2026-11-27T10:00:00Z".parse().unwrap();
    let end: jiff::Timestamp = "2026-11-27T11:00:00Z".parse().unwrap();
    let value = json(&search_body(
        " source:okta ",
        start,
        end,
        50,
        &["main".to_owned()],
        Some("c1"),
    ));
    assert_eq!(
        value,
        serde_json::json!({
            "filter": {"query": "source:okta", "from": "2026-11-27T10:00:00Z",
                       "to": "2026-11-27T11:00:00Z", "indexes": ["main"]},
            "page": {"limit": 50, "cursor": "c1"},
            "sort": "-timestamp",
        })
    );
    let live = json(&live_search_request("source:okta", end));
    assert_eq!(live["path"], "/api/v2/logs/events/search");
    assert_eq!(live["body"]["filter"]["from"], "2026-11-27T10:59:00Z");
    assert_eq!(live["body"]["page"]["limit"], 1);
    assert_eq!(
        json(&search_body("x", start, end, 99_999, &[], None))["page"]["limit"],
        5000
    );
}

/// Every key of `ours` in the order of `theirs`, at every level.
fn same_order(ours: &Json, theirs: &Json, at: &str) {
    match (ours, theirs) {
        (Json::Object(_), Json::Object(_)) => {
            assert_eq!(keys(ours), keys(theirs), "{at}");
            for key in keys(ours) {
                same_order(
                    ours.get(&key).unwrap(),
                    theirs.get(&key).unwrap(),
                    &format!("{at}.{key}"),
                );
            }
        }
        (Json::Array(ours), Json::Array(theirs)) => {
            for (index, (ours, theirs)) in ours.iter().zip(theirs).enumerate() {
                same_order(ours, theirs, &format!("{at}[{index}]"));
            }
        }
        _ => {}
    }
}

/// The spec's tenant: the `soc` alias and the `managed-by:opentide` tag.
fn spec_tenant() -> opentide_compile::config::Tenant {
    opentide_compile::config::Tenant::from_json(
        &serde_json::from_value(serde_json::json!({
            "name": "datadog-eu",
            "setup": {
                "site": "datadoghq.eu",
                "tags": ["managed-by:opentide"],
                "notifications": {"soc": "@slack-soc-alerts"},
            },
        }))
        .unwrap(),
    )
    .unwrap()
}

/// The ids the spec's goldens give the rules the signal-correlation fixture
/// names.
fn spec_ids() -> datadog::RuleIds {
    [
        ("00000000-0000-4000-8003-000000000110", "q7x-2mf-k9d"),
        ("00000000-0000-4000-8003-000000000141", "k2p-8vn-4cx"),
    ]
    .into_iter()
    .map(|(uuid, id)| (uuid.to_owned(), id.to_owned()))
    .collect()
}

/// Datadog 1.2 (specifications RFC 0031): each new form's first deploy is
/// the spec's golden, byte for byte in its key order.
#[test]
fn the_1_2_forms_compile_to_the_spec_s_requests() {
    let tenant = spec_tenant();
    let ids = spec_ids();
    for name in [
        "rule-datadog-third-party-1.2",
        "rule-datadog-sequence-1.2",
        "rule-datadog-scheduled-1.2",
        "rule-datadog-signal-correlation-1.2",
    ] {
        let text = fixture(&format!("{name}.yaml"));
        let golden: Json =
            serde_json::from_str(&fixture(&format!("{name}.create.api.json"))).unwrap();
        let request = with_rule(&text, |cx, rule| {
            let compiled = datadog::compile_deployment_with(
                cx,
                rule,
                Some(&tenant),
                datadog::References::Tenant {
                    tenant: "datadog-eu",
                    ids: &ids,
                },
            )
            .unwrap();
            create_request(&compiled)
        });
        assert_eq!(json(&request), json(&golden), "{name}");
        same_order(&request, &golden, name);
    }
}

/// A dry run shows each rule a `from: signals` query names as
/// `<rule:UUID>`; a deploy whose tenant records no id for one fails with
/// `datadog_rule_reference`, naming both rules and the tenant.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "each path of a reference: resolved, missing, named, two in one query"
)]
fn rule_references_resolve_or_fail() {
    let text = fixture("rule-datadog-signal-correlation-1.2.yaml");
    let dry = body(&text, StatusStrategy::Release, None);
    let queries = json(dry.get("queries").unwrap());
    assert_eq!(
        queries[0]["query"],
        "@workflow.rule.id:(<rule:00000000-0000-4000-8003-000000000110>)"
    );
    assert_eq!(
        queries[1]["query"],
        "@workflow.rule.id:(<rule:00000000-0000-4000-8003-000000000141>) (@status:(high OR \
         critical))"
    );
    let mut ids = spec_ids();
    ids.remove("00000000-0000-4000-8003-000000000141");
    let error = with_rule(&text, |cx, rule| {
        datadog::compile_rule_with(
            cx,
            rule,
            StatusStrategy::Release,
            Some(&spec_tenant()),
            datadog::References::Tenant {
                tenant: " datadog-eu ",
                ids: &ids,
            },
        )
        .unwrap_err()
    });
    assert_eq!(
        error.code,
        opentide_compile::CompileCode::DatadogRuleReference
    );
    assert_eq!(error.code.as_str(), "datadog_rule_reference");
    for part in [
        "rule 00000000-0000-4000-8003-000000000143 (Okta brute force signal",
        "rule 00000000-0000-4000-8003-000000000141, which",
        "on tenant datadog-eu in",
    ] {
        assert!(error.reason.contains(part), "{part}: {}", error.reason);
    }
    assert!(
        error
            .to_string()
            .contains("Deploy rule 00000000-0000-4000-8003-000000000141 to that tenant first"),
        "{error}"
    );
    // A named rule the workspace holds is named with its name (here the rule
    // itself, which only the workspace check refuses).
    let named = text.replace(
        "rules: [00000000-0000-4000-8003-000000000141]",
        "rules: [00000000-0000-4000-8003-000000000143]",
    );
    assert_ne!(named, text);
    let error = with_rule(&named, |cx, rule| {
        datadog::compile_rule_with(
            cx,
            rule,
            StatusStrategy::Release,
            Some(&spec_tenant()),
            datadog::References::Tenant {
                tenant: "datadog-eu",
                ids: &ids,
            },
        )
        .unwrap_err()
    });
    assert!(
        error.reason.contains(
            "counts the signals of rule 00000000-0000-4000-8003-000000000143 (Okta brute force \
             signal"
        ),
        "{}",
        error.reason
    );
    // Two rules named in one query are ORed, in the order of `rules`, and an
    // upper-case UUID finds its id.
    let two = block_rule(
        "    queries:\n      - query: '@severity:high'\n        from: signals\n        rules: \
         [00000000-0000-4000-8003-000000000141, 00000000-0000-4000-8003-000000000110]\n    \
         cases:\n      - condition: a > 0\n",
        "",
    );
    let sent = with_rule(&two, |cx, rule| {
        assert_eq!(
            datadog::referenced_rules(rule),
            vec![
                "00000000-0000-4000-8003-000000000141",
                "00000000-0000-4000-8003-000000000110"
            ]
        );
        datadog::compile_body_with(
            cx,
            rule,
            StatusStrategy::Release,
            None,
            datadog::References::Tenant {
                tenant: "datadog-eu",
                ids: &spec_ids(),
            },
        )
        .unwrap()
    });
    assert_eq!(
        json(sent.get("queries").unwrap())[0]["query"],
        "@workflow.rule.id:(k2p-8vn-4cx OR q7x-2mf-k9d) (@severity:high)"
    );
}

/// The rules another names go first; the rest, and a cycle, keep their order.
#[test]
fn rules_named_by_others_deploy_first() {
    let rules = |list: &[(&str, &[&str])]| -> Vec<(String, Vec<String>)> {
        list.iter()
            .map(|(uuid, named)| {
                (
                    (*uuid).to_owned(),
                    named.iter().map(|named| (*named).to_owned()).collect(),
                )
            })
            .collect()
    };
    assert_eq!(datadog::reference_order(&[]), Vec::<usize>::new());
    assert_eq!(
        datadog::reference_order(&rules(&[("a", &[]), ("b", &[]), ("c", &[])])),
        vec![0, 1, 2]
    );
    assert_eq!(
        datadog::reference_order(&rules(&[("a", &["c"]), ("b", &[]), ("c", &["b"])])),
        vec![1, 2, 0]
    );
    // A rule not in the run, and the rule itself, are not waited for; the
    // case of a UUID does not matter.
    assert_eq!(
        datadog::reference_order(&rules(&[("a", &["z", "a"]), ("B", &[]), ("c", &["b"])])),
        vec![0, 1, 2]
    );
    assert_eq!(
        datadog::reference_order(&rules(&[("c", &["b"]), ("B", &[])])),
        vec![1, 0]
    );
    assert_eq!(
        datadog::reference_order(&rules(&[
            ("a", &["b"]),
            ("b", &["a"]),
            ("c", &[]),
            ("d", &["a"])
        ])),
        vec![2, 0, 1, 3]
    );
}

/// The ids deployment state records on the tenant for the rules a rule
/// names; a rule with none, or another tenant's, is left out.
#[test]
fn recorded_ids_read_the_named_rules_shards() {
    let text = fixture("rule-datadog-signal-correlation-1.2.yaml");
    let fs = MemoryFs::new();
    fs.create_dir("/ws/.opentide/states/deployment");
    fs.write(
        "/ws/.opentide/states/deployment/00000000-0000-4000-8003-000000000110.json",
        serde_json::json!({
            "schema": "deployment.state::1.0",
            "object_uuid": "00000000-0000-4000-8003-000000000110",
            "platforms": {"datadog": {"datadog-eu": "q7x-2mf-k9d", "datadog-us": "zzz"}},
        })
        .to_string(),
    );
    fs.write(
        "/ws/.opentide/states/deployment/00000000-0000-4000-8003-000000000141.json",
        serde_json::json!({
            "schema": "deployment.state::1.0",
            "object_uuid": "00000000-0000-4000-8003-000000000141",
            "platforms": {"datadog": {"datadog-us": "k2p-8vn-4cx"}},
        })
        .to_string(),
    );
    let ids = with_rule(&text, |_, rule| {
        datadog::recorded_ids(&fs, Path::new("/ws"), " datadog-eu", rule, false)
    });
    assert_eq!(
        ids.into_iter().collect::<Vec<_>>(),
        vec![(
            "00000000-0000-4000-8003-000000000110".to_owned(),
            "q7x-2mf-k9d".to_owned()
        )]
    );
}

/// datadog-1.0, "Exclusions": every query sent holds the entries, a
/// third-party rule's `rootQueries` too, and a rule to delete is not held back
/// by an entry it cannot compile.
#[test]
fn exclusions_are_in_every_query_a_rule_sends() {
    let entry = |operator: &str| {
        format!(
            "    exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
             match: [{{field: '@http.status_code', {operator}}}]\n"
        )
    };
    let queries = "    queries:\n      - query: source:a\n      - query: source:b\n    \
                   cases:\n      - condition: a > 0 && b > 0\n";
    let sent = |block: &str, strategy| {
        with_rule(&block_rule(block, ""), |cx, rule| {
            datadog::compile_rule(cx, rule, strategy, None).map(|compiled| json(&compiled.body))
        })
    };
    let body = sent(
        &format!("{queries}{}", entry("is: 204")),
        StatusStrategy::Release,
    )
    .unwrap();
    assert_eq!(
        body["queries"][0]["query"],
        "(source:a) -((@http.status_code:204))"
    );
    assert_eq!(
        body["queries"][1]["query"],
        "(source:b) -((@http.status_code:204))"
    );
    let third_party = "    detection:\n      method: third_party\n    queries:\n      - query: \
                       source:a\n    cases:\n      - query: '@severity:high'\n        \
                       severity: high\n";
    let body = sent(
        &format!("{third_party}{}", entry("is: 204")),
        StatusStrategy::Release,
    )
    .unwrap();
    assert_eq!(
        body["options"]["thirdPartyRuleOptions"]["rootQueries"][0]["query"],
        "(source:a) -((@http.status_code:204))"
    );
    let refused = format!("{queries}{}", entry("is: ok"));
    let error = sent(&refused, StatusStrategy::Release).unwrap_err();
    assert!(
        error.reason.contains("exclusion_operator_unsupported"),
        "{error:?}"
    );
    let body = sent(&refused, StatusStrategy::Deletion).unwrap();
    assert_eq!(body["queries"][0]["query"], "source:a");
}

/// A named rule's inflight id record that does not read stops a run that
/// records; a run that does not record never reads it.
#[test]
fn a_named_rules_unreadable_record_is_the_states_error_where_the_run_records() {
    let text = fixture("rule-datadog-signal-correlation-1.2.yaml");
    let fs = MemoryFs::new();
    fs.create_dir("/ws/.opentide/inflight/deployment");
    fs.write(
        "/ws/.opentide/inflight/deployment/00000000-0000-4000-8003-000000000141.json",
        "{ not json",
    );
    let error = |records: bool| {
        with_rule(&text, |_, rule| {
            datadog::unreadable_record(&fs, Path::new("/ws"), "datadog-eu", rule, records)
        })
        .map(|error| error.to_string())
    };
    let refused = error(true).unwrap();
    assert!(
        refused.contains("00000000-0000-4000-8003-000000000141"),
        "{refused}"
    );
    assert_eq!(error(false), None);
}

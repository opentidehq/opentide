use std::collections::VecDeque;
use std::sync::Mutex;

use opentide_connectors::connector::BoxFuture;
use opentide_connectors::drift::{Drift, Kind, State};

use super::*;

const UUID: &str = "00000000-0000-4000-8051-000000000001";

fn json(text: &str) -> Json {
    Json::parse(text).unwrap()
}

fn object(text: &str) -> Object {
    json(text).as_object().cloned().unwrap()
}

fn rule(platform: &str, expect: Expect) -> Expected {
    Expected {
        platform: platform.into(),
        tenant: "eu".into(),
        uuid: UUID.into(),
        name: "Rule | one".into(),
        status: "PRODUCTION".into(),
        expect,
        fails: false,
        body: json(r#"{"name": "r"}"#),
    }
}

fn finding(state: &'static str, differences: Vec<Difference>) -> Finding {
    Finding {
        expected: rule("datadog", Expect::Enabled),
        remote_id: Some("abc-123".into()),
        state,
        differences,
        reason: None,
    }
}

fn changed(path: &str, expected: Json, observed: Json) -> Difference {
    Difference {
        path: path.into(),
        kind: Kind::Changed,
        expected: Some(expected),
        observed: Some(observed),
    }
}

// --------------------------------------------------------------- values

#[test]
fn a_value_is_cut_after_240_characters() {
    let at = "é".repeat(VALUE_CHARS);
    assert_eq!(cut(&Json::str(&at)), Json::str(&at));
    let over = format!("{at}x");
    assert_eq!(cut(&Json::str(&over)), Json::Str(format!("{at}…")));
    assert_eq!(cut(&Json::Int(7)), Json::Int(7));
    let long = Json::Array((0..100_i64).map(Json::Int).collect());
    let Json::Str(text) = cut(&long) else {
        panic!("a long list is cut to text");
    };
    assert_eq!(text.chars().count(), VALUE_CHARS + 1);
    assert!(text.starts_with("[0,1,2,"), "{text}");
    assert!(text.ends_with('…'), "{text}");
}

#[test]
fn a_difference_prints_its_path_kind_and_both_values_cut() {
    let long = "q".repeat(300);
    let printed = difference_json(&changed("queries", Json::str(&long), Json::Bool(false)));
    assert_eq!(
        printed,
        json(&format!(
            r#"{{"path": "queries", "kind": "changed", "expected": "{}…", "observed": false}}"#,
            "q".repeat(VALUE_CHARS)
        ))
    );
    let added = Difference {
        path: "note".into(),
        kind: Kind::Added,
        expected: None,
        observed: Some(Json::str("x")),
    };
    assert_eq!(
        difference_json(&added),
        json(r#"{"path": "note", "kind": "added", "expected": null, "observed": "x"}"#)
    );
}

// --------------------------------------------------------------- the plan

#[test]
fn each_action_expects_its_state() {
    assert_eq!(expect_of("delete"), Expect::Absent);
    assert_eq!(expect_of("disable"), Expect::Disabled);
    assert_eq!(expect_of("create"), Expect::Enabled);
    assert_eq!(expect_of("update"), Expect::Enabled);
    assert_eq!(expect_of("upsert"), Expect::Enabled);
}

#[test]
fn a_body_is_the_tenant_s_entry_unwrapped_from_its_request() {
    let item = json(
        r#"{"uuid": "u", "api_request": {"method": "POST", "path": "/p", "body": {"n": 0}},
            "bodies": {"eu": {"method": "PUT", "path": "/p/1", "body": {"n": 1}},
                       "us": {"kind": "Scheduled"}}}"#,
    );
    assert_eq!(body_for(&item, "eu"), json(r#"{"n": 1}"#));
    assert_eq!(body_for(&item, "us"), json(r#"{"kind": "Scheduled"}"#));
    assert_eq!(body_for(&item, "other"), json(r#"{"n": 0}"#));
    // A `body` member that is part of the rule, with no request around it.
    let bare = json(r#"{"bodies": {"eu": {"body": "text", "path": "/x"}}}"#);
    assert_eq!(
        body_for(&bare, "eu"),
        json(r#"{"body": "text", "path": "/x"}"#)
    );
    assert_eq!(body_for(&json(r#"{"uuid": "u"}"#), "eu"), Json::Null);
}

#[test]
fn the_plan_lists_each_rule_once_per_tenant_with_its_body() {
    let payload = object(&format!(
        r#"{{"changes": [
            {{"platform": "datadog", "tenant": "eu", "uuid": "{UUID}", "name": "A", "status": "PRODUCTION", "action": "create"}},
            {{"platform": "datadog", "tenant": "eu", "uuid": "{UUID}", "name": "A", "status": "PRODUCTION", "action": "create"}},
            {{"platform": "datadog", "tenant": "us", "uuid": "{UUID}", "name": "A", "status": "PRODUCTION", "action": "update", "fails": true}},
            {{"platform": "sentinel", "tenant": "eu", "uuid": "{UUID}", "name": "A", "status": "REMOVED", "action": "delete"}},
            {{"platform": "datadog", "uuid": "{UUID}"}}
        ],
        "payloads": {{"datadog": [{{"uuid": "{UUID}", "bodies": {{
            "eu": {{"method": "POST", "body": {{"name": "eu"}}}},
            "us": {{"method": "POST", "body": {{"name": "us"}}}}}}}}]}}}}"#
    ));
    let found = expectations(&payload);
    let summary: Vec<(&str, &str, Expect, bool, Json)> = found
        .iter()
        .map(|rule| {
            (
                rule.platform.as_str(),
                rule.tenant.as_str(),
                rule.expect,
                rule.fails,
                rule.body.clone(),
            )
        })
        .collect();
    assert_eq!(
        summary,
        vec![
            (
                "datadog",
                "eu",
                Expect::Enabled,
                false,
                json(r#"{"name": "eu"}"#)
            ),
            (
                "datadog",
                "us",
                Expect::Enabled,
                true,
                json(r#"{"name": "us"}"#)
            ),
            ("sentinel", "eu", Expect::Absent, false, Json::Null),
        ]
    );
    assert_eq!(found[0].name, "A");
    assert_eq!(found[0].status, "PRODUCTION");
    assert_eq!(found[0].uuid, UUID);
    assert_eq!(expectations(&Object::new()), Vec::new());
}

// --------------------------------------------------------------- verdicts

#[test]
fn drift_fails_the_run_unless_allowed() {
    assert_eq!(
        verdict(false, 2, 1, 5, 9),
        Verdict {
            status: Status::Issues,
            exit: ExitCode::Failure,
            failure: Some(DRIFT_FOUND),
            message: "2 rules out of step with the repository".into(),
        }
    );
    assert_eq!(
        verdict(true, 1, 0, 0, 1),
        Verdict {
            status: Status::Issues,
            exit: ExitCode::Success,
            failure: None,
            message: "1 rule out of step with the repository".into(),
        }
    );
}

#[test]
fn an_unread_rule_is_never_a_pass() {
    assert_eq!(
        verdict(true, 0, 1, 3, 4),
        Verdict {
            status: Status::Failed,
            exit: ExitCode::Failure,
            failure: Some(DRIFT_INCOMPLETE),
            message: "1 rule could not be read; 3 others in sync".into(),
        }
    );
}

#[test]
fn nothing_compared_is_skipped_and_all_in_sync_passes() {
    let none = verdict(false, 0, 0, 0, 0);
    assert_eq!(
        (none.status, none.exit, none.failure, none.message.as_str()),
        (
            Status::Skipped,
            ExitCode::Success,
            None,
            "No rule to compare: the plan reads no rule on a tenant"
        )
    );
    assert_eq!(
        verdict(false, 0, 0, 0, 2).message,
        "No rule could be compared: 2 rules on platforms without a drift read-back"
    );
    assert_eq!(
        verdict(false, 0, 0, 1, 1),
        Verdict {
            status: Status::Passed,
            exit: ExitCode::Success,
            failure: None,
            message: "1 rule in sync with the repository".into(),
        }
    );
}

#[test]
fn each_state_is_drift_unchecked_or_neither() {
    for state in STATES {
        let found = finding(state, Vec::new());
        assert_eq!(found.is_drift(), DRIFT_STATES.contains(&state), "{state}");
        assert_eq!(
            found.is_unchecked(),
            UNCHECKED_STATES.contains(&state),
            "{state}"
        );
    }
    assert_eq!(
        STATES
            .iter()
            .filter(|state| DRIFT_STATES.contains(state))
            .count(),
        4
    );
}

#[test]
fn the_document_counts_every_state_and_lists_what_is_not_in_sync() {
    let mut unsupported = finding("unsupported", Vec::new());
    unsupported.expected.platform = "splunk".into();
    unsupported.expected.tenant = "prod".into();
    unsupported.remote_id = None;
    let mut us = finding("in_sync", Vec::new());
    us.expected.tenant = "us".into();
    let findings = vec![
        finding("in_sync", Vec::new()),
        finding(
            "drifted",
            vec![changed("isEnabled", Json::Bool(true), Json::Bool(false))],
        ),
        us,
        unsupported,
    ];
    let data = document(&findings);
    assert_eq!(
        data.get("summary").unwrap(),
        &json(
            r#"{"rules": 4, "in_sync": 2, "inflight": 0, "drifted": 1, "missing": 0, "lingering": 0,
                "not_deployed": 0, "unreadable": 0, "not_reached": 0, "unsupported": 1}"#
        )
    );
    assert_eq!(
        data.get("platforms").unwrap(),
        &json(
            r#"[{"platform": "datadog", "supported": true, "tenants": ["eu", "us"]},
                {"platform": "splunk", "supported": false, "tenants": ["prod"]}]"#
        )
    );
    assert_eq!(
        data.get("findings").unwrap(),
        &json(&format!(
            r#"[{{"platform": "datadog", "tenant": "eu", "uuid": "{UUID}", "name": "Rule | one",
                 "status": "PRODUCTION", "expect": "enabled", "remote_id": "abc-123", "state": "drifted",
                 "differences": [{{"path": "isEnabled", "kind": "changed", "expected": true, "observed": false}}],
                 "inflight": null, "reason": null}},
                {{"platform": "splunk", "tenant": "prod", "uuid": "{UUID}", "name": "Rule | one",
                 "status": "PRODUCTION", "expect": "enabled", "remote_id": null, "state": "unsupported",
                 "differences": [], "inflight": null, "reason": null}}]"#
        ))
    );
}

#[test]
fn the_text_body_lists_each_rule_not_in_sync_and_why() {
    let mut unread = finding("not_reached", Vec::new());
    unread.reason = Some("no answer".into());
    let mut unsupported = finding("unsupported", Vec::new());
    unsupported.reason = Some("not printed".into());
    let body = text_body(&[
        finding("in_sync", Vec::new()),
        finding(
            "drifted",
            vec![changed("isEnabled", Json::Bool(true), Json::Bool(false))],
        ),
        unread,
        unsupported,
    ]);
    let [Block::Lines(lines)] = body.as_slice() else {
        panic!("one block of lines: {body:?}");
    };
    let text: Vec<String> = lines.iter().map(Text::as_plain).collect();
    assert_eq!(
        text,
        [
            format!("drifted      datadog/eu  Rule | one ({UUID})"),
            "             changed isEnabled".to_owned(),
            format!("not_reached  datadog/eu  Rule | one ({UUID})"),
            "             no answer".to_owned(),
            format!("unsupported  datadog/eu  Rule | one ({UUID})"),
        ]
    );
    assert!(text_body(&[finding("in_sync", Vec::new())]).is_empty());
}

// --------------------------------------------------------------- reading

/// A read-back that answers from a script and records what it was asked.
#[derive(Default)]
struct Scripted {
    answers: Mutex<VecDeque<Result<Drift, ConnectorError>>>,
    seen: Mutex<Vec<read_back::Request>>,
}

impl Scripted {
    fn answering(answers: Vec<Result<Drift, ConnectorError>>) -> Self {
        Self {
            answers: Mutex::new(answers.into()),
            seen: Mutex::default(),
        }
    }

    fn seen(&self) -> Vec<String> {
        self.seen
            .lock()
            .unwrap()
            .iter()
            .map(|request| format!("{} {}", request.rule_id, request.expect.name()))
            .collect()
    }
}

impl Reader for Scripted {
    fn read<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a read_back::Request,
    ) -> BoxFuture<'a, Result<Drift, ConnectorError>> {
        self.seen.lock().unwrap().push(request.clone());
        let answer = self
            .answers
            .lock()
            .unwrap()
            .pop_front()
            .unwrap_or(Err(ConnectorError::Cancelled));
        Box::pin(async move { answer })
    }
}

fn drifted() -> Drift {
    Drift {
        state: State::Drifted,
        differences: vec![changed("isEnabled", Json::Bool(true), Json::Bool(false))],
    }
}

fn refused() -> ConnectorError {
    ConnectorError::refused("datadog", "eu", "HTTP 403 on the read", None)
}

fn unreachable() -> ConnectorError {
    ConnectorError::Unreachable {
        platform: "datadog".into(),
        tenant: "eu".into(),
        address: "https://api.datadoghq.eu".into(),
        reason: "connection refused".into(),
    }
}

/// A workspace whose deployment state binds *uuid* on Datadog's `eu`.
fn workspace_with_binding(uuid: &str, id: &str) -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    let states = root.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{uuid}.json")),
        format!(
            r#"{{"schema": "deployment.state::1.0", "object_uuid": "{uuid}", "platforms": {{"datadog": {{"eu": "{id}"}}}}}}"#
        ),
    )
    .unwrap();
    root
}

struct Harness {
    env: Env,
    environment: Environment,
    setup: opentide_core::json::Object,
    root: tempfile::TempDir,
}

impl Harness {
    fn new(env: &[(&str, &str)]) -> Self {
        let env = Env::from_pairs(env.iter().map(|(k, v)| ((*k).to_owned(), (*v).to_owned())));
        Self {
            environment: Environment::from_pairs(env.iter()),
            env,
            setup: object(r#"{"site": "datadoghq.eu", "api_key": "$DD_K", "app_key": "$DD_A"}"#),
            root: workspace_with_binding(UUID, "abc-123"),
        }
    }

    fn read(&self, rules: &[&Expected], reader: &dyn Reader, interrupted: bool) -> Vec<Finding> {
        let stop = move || interrupted;
        let cx = Context {
            repo: None,
            env: &self.env,
            cwd: self.root.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &stop,
        };
        let place = Place {
            platform: "datadog",
            tenant: "eu",
            setup: &self.setup,
            environment: &self.environment,
            root: self.root.path(),
        };
        read_tenant(&place, rules, reader, &cx)
    }
}

fn states(findings: &[Finding]) -> Vec<(&str, Option<&str>)> {
    findings
        .iter()
        .map(|finding| (finding.state, finding.remote_id.as_deref()))
        .collect()
}

const KEYS: [(&str, &str); 2] = [("DD_K", "k"), ("DD_A", "a")];

#[test]
fn each_bound_rule_is_read_by_its_binding_and_gets_the_reader_s_verdict() {
    let harness = Harness::new(&KEYS);
    let reader = Scripted::answering(vec![
        Ok(drifted()),
        Ok(Drift {
            state: State::Lingering,
            differences: Vec::new(),
        }),
    ]);
    let enabled = rule("datadog", Expect::Enabled);
    let gone = rule("datadog", Expect::Absent);
    let found = harness.read(&[&enabled, &gone], &reader, false);
    assert_eq!(reader.seen(), ["abc-123 enabled", "abc-123 absent"]);
    assert_eq!(
        states(&found),
        [("drifted", Some("abc-123")), ("lingering", Some("abc-123"))]
    );
    assert_eq!(found[0].differences, drifted().differences);
    assert_eq!(found[0].reason, None);
}

#[test]
fn an_unbound_rule_is_not_deployed_and_an_unbound_disable_is_skipped() {
    let harness = Harness::new(&KEYS);
    let reader = Scripted::default();
    let mut enabled = rule("datadog", Expect::Enabled);
    enabled.uuid = "00000000-0000-4000-8051-0000000000ff".into();
    let mut disabled = enabled.clone();
    disabled.expect = Expect::Disabled;
    let mut deleted = enabled.clone();
    deleted.expect = Expect::Absent;
    let found = harness.read(&[&enabled, &disabled, &deleted], &reader, false);
    assert_eq!(reader.seen(), Vec::<String>::new());
    assert_eq!(states(&found), [("not_deployed", None)]);
    assert_eq!(found[0].reason.as_deref(), Some(NOT_DEPLOYED));
}

#[test]
fn a_rule_that_does_not_compile_is_unreadable_never_read() {
    let harness = Harness::new(&KEYS);
    let reader = Scripted::default();
    let mut failing = rule("datadog", Expect::Enabled);
    failing.fails = true;
    let found = harness.read(&[&failing], &reader, false);
    assert_eq!(reader.seen(), Vec::<String>::new());
    assert_eq!(states(&found), [("unreadable", None)]);
    assert_eq!(found[0].reason.as_deref(), Some(NOT_COMPILED));
}

#[test]
fn a_refused_read_is_unreadable_and_the_next_rule_is_still_read() {
    let harness = Harness::new(&KEYS);
    let reader = Scripted::answering(vec![
        Err(refused()),
        Ok(Drift {
            state: State::InSync,
            differences: Vec::new(),
        }),
    ]);
    let first = rule("datadog", Expect::Enabled);
    let second = rule("datadog", Expect::Disabled);
    let found = harness.read(&[&first, &second], &reader, false);
    assert_eq!(reader.seen().len(), 2);
    assert_eq!(
        states(&found),
        [
            ("unreadable", Some("abc-123")),
            ("in_sync", Some("abc-123"))
        ]
    );
    assert_eq!(found[0].reason.as_deref(), Some("HTTP 403 on the read"));
}

#[test]
fn a_tenant_that_stops_answering_is_not_asked_again() {
    let harness = Harness::new(&KEYS);
    let reader = Scripted::answering(vec![Err(unreachable()), Ok(drifted())]);
    let first = rule("datadog", Expect::Enabled);
    let second = rule("datadog", Expect::Disabled);
    let found = harness.read(&[&first, &second], &reader, false);
    assert_eq!(reader.seen().len(), 1);
    assert_eq!(
        states(&found),
        [
            ("not_reached", Some("abc-123")),
            ("not_reached", Some("abc-123"))
        ]
    );
    assert_eq!(found[0].reason, found[1].reason);
    assert!(
        found[1]
            .reason
            .as_deref()
            .unwrap()
            .contains("connection refused"),
        "{:?}",
        found[1].reason
    );
}

#[test]
fn a_tenant_without_its_credentials_is_not_reached_and_not_read() {
    let harness = Harness::new(&[("DD_K", "k")]);
    let reader = Scripted::default();
    let enabled = rule("datadog", Expect::Enabled);
    let found = harness.read(&[&enabled], &reader, false);
    assert_eq!(reader.seen(), Vec::<String>::new());
    assert_eq!(states(&found), [("not_reached", Some("abc-123"))]);
    assert!(
        found[0].reason.as_deref().unwrap().contains("DD_A"),
        "{:?}",
        found[0].reason
    );
}

#[test]
fn an_interrupted_run_reads_nothing_more() {
    let harness = Harness::new(&KEYS);
    let reader = Scripted::default();
    let enabled = rule("datadog", Expect::Enabled);
    let found = harness.read(&[&enabled], &reader, true);
    assert_eq!(reader.seen(), Vec::<String>::new());
    assert_eq!(states(&found), [("not_reached", Some("abc-123"))]);
    assert_eq!(found[0].reason.as_deref(), Some("interrupted"));
}

#[test]
fn a_platform_that_derives_its_ids_reads_by_the_uuid() {
    let harness = Harness::new(&KEYS);
    let place = Place {
        platform: "sentinel",
        tenant: "eu",
        setup: &harness.setup,
        environment: &harness.environment,
        root: harness.root.path(),
    };
    let sentinel = rule("sentinel", Expect::Enabled);
    assert_eq!(planned(&place, &sentinel), Some(Ok(UUID.to_owned())));
    let datadog = Place {
        platform: "datadog",
        ..place
    };
    let bound = rule("datadog", Expect::Enabled);
    assert_eq!(planned(&datadog, &bound), Some(Ok("abc-123".to_owned())));
}

#[test]
fn a_platform_without_a_read_back_is_unsupported_and_never_connected() {
    let harness = Harness::new(&[]);
    let stop = || false;
    let cx = Context {
        repo: None,
        env: &harness.env,
        cwd: harness.root.path(),
        proxy: None,
        version: "9.9.9",
        interrupted: &stop,
    };
    let splunk = rule("splunk", Expect::Enabled);
    let config = opentide_compile::config::Config::default();
    let found = read_all(
        &[splunk],
        &config,
        harness.root.path(),
        &cx,
        &Registry::new(),
    );
    assert_eq!(states(&found), [("unsupported", None)]);
    assert_eq!(
        found[0].reason.as_deref(),
        Some("splunk has no drift read-back yet: its rules are not compared (supported: false)")
    );
}

// --------------------------------------------------------------- Markdown

#[test]
fn the_markdown_report_lists_each_drifted_rule_with_its_paths() {
    let mut bound = finding(
        "drifted",
        vec![changed(
            "queries",
            Json::str("a | b"),
            Json::str("a | c\nd"),
        )],
    );
    bound.remote_id = Some("abc-123".into());
    let text = markdown::render(&[bound, finding("in_sync", Vec::new())], "9.9.9");
    assert_eq!(
        text,
        format!(
            "{marker}\n# opentide drift: 1 rule out of step\n\nEach rule the repository deploys \
             was read back from its tenant and compared with what `opentide deploy` would send. \
             A rule is in sync when the next deploy would send it nothing.\n\n\
             | Platform | Tenant | in sync | drifted |\n|---|---|--:|--:|\n| datadog | eu | 1 | 1 |\n\n\
             ## Changed on the tenant (1)\n\n{advice}\n\n\
             ### Rule \\| one — `datadog/eu`\n\nUUID `{UUID}` · status `PRODUCTION` · expected \
             enabled · remote id `abc-123`\n\n\
             | Path | Change | Repository | Tenant |\n|---|---|---|---|\n\
             | `queries` | changed | `a \\| b` | `a \\| c d` |\n\n\
             ---\n_Generated by `opentide drift` 9.9.9. Nothing was written to any tenant._\n",
            marker = markdown::MARKER,
            advice = markdown::advice("drifted"),
        )
    );
}

#[test]
fn the_markdown_title_never_calls_an_unread_rule_in_sync() {
    let title = |findings: &[Finding]| markdown::title(&counts(findings));
    assert_eq!(
        title(&[finding("in_sync", Vec::new())]),
        "# opentide drift: tenants in sync"
    );
    assert_eq!(
        title(&[finding("inflight", Vec::new())]),
        "# opentide drift: tenants in sync"
    );
    assert_eq!(
        title(&[
            finding("not_reached", Vec::new()),
            finding("in_sync", Vec::new())
        ]),
        "# opentide drift: 1 rule could not be read"
    );
    assert_eq!(
        title(&[
            finding("unreadable", Vec::new()),
            finding("unreadable", Vec::new())
        ]),
        "# opentide drift: 2 rules could not be read"
    );
    assert_eq!(
        title(&[finding("unsupported", Vec::new())]),
        "# opentide drift: nothing compared"
    );
    assert_eq!(
        title(&[
            finding("not_deployed", Vec::new()),
            finding("unreadable", Vec::new())
        ]),
        "# opentide drift: 1 rule out of step"
    );
}

#[test]
fn the_markdown_report_counts_unsupported_rules_by_platform() {
    let mut other = finding("unsupported", Vec::new());
    other.expected.platform = "splunk".into();
    let mut reason = finding("not_deployed", Vec::new());
    reason.reason = Some("no binding | here".into());
    reason.remote_id = Some(UUID.into());
    let text = markdown::render(
        &[
            finding("unsupported", Vec::new()),
            finding("unsupported", Vec::new()),
            other,
            reason,
        ],
        "1.0.0",
    );
    assert!(
        text.contains("- `datadog`: 2 rules not compared\n- `splunk`: 1 rule not compared\n"),
        "{text}"
    );
    assert!(text.contains("> no binding \\| here\n"), "{text}");
    assert!(
        text.contains("expected enabled\n\n> no binding"),
        "a remote id equal to the uuid is not repeated: {text}"
    );
}

#[test]
fn a_cell_escapes_what_breaks_a_table() {
    assert_eq!(markdown::cell(None), "—");
    assert_eq!(
        markdown::cell(Some(&Json::str("a`b\\c|d\re"))),
        "`a'b\\\\c\\|d e`"
    );
    assert_eq!(
        markdown::cell(Some(&json(r#"{"k": [1]}"#))),
        "`{\"k\":[1]}`"
    );
    let long = Json::str("x".repeat(VALUE_CHARS + 5));
    assert_eq!(
        markdown::cell(Some(&long)),
        format!("`{}…`", "x".repeat(VALUE_CHARS))
    );
    assert_eq!(markdown::plain("a|b\nc"), "a\\|b c");
}

#[test]
fn every_state_has_a_heading_and_advice() {
    for state in STATES.iter().filter(|state| **state != "in_sync") {
        assert_ne!(markdown::heading(state), "In sync", "{state}");
        assert!(!markdown::advice(state).is_empty(), "{state}");
    }
    assert_eq!(markdown::heading("in_sync"), "In sync");
    assert_eq!(markdown::advice("in_sync"), "");
}

//! `opentide drift` on a Datadog rule whose `from: signals` queries name other rules (#4722),
//! through the CLI flow: the tenant holds the rule as Datadog's own create fixture has it, with
//! the ids it gave the named rules, and the platform's own comparison
//! (`opentide_connectors::datadog::audit_held`) gives the verdict. The auditor is scripted: no
//! request leaves the test.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::drift::{Args, Context, Finding, compare};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, Auditor, BoxFuture, Platform, TenantContext,
};
use opentide_connectors::{Registry, datadog};

/// The rule, and the two its queries name.
const RULE: &str = "00000000-0000-4000-8003-000000000143";
const FIRST: &str = "00000000-0000-4000-8003-000000000110";
const SECOND: &str = "00000000-0000-4000-8003-000000000141";
/// The ids the tenant gave the named rules, as the create fixture has them.
const FIRST_ID: &str = "q7x-2mf-k9d";
const SECOND_ID: &str = "k2p-8vn-4cx";

/// A Datadog that holds the rule of the create fixture, its first query
/// replaced when `query` is set.
struct Holding {
    query: Option<&'static str>,
    asked: Arc<Mutex<Vec<String>>>,
}

impl Auditor for Holding {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.asked.lock().unwrap().push(request.rule_id.clone());
        let fixture = Json::parse(&fixture(
            "rule-datadog-signal-correlation-1.2.create.api.json",
        ))
        .unwrap();
        let mut held = fixture.get("body").unwrap().clone();
        let members = held.as_object_mut().unwrap();
        members.insert("id".into(), Json::str(&request.rule_id));
        // A `PREVIEW` deploy adds its tag: not what these tests are about.
        members.insert("tags".into(), request.body.get("tags").unwrap().clone());
        if let Some(query) = self.query {
            let Some(Json::Array(queries)) = members.get_mut("queries") else {
                panic!("the fixture has no queries");
            };
            queries[0]
                .as_object_mut()
                .unwrap()
                .insert("query".into(), Json::str(query));
        }
        let audit = datadog::audit_held(request, Some(&held));
        Box::pin(async move { Ok(audit) })
    }
}

impl Platform for Holding {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

fn fixture(name: &str) -> String {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/datadog");
    std::fs::read_to_string(folder.join(name)).unwrap()
}

fn write(ws: &Path, path: &str, text: &str) {
    let path = ws.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// The rule deployed on the tenant `eu`, which accepts `strategies`, with
/// `bound`, `(uuid, id)`, in deployment state.
fn workspace(status: &str, strategies: &str, bound: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        ".opentide/configurations/platforms/datadog.toml",
        &format!(
            "[platform]\nenabled = true\nname = \"Datadog\"\n\n[[tenants]]\nname = \"eu\"\n\
             strategies = [{strategies}]\n[tenants.setup]\nsite = \"datadoghq.eu\"\n\
             api_key = \"$DD_API_KEY\"\napp_key = \"$DD_APP_KEY\"\n"
        ),
    );
    let rule = fixture("rule-datadog-signal-correlation-1.2.yaml")
        .replace("status: PRODUCTION", &format!("status: {status}"));
    write(dir.path(), "objects/rules/signals.yaml", &rule);
    for (uuid, id) in bound {
        write(
            dir.path(),
            &format!(".opentide/states/deployment/{uuid}.json"),
            &format!(
                "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"datadog\": {{\"eu\": \"{id}\"}}}}, \
                 \"schema\": \"deployment.state::1.0\"}}"
            ),
        );
    }
    dir
}

/// The inflight id record of pull request 11, binding *uuid* on `eu`.
fn record(ws: &Path, uuid: &str, id: &str) {
    write(
        ws,
        &format!(".opentide/inflight/deployment/{uuid}.json"),
        &format!(
            "{{\"changes\": {{\"datadog\": {{\"eu\": [{{\"number\": 11, \"platform\": \"github\", \
             \"recorded_at\": \"2999-01-01T00:00:00+00:00\", \"url\": \
             \"https://github.com/example/detections/pull/11\", \"version\": 1}}]}}}}, \
             \"object_uuid\": \"{uuid}\", \"platforms\": {{\"datadog\": {{\"eu\": \"{id}\"}}}}, \
             \"schema\": \"inflight.deployment::1.0\"}}\n"
        ),
    );
}

/// The rule's finding, and the ids the tenant was asked for.
fn drift(ws: &Path, query: Option<&'static str>) -> (Finding, Vec<String>) {
    let asked = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Holding {
            query,
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    let env = Env::from_pairs([("DD_API_KEY", "dummy-key-1"), ("DD_APP_KEY", "dummy-key-2")]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    let findings = compare(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &registry,
    )
    .unwrap()
    .findings;
    let finding = findings
        .into_iter()
        .find(|finding| finding.expected.uuid == RULE)
        .unwrap();
    let asked = asked.lock().unwrap().clone();
    (finding, asked)
}

const BOTH: &str = "\"PREVIEW\", \"RELEASE\"";
const DEPLOYED: [(&str, &str); 3] = [
    (RULE, "abc-def-ghi"),
    (FIRST, FIRST_ID),
    (SECOND, SECOND_ID),
];

fn paths(finding: &Finding) -> Vec<&str> {
    finding
        .differences
        .iter()
        .map(|difference| difference.path.as_str())
        .collect()
}

#[test]
fn a_rule_deployed_and_left_alone_is_in_sync() {
    let ws = workspace("PRODUCTION", BOTH, &DEPLOYED);
    let (finding, asked) = drift(ws.path(), None);
    assert_eq!(finding.state, "in_sync", "{:?}", finding.differences);
    assert_eq!(asked, ["abc-def-ghi"]);
}

/// The held query names a third rule: drift, with the two ids and no placeholder.
#[test]
fn a_reference_to_another_rule_is_drift() {
    let ws = workspace("PRODUCTION", BOTH, &DEPLOYED);
    let (finding, _) = drift(ws.path(), Some("@workflow.rule.id:(zzz-zzz-zzz)"));
    assert_eq!(finding.state, "drifted");
    assert_eq!(paths(&finding), ["queries[0].query"]);
    let difference = &finding.differences[0];
    assert_eq!(
        difference.expected,
        Some(Json::str("@workflow.rule.id:(q7x-2mf-k9d)"))
    );
    assert_eq!(
        difference.observed,
        Some(Json::str("@workflow.rule.id:(zzz-zzz-zzz)"))
    );
}

/// A named rule the tenant never gave an id: whatever rule the held query names, it is not that
/// one. The other query, whose rule is recorded, is no difference.
#[test]
fn a_named_rule_with_no_recorded_id_is_drift_on_its_query_alone() {
    let ws = workspace("PRODUCTION", BOTH, &[DEPLOYED[0], DEPLOYED[2]]);
    let (finding, _) = drift(ws.path(), None);
    assert_eq!(finding.state, "drifted");
    assert_eq!(paths(&finding), ["queries[0].query"]);
    assert_eq!(
        finding.differences[0].expected,
        Some(Json::str(format!("@workflow.rule.id:(<rule:{FIRST}>)")))
    );
}

/// On a tenant that accepts only `PREVIEW` the inflight id record is state: a named rule a pull
/// request created is read from it. On one that takes `RELEASE` it is not.
#[test]
fn a_named_rule_a_pull_request_created_is_read_from_its_record() {
    for (strategies, state) in [("\"PREVIEW\"", "in_sync"), (BOTH, "drifted")] {
        let ws = workspace("DEVELOPMENT", strategies, &[DEPLOYED[0], DEPLOYED[2]]);
        record(ws.path(), FIRST, FIRST_ID);
        let (finding, _) = drift(ws.path(), None);
        assert_eq!(
            finding.state, state,
            "{strategies}: {:?}",
            finding.differences
        );
    }
}

/// The record of a named rule does not read: which id the query should name is not known, so the
/// rule is `unreadable` with the state's code, never drifted, and nothing is asked.
#[test]
fn a_named_rules_record_that_does_not_read_leaves_the_rule_unreadable() {
    let ws = workspace("DEVELOPMENT", "\"PREVIEW\"", &DEPLOYED);
    write(
        ws.path(),
        &format!(".opentide/inflight/deployment/{FIRST}.json"),
        "{}",
    );
    let (finding, asked) = drift(ws.path(), None);
    assert_eq!(finding.state, "unreadable");
    assert!(
        finding.reason.as_deref().is_some_and(
            |reason| reason.contains(FIRST) && reason.contains("deployment_state_shape")
        ),
        "{:?}",
        finding.reason
    );
    assert_eq!(asked, [] as [&str; 0]);
}

//! Elastic Security against the cassettes recorded from the Python client
//! (`tests/cassettes/elastic/`, `cargo xtask cassettes record
//! elastic/<scenario>`): every request the connector sends must be the
//! Python client's, in order (a JSON body as the same data), the retries of a gateway's
//! answer included.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod held_port;
mod support;

use opentide_compile::json::Json;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{
    DeployRequest, DeployScope, Deployer, Operation, QueryRequest,
};
use opentide_connectors::elastic::{self, Deployed, Elastic, ElasticError, ElasticRule, Strategy};
use opentide_connectors::runtime::block_on;
use support::{Replayed, fixture, items, text, timestamp, window};

const SETUP: &str = r#"
ssl = true
url = "https://kibana.elastic.invalid"
elasticsearch_url = "https://es.elastic.invalid"
api_key = "$ELASTIC_API_KEY"
space = "soc"
index = ["logs-*", "winlogbeat-*"]
"#;

fn setup_index() -> Vec<String> {
    vec!["logs-*".into(), "winlogbeat-*".into()]
}

fn replay(scenario: &str) -> Replayed {
    Replayed::start(
        scenario,
        elastic::PLATFORM,
        SETUP,
        "ELASTIC_API_KEY",
        &elastic::http_settings(std::time::Duration::from_secs(30)),
    )
}

/// `elastic/query` as recorded: the Python client sent a search (a `POST`
/// that only reads) again each time its gateway answered with a 504, three
/// times, and so does the connector (#3425). The policy is the standard
/// one, its waits shortened.
fn replay_query() -> Replayed {
    let mut settings = elastic::http_settings(std::time::Duration::from_secs(30));
    assert_eq!(
        settings.retry,
        opentide_connectors::retry::RetryPolicy::standard()
    );
    settings.retry.base_delay = std::time::Duration::from_millis(1);
    Replayed::start(
        "elastic/query",
        elastic::PLATFORM,
        SETUP,
        "ELASTIC_API_KEY",
        &settings,
    )
}

fn rules(key: &str) -> Vec<ElasticRule> {
    let inputs = fixture("elastic");
    items(inputs.get(key).unwrap())
        .iter()
        .map(|rule| ElasticRule {
            rule_id: text(rule.get("rule_id").unwrap()).to_owned(),
            name: text(rule.get("name").unwrap()).to_owned(),
            strategy: match text(rule.get("status").unwrap()) {
                "REMOVED" => Strategy::Deletion,
                "DISABLED" => Strategy::Disablement,
                _ => Strategy::Active,
            },
            block: rule.get("block").unwrap().clone(),
            payload: rule.get("payload").unwrap().clone(),
        })
        .collect()
}

fn summary(deployed: &Deployed) -> String {
    match deployed {
        Deployed::Failed {
            event,
            status,
            error,
        } => {
            format!("{event} {status:?}: {error}")
        }
        other => format!("{other:?}"),
    }
}

#[test]
fn elastic_deploy_sends_the_documented_requests() {
    let tenant = replay("elastic/deploy");
    let seen = block_on(async {
        let mut seen = Vec::new();
        for rule in rules("deploy") {
            match Elastic
                .deploy_rule(tenant.cx(), &rule, &setup_index())
                .await
            {
                Ok(outcome) => seen.push(format!(
                    "{} {}{}",
                    &rule.rule_id[34..],
                    summary(&outcome.deployed),
                    if outcome.warnings.is_empty() {
                        String::new()
                    } else {
                        format!(" {:?}", outcome.warnings)
                    }
                )),
                // The tenant refuses the key: the rest of the batch is not sent.
                Err(ElasticError::Tenant(error)) => {
                    seen.push(format!("{} tenant: {error}", &rule.rule_id[34..]));
                    break;
                }
                Err(other) => panic!("{other:?}"),
            }
        }
        seen
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        seen,
        [
            "01 Created",
            "02 Updated",
            "03 Recreated",
            "04 refusing_to_modify_prebuilt_rule None: refusing to modify prebuilt rule",
            // The delete of a rule the tenant does not hold (404) deleted nothing.
            "05 Gone",
            "06 Created",
            "07 Created",
            "08 Created",
            "09 elasticsearch_checks_failed None: Data view 'dv-missing' lookup failed (HTTP 404)",
            "0a tenant: Tenant replayed auth error: HTTP 401",
        ]
    );
}

#[test]
fn elastic_a_single_byte_off_fails() {
    let mut rule = rules("deploy").remove(0);
    if let Json::Object(payload) = &mut rule.payload {
        payload.insert("risk_score".into(), Json::Int(74));
    }
    let tenant = replay("elastic/deploy");
    let _ = block_on(async {
        Elastic
            .deploy_rule(tenant.cx(), &rule, &setup_index())
            .await
    });
    let mismatches = tenant.verify();
    // The lookup is the recorded one; the create's body is not.
    assert_eq!(mismatches[0].index, 1, "{mismatches:?}");
    assert!(mismatches[0].detail.starts_with("bodies differ at byte "));
}

/// A `_find` page that is not JSON stops the listing with serde_json's
/// reason and where it found the fault.
#[test]
fn elastic_find_rules_names_a_body_that_is_not_json() {
    let mut cassette = support::cassette("elastic/deploy");
    let mut lookup = cassette.interactions.remove(0);
    lookup.request.url =
        "https://kibana.elastic.invalid/s/soc/api/detection_engine/rules/_find?page=1&per_page=100"
            .into();
    lookup.response.status = 200;
    lookup.response.body = opentide_cassette::Body::Text("<html>".into());
    cassette.interactions = vec![lookup];
    let tenant = Replayed::start_with(
        cassette,
        elastic::PLATFORM,
        SETUP,
        "ELASTIC_API_KEY",
        &elastic::http_settings(std::time::Duration::from_secs(30)),
    );
    let error = block_on(async { Elastic.find_rules(tenant.cx(), 1, 100).await })
        .unwrap()
        .unwrap_err();
    assert!(tenant.verify().is_empty(), "{:?}", tenant.verify());
    assert!(matches!(error, elastic::FindError::NotJson(_)), "{error:?}");
    assert_eq!(
        error.to_string(),
        "the response is not JSON: expected value at line 1 column 1"
    );
}

#[test]
fn elastic_query_sends_the_documented_requests() {
    let inputs = fixture("elastic");
    let query = inputs.get("query").unwrap();
    let window = window(query.get("window").unwrap());
    let tenant = replay_query();
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for item in items(query.get("queries").unwrap()) {
            let mut request = QueryRequest::new(text(item.get("text").unwrap()), "", window);
            request.limit = match item.get("limit") {
                Some(Json::Int(limit)) => usize::try_from(*limit).unwrap(),
                _ => 100,
            };
            request.language = item
                .get("language")
                .map(|l| text(l).to_owned())
                .unwrap_or_default();
            request.index = item
                .get("index")
                .map(|index| items(index).iter().map(|i| text(i).to_owned()).collect())
                .unwrap_or_default();
            request.data_view = item.get("data_view").map(|v| text(v).to_owned());
            outcomes.push(Elastic.run(tenant.cx(), &request, &setup_index()).await);
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let rows = |at: usize| {
        let result = outcomes[at].as_ref().unwrap();
        (
            serde_json::to_string(&result.rows).unwrap(),
            result.truncated,
            result.language.clone().unwrap_or_default(),
        )
    };
    assert_eq!(
        rows(0),
        (
            r#"[{"host.name":"ws-1","user.name":"alice"}]"#.into(),
            true,
            "esql".into()
        )
    );
    assert_eq!(
        rows(2),
        (
            r#"[{"_index":"logs-1","process.name":"cmd.exe","tags":["a"]},{"_index":"logs-2","process.name":"cmd.exe","host":{}}]"#.into(),
            false,
            "lucene".into()
        )
    );
    assert_eq!(
        rows(3),
        (
            r#"[{"_sequence":1,"_index":"logs-1","process.name":"cmd.exe"},{"_sequence":1,"_index":"logs-1","process.name":"whoami.exe"}]"#.into(),
            false,
            "eql".into()
        )
    );
    assert_eq!(
        rows(4),
        (
            r#"[{"_index":".internal.preview.alerts-security.alerts-soc","@timestamp":"2026-10-27T07:58:00.000Z","process.name":"powershell.exe","process.pid":4242}]"#.into(),
            false,
            "kuery".into()
        )
    );
    assert_eq!(
        outcomes[4].as_ref().unwrap().vendor_query_id.as_deref(),
        Some("p-1")
    );
    assert_eq!(rows(5).2, "kuery");
    // The data view's title is the index; seven hits, one row asked for.
    assert!(rows(6).1);
    let refusals: Vec<String> = [1, 7, 8]
        .iter()
        .map(|&at| match &outcomes[at] {
            Err(refused @ ConnectorError::Refused { .. }) => refused.text(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        refusals,
        [
            "Elastic refused the ES|QL query on replayed (HTTP 400): Unknown index [nope]",
            "Elastic did not answer the Lucene query on replayed with JSON: HTTP 504 with an HTML \
             page titled \"Gateway Timeout\": HTTP 504 Gateway Timeout is what a gateway or proxy \
             in front of the tenant answers when the tenant does not answer it in time, so the \
             url and port are not at fault when other requests to the same address succeed",
            "Kibana refused the KQL query on replayed: Expected AND but found ':'",
        ]
    );
}

/// `elastic/query`'s KQL query (`process.name: "powershell.exe"`) with the
/// preview alerts read answered `status` and `body`, as a Kibana whose preview
/// alerts index does not exist yet answers it (RC2-3).
fn kuery_with_preview_read_answered(status: u16, body: &str) -> Replayed {
    let mut cassette = support::cassette("elastic/query");
    let mut preview = cassette.interactions.drain(4..6).collect::<Vec<_>>();
    assert!(
        preview[1]
            .request
            .url
            .ends_with("/.preview.alerts-security.alerts-soc/_search")
    );
    preview[1].response.status = status;
    preview[1].response.headers = vec![("content-type".into(), "application/json".into())];
    preview[1].response.body = opentide_cassette::Body::Text(body.into());
    cassette.interactions = preview;
    Replayed::start_with(
        cassette,
        elastic::PLATFORM,
        SETUP,
        "ELASTIC_API_KEY",
        &elastic::http_settings(std::time::Duration::from_secs(30)),
    )
}

fn run_kuery(
    tenant: &Replayed,
) -> Result<opentide_connectors::connector::QueryOutcome, ConnectorError> {
    let inputs = fixture("elastic");
    let query = inputs.get("query").unwrap();
    let mut request = QueryRequest::new(
        r#"process.name: "powershell.exe""#,
        "",
        window(query.get("window").unwrap()),
    );
    request.language = "kuery".into();
    block_on(Elastic.run(tenant.cx(), &request, &setup_index())).unwrap()
}

/// RC2-3: the preview alerts index is created by the first alert a preview
/// raises, so a KQL query on a Kibana that never raised one reads an index
/// that is not there. That is no alerts: 0 rows, not a failed tenant.
#[test]
fn elastic_kuery_on_a_missing_preview_alerts_index_is_zero_rows() {
    let tenant = kuery_with_preview_read_answered(
        404,
        r#"{"error":{"root_cause":[{"type":"index_not_found_exception","reason":"no such index [.preview.alerts-security.alerts-soc]","resource.type":"index_or_alias","resource.id":".preview.alerts-security.alerts-soc","index_uuid":"_na_","index":".preview.alerts-security.alerts-soc"}],"type":"index_not_found_exception","reason":"no such index [.preview.alerts-security.alerts-soc]","resource.type":"index_or_alias","resource.id":".preview.alerts-security.alerts-soc","index_uuid":"_na_","index":".preview.alerts-security.alerts-soc"},"status":404}"#,
    );
    let outcome = run_kuery(&tenant).unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert!(outcome.rows.is_empty());
    assert!(!outcome.truncated);
    assert_eq!(outcome.language.as_deref(), Some("kuery"));
    assert_eq!(outcome.vendor_query_id.as_deref(), Some("p-1"));
}

/// Only a missing index is no alerts: any other 404 on that read, and a 404
/// that is not Elasticsearch's own answer, stay a refused query.
#[test]
fn elastic_kuery_keeps_every_other_preview_alerts_refusal() {
    for body in [
        r#"{"error":{"root_cause":[{"type":"resource_not_found_exception","reason":"no such thing"}],"type":"resource_not_found_exception","reason":"no such thing"},"status":404}"#,
        r#"{"message":"Not Found","statusCode":404}"#,
        // A missing index the read did not name.
        r#"{"error":{"root_cause":[{"type":"index_not_found_exception","reason":"no such index [logs-gone]","resource.id":"logs-gone","index":"logs-gone"}],"type":"index_not_found_exception","index":"logs-gone"},"status":404}"#,
        "<html>not found</html>",
    ] {
        let tenant = kuery_with_preview_read_answered(404, body);
        match run_kuery(&tenant) {
            Err(refused @ ConnectorError::Refused { .. }) => assert!(
                refused
                    .text()
                    .starts_with("Elastic refused the preview alerts query on replayed (HTTP 404)")
                    || refused.text().starts_with(
                        "Elastic did not answer the preview alerts query on replayed with JSON"
                    ),
                "{}",
                refused.text()
            ),
            other => panic!("{body}: {other:?}"),
        }
    }
}

#[test]
fn elastic_validate_checks_and_previews_each_rule() {
    let inputs = fixture("elastic");
    let now = timestamp(inputs.get("now").unwrap());
    let tenant = replay("elastic/validate");
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for rule in rules("validate") {
            outcomes.push(
                match Elastic
                    .validate_rule(tenant.cx(), &rule, &setup_index(), now)
                    .await
                {
                    Ok(warnings) => format!("ok {warnings:?}"),
                    Err(ElasticError::Rule(error)) => format!("rule: {error}"),
                    Err(other) => format!("{other:?}"),
                },
            );
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        outcomes,
        [
            r#"ok ["the rule matched no index yet"]"#,
            r#"ok ["ES|QL sources not onboarded yet: missing-*", "the rule matched no index yet"]"#,
            "rule: ES|QL parsing exception: line 1:20: mismatched input 'error'",
            "rule: Preview validation failed for rule 'Elastic rule 14': Expected AND but found ':'",
            r#"rule: Rule schema error on preview: {"statusCode": 400, "error": "Bad Request", "message": "[from]: bad"}"#,
            "rule: Field 'message' is not aggregatable in sources: logs-*",
        ]
    );
}

#[test]
fn elastic_advisories_name_the_codes_of_a_rule() {
    let rule = rules("validate").remove(1);
    let severity = rule.payload.get("severity").and_then(Json::as_str).unwrap();
    assert_eq!(
        elastic::advisories(&rule.block, severity, true, false).unwrap(),
        Vec::<String>::new()
    );
}

#[test]
fn elastic_query_runs_through_the_framework_traits_with_the_tenant_index() {
    use opentide_connectors::Platform as _;
    let inputs = fixture("elastic");
    let query = inputs.get("query").unwrap();
    let window = window(query.get("window").unwrap());
    let tenant = replay_query();
    assert_eq!(tenant.tenant.list("index"), setup_index().as_slice());
    let runner = Elastic.query_runner().unwrap();
    assert!(Elastic.live_validator().is_some());
    // The deployer takes the rule's block in its body.
    assert!(Elastic.deployer().is_some());
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for item in items(query.get("queries").unwrap()) {
            let mut request = QueryRequest::new(text(item.get("text").unwrap()), "", window);
            request.limit = match item.get("limit") {
                Some(Json::Int(limit)) => usize::try_from(*limit).unwrap(),
                _ => 100,
            };
            request.language = item
                .get("language")
                .map(|l| text(l).to_owned())
                .unwrap_or_default();
            request.index = item
                .get("index")
                .map(|index| items(index).iter().map(|i| text(i).to_owned()).collect())
                .unwrap_or_default();
            request.data_view = item.get("data_view").map(|v| text(v).to_owned());
            outcomes.push(runner.run(tenant.cx(), &request).await);
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        outcomes[0].as_ref().unwrap().language.as_deref(),
        Some("esql")
    );
    assert!(matches!(outcomes[1], Err(ConnectorError::Refused { .. })));
}

/// `{"payload", "block"}`: the body `opentide deploy` and `deploy_plan` send.
fn full_body(rule: &ElasticRule) -> Vec<u8> {
    let mut body = opentide_compile::json::Object::new();
    body.insert("payload".into(), rule.payload.clone());
    body.insert("block".into(), rule.block.clone());
    serde_json::to_vec(&Json::Object(body)).unwrap()
}

fn request_of(rule: &ElasticRule) -> DeployRequest {
    match rule.strategy {
        Strategy::Deletion => DeployRequest::delete(rule.rule_id.clone()),
        Strategy::Disablement => {
            DeployRequest::new(rule.rule_id.clone(), Operation::Disable, full_body(rule))
        }
        Strategy::Active => {
            DeployRequest::new(rule.rule_id.clone(), Operation::Update, full_body(rule))
        }
    }
}

/// The platform's `Deployer` sends what the Python deployer sent, the
/// tenant's `index` the checks' fallback; each outcome names what was done,
/// each failure its event's code, and the refused key fails the tenant.
#[test]
fn elastic_deploys_through_the_platform_with_the_documented_requests() {
    let tenant = replay("elastic/deploy");
    let seen = block_on(async {
        let mut seen = Vec::new();
        for rule in rules("deploy") {
            let id = &rule.rule_id[34..];
            match Elastic.deploy(tenant.cx(), &request_of(&rule)).await {
                Ok(done) => {
                    assert_eq!(
                        done.remote_id.is_none(),
                        rule.strategy == Strategy::Deletion
                    );
                    let warnings: Vec<&str> =
                        done.warnings.iter().map(|w| w.code.as_str()).collect();
                    assert_eq!(
                        done.events[0].fields,
                        [("rule_id".to_owned(), rule.rule_id.clone())]
                    );
                    seen.push(format!("{id} {} {warnings:?}", done.events[0].name));
                }
                Err(error) if error.scope == DeployScope::Rule => {
                    seen.push(format!("{id} rule {}", error.failure.code));
                }
                Err(error) => {
                    assert!(error.connector.is_none(), "{error:?}");
                    seen.push(format!("{id} tenant {}", error.failure.code));
                    break;
                }
            }
        }
        seen
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        seen,
        [
            "01 elastic_rule_created []",
            "02 elastic_rule_updated []",
            "03 elastic_rule_recreated []",
            "04 rule refusing_to_modify_prebuilt_rule",
            "05 rule_gone []",
            "06 elastic_rule_created []",
            "07 elastic_rule_created []",
            "08 elastic_rule_created []",
            "09 rule elasticsearch_checks_failed",
            "0a tenant authentication_failed",
        ]
    );
}

/// A bare Kibana rule deploys without the checks, which read the block, and
/// says so with an unraised warning; a Disable writes the rule disabled.
#[test]
fn a_bare_payload_skips_the_checks_and_says_so() {
    use wiremock::matchers::{method, path};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("{}"))
            .mount(&server)
            .await;
    });
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let rule = &rules("deploy")[0];
    let request = DeployRequest::new(
        rule.rule_id.clone(),
        Operation::Disable,
        serde_json::to_vec(&rule.payload).unwrap(),
    );
    let done = runtime.block_on(Elastic.deploy(cx, &request)).unwrap();
    assert_eq!(done.warnings.len(), 1);
    assert_eq!(done.warnings[0].code, elastic::CHECKS_SKIPPED);
    assert!(!done.warnings[0].raised);
    assert_eq!(done.events[0].name, "elastic_rule_created");
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let paths: Vec<&str> = requests.iter().map(|r| r.url.path()).collect();
    assert_eq!(
        paths, ["/api/detection_engine/rules"; 2],
        "no Elasticsearch check"
    );
    // The rule, as compiled, written disabled.
    let sent: Json = serde_json::from_slice(&requests[1].body).unwrap();
    let mut expected = rule.payload.as_object().unwrap().clone();
    expected.insert("enabled".into(), Json::Bool(false));
    assert_eq!(sent, Json::Object(expected));
}

/// A delete of a rule the tenant does not hold is gone already (`RULE_GONE`,
/// which the sender skips, "already gone from the tenant"), but only when
/// the `404` is Kibana's own "rule not found": any other `404` (a space that
/// does not exist, a proxy page, an empty answer) is the route's, and fails
/// the rule.
#[test]
fn a_delete_is_gone_only_for_kibanas_rule_not_found() {
    use wiremock::matchers::{method, path};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let cancel = tokio_util::sync::CancellationToken::new();
    let delete = |status: u16, body: &str| {
        let server = runtime.block_on(wiremock::MockServer::start());
        runtime.block_on(
            wiremock::Mock::given(method("DELETE"))
                .and(path("/api/detection_engine/rules"))
                .respond_with(wiremock::ResponseTemplate::new(status).set_body_string(body))
                .mount(&server),
        );
        let (tenant, http) = stand_tenant(&server.uri());
        let cx = opentide_connectors::connector::TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = DeployRequest::new("rule-1".to_owned(), Operation::Delete, Vec::new());
        runtime.block_on(Elastic.deploy(cx, &request))
    };
    let done = delete(
        404,
        r#"{"message":"rule_id: \"rule-1\" not found","status_code":404}"#,
    )
    .unwrap();
    assert!(done.gone());
    assert!(!done.unchanged());
    assert_eq!(done.remote_id, None);
    assert!(!delete(200, "{}").unwrap().gone());
    for body in [
        r#"{"statusCode":404,"error":"Not Found","message":"Not Found"}"#,
        "<html>no such page</html>",
        "",
    ] {
        assert!(
            delete(404, body).is_err(),
            "a route 404 ({body:?}) is an error"
        );
    }
}

/// A tenant on `server` (Kibana and Elasticsearch both), `index` `logs-*`.
fn stand_tenant(server: &str) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
    stand_tenant_at(server, server)
}

/// A tenant whose Kibana is `kibana` and Elasticsearch `elasticsearch`,
/// `index` `logs-*`.
fn stand_tenant_at(
    kibana: &str,
    elasticsearch: &str,
) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{kibana}\"\nelasticsearch_url = \"{elasticsearch}\"\nindex = [\"logs-*\"]\n"
    ))
    .unwrap();
    let env = opentide_connectors::Environment::default();
    let settings = elastic::http_settings(std::time::Duration::from_secs(30));
    let tenant = opentide_connectors::Tenant::from_setup(
        elastic::PLATFORM,
        "lab",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &settings,
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http)
}

/// `request` deployed to a stand-in that `mount` sets up, cancelled first
/// when `cancelled`: the outcome and the paths requested.
fn deploy_to_stand(
    mount: impl FnOnce(&wiremock::MockServer, &tokio::runtime::Runtime),
    request: &DeployRequest,
    cancelled: bool,
) -> (
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
    Vec<String>,
) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    mount(&server, &runtime);
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    if cancelled {
        cancel.cancel();
    }
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let outcome = runtime.block_on(Elastic.deploy(cx, request));
    let requests = runtime.block_on(server.received_requests()).unwrap();
    (
        outcome,
        requests
            .iter()
            .map(|r| format!("{} {}", r.method, r.url.path()))
            .collect(),
    )
}

/// A rule on `logs-*` whose timestamp override the mappings lack, and its
/// full body.
fn overridden_rule(rule_type: &str) -> (String, Vec<u8>) {
    let rule_id = "11111111-1111-4111-8111-111111111111".to_owned();
    let body = serde_json::json!({
        "payload": {"rule_id": rule_id, "name": "Overridden", "type": rule_type,
                    "query": "process.name: cmd.exe", "index": ["logs-*"]},
        "block": {"type": rule_type, "index": ["logs-*"], "overrides": {"timestamp": "event.ingested"}},
    });
    (rule_id, serde_json::to_vec(&body).unwrap())
}

fn mount_kibana(
    server: &wiremock::MockServer,
    runtime: &tokio::runtime::Runtime,
    remote: Option<serde_json::Value>,
    create: u16,
) {
    use wiremock::matchers::{method, path, path_regex};
    runtime.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(server)
            .await;
        let found = match remote {
            Some(remote) => wiremock::ResponseTemplate::new(200).set_body_json(remote),
            None => wiremock::ResponseTemplate::new(404),
        };
        wiremock::Mock::given(method("GET"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(found)
            .mount(server)
            .await;
        wiremock::Mock::given(method("DELETE"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("{}"))
            .mount(server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(
                wiremock::ResponseTemplate::new(create)
                    .set_body_json(serde_json::json!({"message": "storage down"})),
            )
            .mount(server)
            .await;
    });
}

/// #3600: a key the block omits that someone set in Kibana (`max_signals`)
/// is returned to Kibana's default by the replace, so the rule is written;
/// held at the default, with the `ecs` Kibana adds to a required field, it is
/// not.
#[test]
fn a_rule_with_an_omitted_key_set_by_hand_is_written_and_one_at_its_default_is_not() {
    let rule_id = "22222222-2222-4222-8222-222222222222";
    let body = serde_json::to_vec(&serde_json::json!({
        "payload": {"rule_id": rule_id, "name": "Plain", "type": "query",
                    "query": "process.name: cmd.exe", "index": ["logs-*"],
                    "required_fields": [{"name": "process.name", "type": "keyword"}]},
        "block": {"type": "query", "index": ["logs-*"]},
    }))
    .unwrap();
    let request = DeployRequest::new(rule_id.to_owned(), Operation::Update, body);
    let held = |max_signals: u64| {
        serde_json::json!({
            "id": "k1", "rule_id": rule_id, "name": "Plain", "type": "query",
            "query": "process.name: cmd.exe", "index": ["logs-*"], "enabled": true,
            "revision": 2, "max_signals": max_signals, "interval": "5m", "from": "now-6m",
            "to": "now", "tags": [], "references": [], "actions": [], "exceptions_list": [],
            // Kibana adds `ecs` to each required field.
            "required_fields": [{"name": "process.name", "type": "keyword", "ecs": true}],
        })
    };
    let deploy_held = |held: serde_json::Value| {
        deploy_to_stand(
            |server, runtime| {
                mount_kibana(server, runtime, Some(held), 200);
                runtime.block_on(
                    wiremock::Mock::given(wiremock::matchers::method("PUT"))
                        .and(wiremock::matchers::path("/api/detection_engine/rules"))
                        .respond_with(
                            wiremock::ResponseTemplate::new(200)
                                .set_body_json(serde_json::json!({})),
                        )
                        .mount(server),
                );
            },
            &request,
            false,
        )
        .1
    };
    let put = "PUT /api/detection_engine/rules".to_owned();
    assert!(deploy_held(held(500)).contains(&put));
    assert!(!deploy_held(held(100)).contains(&put));
}

/// A 200 from `_field_caps` whose body is not JSON (a proxy's page) fails
/// the deploy instead of reading as "no fields", and nothing is written to
/// Kibana (#1936).
#[test]
fn a_field_caps_answer_that_is_not_json_is_refused() {
    use wiremock::matchers::{method, path_regex};
    let (rule_id, body) = overridden_rule("query");
    let request = DeployRequest::new(rule_id, Operation::Update, body);
    let (outcome, asked) = deploy_to_stand(
        |server, runtime| {
            runtime.block_on(
                wiremock::Mock::given(method("GET"))
                    .and(path_regex("/_field_caps$"))
                    .respond_with(
                        wiremock::ResponseTemplate::new(200)
                            .set_body_string("<html>Sign in — é😀</html>"),
                    )
                    .mount(server),
            );
        },
        &request,
        false,
    );
    let error = outcome.unwrap_err();
    assert!(
        error
            .failure
            .message
            .contains("Elastic answered _field_caps on lab with a body that is not JSON"),
        "{error:?}"
    );
    assert!(
        asked.iter().all(|line| line.ends_with("/_field_caps")),
        "{asked:?}"
    );
}

/// A create Kibana refuses fails the rule with its code and status, the
/// checks' warning kept in `partial`; a Create does what an Update does.
#[test]
fn a_refused_create_keeps_its_status_and_the_checks_warning() {
    let (rule_id, body) = overridden_rule("query");
    let request = DeployRequest::new(rule_id, Operation::Create, body);
    let (outcome, _) = deploy_to_stand(
        |server, runtime| mount_kibana(server, runtime, None, 500),
        &request,
        false,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "create_elastic_rule_failed");
    assert_eq!(error.failure.status, Some(500));
    assert_eq!(error.failure.message, "storage down");
    let partial = error.partial.unwrap();
    assert_eq!(partial.remote_id, None);
    let codes: Vec<&str> = partial.warnings.iter().map(|w| w.code.as_str()).collect();
    assert_eq!(codes, [elastic::CHECK_WARNING]);
    assert!(partial.warnings[0].message.contains("event.ingested"));
    assert!(partial.events.is_empty());
}

/// A rule whose type changed is deleted, then created again; when the create
/// fails, `partial` says the rule was deleted.
#[test]
fn a_type_change_that_fails_to_create_says_the_rule_was_deleted() {
    let (rule_id, body) = overridden_rule("query");
    let request = DeployRequest::new(rule_id.clone(), Operation::Update, body);
    let (outcome, paths) = deploy_to_stand(
        |server, runtime| {
            mount_kibana(
                server,
                runtime,
                Some(serde_json::json!({"rule_id": rule_id, "type": "eql"})),
                500,
            );
        },
        &request,
        false,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.failure.code, "recreate_elastic_rule_failed");
    let partial = error.partial.unwrap();
    assert_eq!(partial.events.len(), 1);
    assert_eq!(partial.events[0].name, "elastic_rule_deleted");
    assert!(
        paths.contains(&"DELETE /api/detection_engine/rules".to_owned()),
        "{paths:?}"
    );
}

/// A body whose Kibana rule names another `rule_id`, or none, or whose block
/// is not a block, fails the rule before anything is sent.
#[test]
fn a_body_that_does_not_fit_the_request_is_refused_before_anything_is_sent() {
    let (rule_id, _) = overridden_rule("query");
    for body in [
        serde_json::json!({"payload": {"rule_id": "another", "type": "query"}, "block": {}}),
        serde_json::json!({"payload": {"type": "query"}}),
        serde_json::json!({"payload": {"rule_id": rule_id, "type": "query"}, "block": "x"}),
        serde_json::json!({"block": {"type": "query"}}),
        serde_json::json!({}),
    ] {
        let request = DeployRequest::new(
            rule_id.clone(),
            Operation::Update,
            serde_json::to_vec(&body).unwrap(),
        );
        let (outcome, paths) = deploy_to_stand(|_, _| {}, &request, false);
        let error = outcome.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{body}");
        assert_eq!(error.failure.code, "tenant_refused", "{body}");
        assert!(paths.is_empty(), "{body}: {paths:?}");
    }
}

/// An interrupted deploy fails the tenant, its connector error kept.
#[test]
fn an_interrupted_deploy_fails_the_tenant() {
    let (rule_id, body) = overridden_rule("query");
    let request = DeployRequest::new(rule_id, Operation::Update, body);
    let (outcome, _) = deploy_to_stand(
        |server, runtime| mount_kibana(server, runtime, None, 200),
        &request,
        true,
    );
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert!(error.is_interrupted(), "{error:?}");
}

/// A Kibana stand-in that answers its first request (the rule lookup) 404,
/// then refuses every connection: its listener is closed before it answers,
/// and its port stays held until the [`held_port::Held`] drops.
fn kibana_gone_after_the_lookup() -> (String, held_port::Held) {
    use std::io::{Read as _, Write as _};
    let (listener, held) = held_port::listener();
    let address = format!("http://{}", listener.local_addr().unwrap());
    std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let mut request = Vec::new();
        let mut byte = [0_u8; 1];
        while !request.ends_with(b"\r\n\r\n") && stream.read(&mut byte).unwrap() == 1 {
            request.push(byte[0]);
        }
        drop(listener);
        stream
            .write_all(
                b"HTTP/1.1 404 Not Found\r\nContent-Type: application/json\r\n\
                  Content-Length: 2\r\nConnection: close\r\n\r\n{}",
            )
            .unwrap();
    });
    (address, held)
}

/// Elasticsearch on a stand-in answering the checks' `_field_caps`.
fn elasticsearch(runtime: &tokio::runtime::Runtime) -> wiremock::MockServer {
    use wiremock::matchers::{method, path_regex};
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/_field_caps$"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_json(serde_json::json!({"indices": ["logs-1"], "fields": {}})),
            )
            .mount(&server),
    );
    server
}

/// `operation` deployed to a tenant whose Kibana is `kibana` and whose
/// Elasticsearch is a stand-in: the outcome, and the paths Elasticsearch
/// was asked.
fn deploy_with_kibana_at(
    runtime: &tokio::runtime::Runtime,
    kibana: &str,
    operation: Operation,
) -> (
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
    Vec<String>,
) {
    let es = elasticsearch(runtime);
    let (tenant, http) = stand_tenant_at(kibana, &es.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (rule_id, body) = overridden_rule("query");
    let request = DeployRequest::new(rule_id, operation, body);
    let outcome = runtime.block_on(Elastic.deploy(cx, &request));
    let asked = runtime
        .block_on(es.received_requests())
        .unwrap()
        .iter()
        .map(|r| r.url.path().to_owned())
        .collect();
    (outcome, asked)
}

/// A Kibana whose connection fails fails the tenant, not the rule (#1658,
/// E7): on the lookup of an update, on the create after a lookup that
/// answered 404, and on a delete. Its other rules would only wait on the
/// same retries. The Elasticsearch checks, on a reachable cluster, ran
/// first (a delete runs none).
#[test]
fn an_unreachable_kibana_fails_the_tenant_on_every_operation() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    // Port 1 on the loopback: nothing listens there.
    let closed = "http://127.0.0.1:1".to_owned();
    let (gone, _held) = kibana_gone_after_the_lookup();
    for (operation, kibana, checked) in [
        (Operation::Update, closed.clone(), true),
        (Operation::Create, gone.clone(), true),
        (Operation::Delete, closed.clone(), false),
    ] {
        let (outcome, asked) = deploy_with_kibana_at(&runtime, &kibana, operation);
        let error = outcome.unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{operation:?}: {error:?}");
        assert_eq!(error.failure.code, "tenant_unreachable", "{operation:?}");
        assert!(
            error
                .failure
                .message
                .starts_with(&format!("Cannot reach elastic tenant 'lab' at {kibana}")),
            "{operation:?}: {}",
            error.failure.message
        );
        assert_eq!(
            asked.iter().any(|path| path.ends_with("/_field_caps")),
            checked,
            "{operation:?}: {asked:?}"
        );
    }
}

/// A gateway's 503 in front of Kibana (Kibana down behind a proxy or
/// Elastic Cloud's front end) on the rule lookup or a delete fails the
/// tenant, once the client's retries ran out (#1658, E7).
#[test]
fn a_gateway_in_front_of_kibana_fails_the_tenant() {
    use wiremock::matchers::{method, path};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    for operation in [Operation::Update, Operation::Delete] {
        let kibana = runtime.block_on(wiremock::MockServer::start());
        runtime.block_on(
            wiremock::Mock::given(method(if operation == Operation::Delete {
                "DELETE"
            } else {
                "GET"
            }))
            .and(path("/api/detection_engine/rules"))
            .respond_with(
                wiremock::ResponseTemplate::new(503)
                    .set_body_string("<html><title>503 Service Unavailable</title></html>"),
            )
            // The request and the client's three retries, then the tenant fails.
            .expect(4)
            .mount(&kibana),
        );
        let (outcome, _) = deploy_with_kibana_at(&runtime, &kibana.uri(), operation);
        let error = outcome.unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{operation:?}: {error:?}");
        assert_eq!(error.failure.code, "tenant_gateway", "{operation:?}");
        assert!(
            error
                .failure
                .message
                .starts_with("Kibana of elastic tenant 'lab' answered "),
            "{}",
            error.failure.message
        );
        assert!(
            error.failure.message.contains("HTTP 503"),
            "{}",
            error.failure.message
        );
        // Nothing was created or written.
        let methods: Vec<String> = runtime
            .block_on(kibana.received_requests())
            .unwrap()
            .iter()
            .map(|r| r.method.to_string())
            .collect();
        assert!(
            !methods.iter().any(|m| m == "POST" || m == "PUT"),
            "{methods:?}"
        );
        runtime.block_on(kibana.verify());
    }
}

/// A gateway's 503 that clears within the client's retries is no failure:
/// the lookup's retry finds no rule, and the rule is created (#1658, E7).
#[test]
fn a_gateway_503_that_clears_on_a_retry_deploys_the_rule() {
    use wiremock::matchers::{method, path};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let kibana = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(wiremock::ResponseTemplate::new(503))
            .up_to_n_times(1)
            .expect(1)
            .mount(&kibana)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(wiremock::ResponseTemplate::new(404))
            .expect(1)
            .mount(&kibana)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/detection_engine/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("{}"))
            .expect(1)
            .mount(&kibana)
            .await;
    });
    let (outcome, _) = deploy_with_kibana_at(&runtime, &kibana.uri(), Operation::Update);
    let done = outcome.unwrap();
    assert_eq!(done.events[0].name, "elastic_rule_created");
    runtime.block_on(kibana.verify());
}

/// #2602: an `--index` of `..` (or one that climbs with `\`) would send the
/// search, with the tenant's key, to `/_search` on every index or to another
/// path; the request is refused before anything is sent.
#[test]
fn an_index_that_climbs_out_of_its_segment_sends_nothing() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let inputs = fixture("elastic");
    let window = window(inputs.get("query").unwrap().get("window").unwrap());
    for index in ["..", "..\\_security\\user"] {
        let mut request = QueryRequest::new("process where true", "eql", window);
        request.index = vec![index.to_owned()];
        let outcome = runtime.block_on(Elastic.run(cx, &request, &[]));
        assert!(outcome.is_err(), "{index}: {outcome:?}");
    }
    let sent = runtime.block_on(server.received_requests()).unwrap();
    let paths: Vec<String> = sent.iter().map(|r| r.url.path().to_owned()).collect();
    // `\` is escaped (one segment, `..%5C_security%5Cuser`); `..` is refused.
    assert!(
        paths
            .iter()
            .all(|path| path == "/..%5C_security%5Cuser/_eql/search"),
        "{paths:?}"
    );
}

/// A rule on the data view `a/b?c#d` deployed to a stand-in whose setup ends
/// with `extra` and that answers every call 404: the calls it was sent, as
/// method, path and query.
fn deployed_with_view(extra: &str) -> Vec<(String, String, Option<String>)> {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(wiremock::ResponseTemplate::new(404))
            .mount(&server),
    );
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{0}\"\nelasticsearch_url = \"{0}\"\nindex = [\"logs-*\"]\n{extra}",
        server.uri()
    ))
    .unwrap();
    let env = opentide_connectors::Environment::default();
    let tenant = opentide_connectors::Tenant::from_setup(
        elastic::PLATFORM,
        "lab",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &elastic::http_settings(std::time::Duration::from_secs(30)),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let rule_id = "11111111-1111-4111-8111-111111111111";
    let body = serde_json::json!({
        "payload": {"rule_id": rule_id, "name": "On a view", "type": "query",
                    "query": "process.name: cmd.exe", "data_view_id": "a/b?c#d"},
        "block": {"type": "query", "data_view_id": "a/b?c#d"},
    });
    let request = DeployRequest::new(
        rule_id.to_owned(),
        Operation::Update,
        serde_json::to_vec(&body).unwrap(),
    );
    let _outcome = runtime.block_on(Elastic.deploy(cx, &request));
    runtime
        .block_on(server.received_requests())
        .unwrap()
        .into_iter()
        .map(|request| {
            (
                request.method.to_string(),
                request.url.path().to_owned(),
                request.url.query().map(str::to_owned),
            )
        })
        .collect()
}

#[test]
fn a_data_view_id_is_one_segment_of_the_path_it_is_asked_for_by() {
    // #2662: the rule's `data_view_id` was written into the path as it was,
    // so `a/b?c#d` asked for `data_view/a/b`, with a query.
    let asked = deployed_with_view("");
    let view = (
        "GET".to_owned(),
        "/api/data_views/data_view/a%2Fb%3Fc%23d".to_owned(),
        None,
    );
    assert!(asked.contains(&view), "{asked:?}");
}

#[test]
fn a_kibana_space_is_one_segment_of_the_path_it_is_asked_for_by() {
    // #2662: `/s/<space>` wrote the space as it was, so `a/b?c#d` asked for
    // `/s/a/b`, with a query, for every Kibana call.
    let asked = deployed_with_view("space = \"a/b?c#d\"\n");
    let view = (
        "GET".to_owned(),
        "/s/a%2Fb%3Fc%23d/api/data_views/data_view/a%2Fb%3Fc%23d".to_owned(),
        None,
    );
    assert!(asked.contains(&view), "{asked:?}");
}

/// What a live check came to, and each request it sent as `(path, body)`.
type LiveChecked = (
    Result<Vec<String>, ElasticError>,
    Vec<(String, serde_json::Value)>,
);

/// `block` live-checked (`validate query --live`) against an Elasticsearch
/// stand-in that answers every `_validate/query` with `answer`: the outcome,
/// and each request it was sent as `(path, body)`.
fn live_checked(block: &serde_json::Value, answer: wiremock::ResponseTemplate) -> LiveChecked {
    use wiremock::matchers::{method, path_regex};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path_regex("/_validate/query$"))
            .respond_with(answer)
            .mount(&server),
    );
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let block: Json = serde_json::from_value(block.clone()).unwrap();
    let outcome = runtime.block_on(Elastic.live_checks(cx, &block, &Json::Null, &setup_index()));
    let sent = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|r| (r.url.path().to_owned(), r.body_json().unwrap()))
        .collect();
    (outcome, sent)
}

/// What Elasticsearch answers `_validate/query?explain=true` for a query it
/// refuses (8.19 and 9.5): a 200 with `valid: false` and the reason.
fn invalid_query() -> wiremock::ResponseTemplate {
    wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
        "_shards": {"total": 1, "successful": 1, "skipped": 0, "failed": 0},
        "valid": false,
        "explanations": [{
            "index": "logs-1",
            "valid": false,
            "error": "org.elasticsearch.index.query.QueryShardException: Failed to parse query [process.name:(]\n\tat org.elasticsearch.index.query.QueryStringQueryBuilder.doToQuery"
        }]
    }))
}

fn valid_query(shards: u32) -> wiremock::ResponseTemplate {
    wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
        "_shards": {"total": shards, "successful": shards, "skipped": 0, "failed": 0},
        "valid": true,
        "explanations": []
    }))
}

/// #4011: Kibana's preview raises no error for `process.name:(`, so the live
/// check asks Elasticsearch to parse a rule's Lucene query as the
/// `query_string` Kibana sends it as, on the rule's sources, and fails the
/// rule with Elasticsearch's reason (its first line, not the stack trace).
#[test]
fn a_lucene_query_elasticsearch_refuses_fails_the_live_check() {
    let block = serde_json::json!({
        "type": "query", "language": "lucene", "query": "process.name:(", "index": ["logs-*"]
    });
    let (outcome, sent) = live_checked(&block, invalid_query());
    let Err(ElasticError::Rule(error)) = outcome else {
        panic!("{outcome:?}")
    };
    assert_eq!(
        error,
        "Lucene query is not valid for sources logs-*: \
         org.elasticsearch.index.query.QueryShardException: Failed to parse query [process.name:(]"
    );
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].0, "/logs-*/_validate/query");
    assert_eq!(
        sent[0].1["query"]["query_string"]["query"],
        serde_json::json!("process.name:(")
    );
}

/// A Lucene query Elasticsearch parses passes; sources with no index yet
/// leave the syntax unchecked, which is a warning; a refused key fails the
/// tenant, not the rule.
#[test]
fn a_lucene_query_elasticsearch_parses_passes_the_live_check() {
    let block = serde_json::json!({
        "type": "threshold", "language": "lucene", "query": "process.name:cmd.exe",
        "index": ["logs-*"], "threshold": {"field": [], "value": 5}
    });
    let (outcome, sent) = live_checked(&block, valid_query(2));
    assert_eq!(outcome.unwrap(), Vec::<String>::new());
    assert_eq!(sent.len(), 1);
    let (outcome, _) = live_checked(&block, valid_query(0));
    assert_eq!(
        outcome.unwrap(),
        ["Lucene query syntax not checked: sources not onboarded yet: logs-*"]
    );
    for status in [401, 403] {
        let (outcome, _) = live_checked(&block, wiremock::ResponseTemplate::new(status));
        assert!(
            matches!(outcome, Err(ElasticError::Tenant(ref error))
                if error.contains(&format!("HTTP {status}"))),
            "{status}: {outcome:?}"
        );
    }
}

/// An indicator match rule's indicator query is checked on the indicator
/// index, whatever language the event query is in.
#[test]
fn a_lucene_indicator_query_is_checked_on_the_indicator_index() {
    let block = serde_json::json!({
        "type": "threat_match", "query": "process.name: cmd.exe", "index": ["logs-*"],
        "threat": {"query": "threat.indicator.type:(", "language": "lucene", "index": ["ti-*"],
                   "mapping": []}
    });
    let (outcome, sent) = live_checked(&block, invalid_query());
    let Err(ElasticError::Rule(error)) = outcome else {
        panic!("{outcome:?}")
    };
    assert!(
        error.starts_with("Threat indicator Lucene query is not valid for sources ti-*: "),
        "{error}"
    );
    assert_eq!(
        sent.iter()
            .map(|(path, _)| path.as_str())
            .collect::<Vec<_>>(),
        ["/ti-*/_validate/query"]
    );
}

/// Only a Lucene query is sent to `_validate/query`: Kibana's preview parses
/// KQL, EQL and ES|QL, and a deploy's checks never send it.
#[test]
fn no_other_query_is_sent_to_validate_query() {
    for block in [
        serde_json::json!({"type": "query", "query": "process.name: (", "index": ["logs-*"]}),
        serde_json::json!({"type": "query", "language": "kuery", "query": "process.name: (",
                           "index": ["logs-*"]}),
        serde_json::json!({"type": "eql", "query": "process where (", "index": ["logs-*"]}),
        serde_json::json!({"type": "query", "language": "lucene", "query": "", "index": ["logs-*"]}),
    ] {
        let (outcome, sent) = live_checked(&block, invalid_query());
        assert_eq!(outcome.unwrap(), Vec::<String>::new(), "{block}");
        assert_eq!(sent, Vec::new(), "{block}");
    }
}

/// The query of the filter an entry `custom.created is a` compiles to.
fn excluded() -> serde_json::Value {
    serde_json::json!({"bool": {"should": [{"bool": {"filter": [{"term": {"custom.created": {
        "value": "a", "case_insensitive": true
    }}}]}}], "minimum_should_match": 1}})
}

/// A compiled body with a filter of its block and the exclusion filter.
fn excluding() -> serde_json::Value {
    serde_json::json!({"filters": [
        {"meta": {"negate": false}, "query": {"exists": {"field": "process.name"}}},
        {"meta": {"alias": "opentide exclusions", "disabled": false, "negate": true,
                  "type": "custom"}, "query": excluded()}
    ]})
}

/// The checks of `block` with the compiled body `payload`, against a stand-in
/// that answers `_validate/query` with `answer`: the outcome, and each request
/// as `(path and query, body)`.
fn exclusions_checked(
    block: &serde_json::Value,
    payload: &serde_json::Value,
    index: &[String],
    answer: wiremock::ResponseTemplate,
) -> LiveChecked {
    use wiremock::matchers::{method, path_regex};
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    runtime.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path_regex("/_validate/query$"))
            .respond_with(answer)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path_regex("/api/data_views/data_view/"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"data_view": {"title": "view-a-*,other:view-b-*"}}),
            ))
            .mount(&server)
            .await;
    });
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let block: Json = serde_json::from_value(block.clone()).unwrap();
    let payload: Json = serde_json::from_value(payload.clone()).unwrap();
    let outcome = runtime.block_on(Elastic.checks(cx, &block, &payload, index));
    let sent = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .filter(|r| r.method.as_str() == "POST")
        .map(|r| {
            let path = format!("{}?{}", r.url.path(), r.url.query().unwrap_or_default());
            (path, r.body_json().unwrap())
        })
        .collect();
    (outcome, sent)
}

/// What a 200 of `_validate/query?explain=true&all_shards=true` answers
/// (9.5.6): `failed` shards that did not answer, and each index with its
/// error, if it refuses the query.
fn validated(failed: u32, indices: &[(&str, Option<&str>)]) -> wiremock::ResponseTemplate {
    let explanations: Vec<serde_json::Value> = indices
        .iter()
        .map(|(index, error)| {
            let mut explanation =
                serde_json::json!({"index": index, "shard": 0, "valid": error.is_none()});
            if let Some(error) = error {
                explanation["error"] = serde_json::json!(error);
            }
            explanation
        })
        .collect();
    let total = indices.len() as u64 + u64::from(failed);
    wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({
        "_shards": {"total": total, "successful": indices.len(), "failed": failed},
        "valid": indices.iter().all(|(_, error)| error.is_none()),
        "explanations": explanations
    }))
}

const ON_A_DATE: &str = "org.elasticsearch.index.query.QueryShardException: [custom.created] field \
    which is of type [date], does not support case insensitive term queries";

const WHAT_TO_DO: &str = "On a field that isn't a keyword, `is` takes a value of the field's type \
    (a number or boolean without quotes, an IPv4 address, a date without a time), and contains, \
    starts_with and ends_with need a keyword field.";

fn query_rule() -> serde_json::Value {
    serde_json::json!({"type": "query", "query": "process.name: cmd.exe"})
}

/// #5725: the exclusion filter's query is run by Elasticsearch on every shard
/// of the rule's sources; one index that refuses it fails the rule, since the
/// rule would find nothing there.
#[test]
fn exclusions_one_index_cannot_run_fail_the_rule() {
    let answer = validated(0, &[("kw", None), ("dt", Some(ON_A_DATE))]);
    let (outcome, sent) = exclusions_checked(&query_rule(), &excluding(), &setup_index(), answer);
    let Err(ElasticError::Rule(error)) = outcome else {
        panic!("{outcome:?}")
    };
    assert_eq!(
        error,
        format!(
            "Elasticsearch cannot run the rule's exclusions on index dt: [custom.created] field \
             which is of type [date], does not support case insensitive term queries. {WHAT_TO_DO}"
        )
    );
    assert_eq!(
        sent,
        [(
            "/logs-*,winlogbeat-*/_validate/query?explain=true&ignore_unavailable=true\
             &allow_no_indices=true&all_shards=true"
                .to_owned(),
            serde_json::json!({"query": excluded()})
        )]
    );
}

/// Each refusing index is named once, the first three of them.
#[test]
fn the_indices_that_refuse_exclusions_are_named() {
    for (indices, named) in [
        (vec!["a", "a"], " on index a"),
        (vec!["a", "b"], " on indices a, b"),
        (vec!["a", "b", "c"], " on indices a, b, c"),
        (vec!["a", "b", "c", "d"], " on indices a, b, c and 1 more"),
        (vec![], ""),
    ] {
        let refused: Vec<(&str, Option<&str>)> =
            indices.iter().map(|index| (*index, Some("no."))).collect();
        let answer = if refused.is_empty() {
            wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({"valid": false}))
        } else {
            validated(0, &refused)
        };
        let (outcome, _) = exclusions_checked(&query_rule(), &excluding(), &setup_index(), answer);
        let Err(ElasticError::Rule(error)) = outcome else {
            panic!("{outcome:?}")
        };
        let reason = if indices.is_empty() {
            "it refused the filter"
        } else {
            "no"
        };
        assert_eq!(
            error,
            format!(
                "Elasticsearch cannot run the rule's exclusions{named}: {reason}. {WHAT_TO_DO}"
            )
        );
    }
}

/// An answer without an error of a shard keeps the answer's own, and only a
/// Java class name is cut from it.
#[test]
fn the_reason_of_a_refused_exclusion_keeps_what_is_not_a_class_name() {
    for (error, reason) in [
        ("x.y.FooError: bad\n\tat x", "x.y.FooError: bad"),
        ("x.y.FooException: bad\n\tat x", "bad"),
        ("a FooException: bad", "a FooException: bad"),
        ("FooException: bad", "FooException: bad"),
        ("a.b: bad", "a.b: bad"),
    ] {
        let answer = wiremock::ResponseTemplate::new(200)
            .set_body_json(serde_json::json!({"valid": false, "error": error}));
        let (outcome, _) = exclusions_checked(&query_rule(), &excluding(), &setup_index(), answer);
        let Err(ElasticError::Rule(said)) = outcome else {
            panic!("{outcome:?}")
        };
        assert_eq!(
            said,
            format!("Elasticsearch cannot run the rule's exclusions: {reason}. {WHAT_TO_DO}")
        );
    }
}

/// Exclusions every shard runs pass; sources with no index yet, shards that
/// did not answer and an answer that says nothing are warnings.
#[test]
fn exclusions_that_were_not_checked_everywhere_warn() {
    let sources = "logs-*,winlogbeat-*";
    let checked = |answer| {
        exclusions_checked(&query_rule(), &excluding(), &setup_index(), answer)
            .0
            .unwrap()
    };
    assert_eq!(checked(validated(0, &[("kw", None)])), Vec::<String>::new());
    assert_eq!(
        checked(validated(0, &[])),
        [format!(
            "exclusions not checked: sources not onboarded yet: {sources}"
        )]
    );
    assert_eq!(
        checked(validated(1, &[("kw", None)])),
        [format!(
            "exclusions not checked on 1 shards that did not answer, sources: {sources}"
        )]
    );
    assert_eq!(
        checked(wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!({}))),
        [format!(
            "exclusions not checked: Elasticsearch did not say whether they run on sources: \
             {sources}"
        )]
    );
}

/// A refused key fails the tenant; any other refusal, and a body that is not
/// JSON, fail as the Lucene check's do.
#[test]
fn an_exclusions_check_that_fails_is_not_a_pass() {
    let checked =
        |answer| exclusions_checked(&query_rule(), &excluding(), &setup_index(), answer).0;
    for status in [401, 403] {
        let outcome = checked(wiremock::ResponseTemplate::new(status));
        assert!(
            matches!(outcome, Err(ElasticError::Tenant(ref error))
                if error == &format!("Elasticsearch _validate/query failed: HTTP {status}")),
            "{status}: {outcome:?}"
        );
    }
    for (status, body, expected) in [
        (
            500,
            "boom",
            "Exclusion filter check failed (HTTP 500): boom",
        ),
        (400, "bad", "Exclusion filter is not valid: bad"),
    ] {
        let outcome = checked(wiremock::ResponseTemplate::new(status).set_body_string(body));
        assert!(
            matches!(outcome, Err(ElasticError::Rule(ref error)) if error == expected),
            "{status}: {outcome:?}"
        );
    }
    let outcome = checked(wiremock::ResponseTemplate::new(200).set_body_string("<html>"));
    assert!(
        matches!(outcome, Err(ElasticError::Connector(_))),
        "{outcome:?}"
    );
}

/// A remote cluster's patterns, excluded ones too, are left out and said so;
/// `index::selector` and date math are local.
#[test]
fn exclusions_are_not_checked_on_a_remote_cluster() {
    let block = |index: &[&str]| serde_json::json!({"type": "query", "query": "process.name: cmd.exe", "index": index});
    let (outcome, sent) = exclusions_checked(
        &block(&[
            "remote:logs-*",
            "*:logs-*",
            "-remote:x",
            "remote:<l-{now/d}>",
            "a:b::failures",
        ]),
        &excluding(),
        &setup_index(),
        validated(0, &[]),
    );
    assert_eq!(
        outcome.unwrap(),
        ["exclusions not checked on remote clusters: \
             remote:logs-*,*:logs-*,-remote:x,remote:<l-{now/d}>,a:b::failures"]
    );
    assert_eq!(sent, Vec::new());
    // Only an exclusion is left: it names no index.
    let (_, sent) = exclusions_checked(
        &block(&["remote:logs-*", "-old-*"]),
        &excluding(),
        &setup_index(),
        validated(0, &[]),
    );
    assert_eq!(sent, Vec::new());
    let (outcome, sent) = exclusions_checked(
        &block(&[
            "logs-*",
            "remote:logs-*",
            "-old-*",
            "dt::failures",
            "<l-{now/d{HH|+12:00}}>",
        ]),
        &excluding(),
        &setup_index(),
        validated(0, &[("logs-1", None)]),
    );
    assert_eq!(
        outcome.unwrap(),
        ["exclusions not checked on remote clusters: remote:logs-*"]
    );
    assert_eq!(sent.len(), 1);
    let path = sent[0].0.split('?').next().unwrap();
    let path = percent_decoded(path);
    assert_eq!(
        path,
        "/logs-*,-old-*,dt::failures,<l-{now/d{HH|+12:00}}>/_validate/query"
    );
}

/// `%XX` read back.
fn percent_decoded(text: &str) -> String {
    let mut parts = text.split('%');
    let mut out = parts.next().unwrap_or_default().as_bytes().to_vec();
    for part in parts {
        out.push(u8::from_str_radix(&part[..2], 16).unwrap());
        out.extend_from_slice(&part.as_bytes()[2..]);
    }
    String::from_utf8(out).unwrap()
}

/// A data view's title is the sources; a rule with none is said to be
/// unchecked; without an exclusion filter nothing is sent.
#[test]
fn the_exclusions_check_follows_the_rules_sources() {
    let mut view = query_rule();
    view["data_view_id"] = serde_json::json!("v1");
    let (outcome, sent) = exclusions_checked(
        &view,
        &excluding(),
        &setup_index(),
        validated(0, &[("view-a-1", None)]),
    );
    assert_eq!(
        outcome.unwrap(),
        ["exclusions not checked on remote clusters: other:view-b-*"]
    );
    assert_eq!(sent.len(), 1);
    assert!(
        sent[0].0.starts_with("/view-a-*/_validate/query?"),
        "{sent:?}"
    );

    let (outcome, sent) = exclusions_checked(&query_rule(), &excluding(), &[], validated(0, &[]));
    assert_eq!(
        outcome.unwrap(),
        ["exclusions check skipped: rule has no explicit index, data_view_id, or tenant index"]
    );
    assert_eq!(sent, Vec::new());

    for payload in [
        serde_json::json!({}),
        serde_json::json!({"filters": [
            {"meta": {"alias": "mine"}, "query": {"match_all": {}}}
        ]}),
    ] {
        let (outcome, sent) = exclusions_checked(&query_rule(), &payload, &[], validated(0, &[]));
        assert_eq!(outcome.unwrap(), Vec::<String>::new(), "{payload}");
        assert_eq!(sent, Vec::new(), "{payload}");
    }
}

/// Deploy sends the check before it writes, and a refusal writes nothing. A
/// rule deployed disabled searches nothing, and is not held up by it.
#[test]
fn a_deploy_runs_the_exclusions_before_it_writes() {
    use wiremock::matchers::{method, path_regex};
    let rule_id = "11111111-1111-4111-8111-111111111111".to_owned();
    let mut payload = excluding();
    payload["rule_id"] = serde_json::json!(rule_id);
    payload["name"] = serde_json::json!("Excluding");
    payload["type"] = serde_json::json!("query");
    let body = serde_json::to_vec(&serde_json::json!({
        "payload": payload, "block": {"type": "query", "index": ["logs-*"]},
    }))
    .unwrap();
    let deploy = |operation| {
        deploy_to_stand(
            |server, runtime| {
                mount_kibana(server, runtime, None, 200);
                runtime.block_on(
                    wiremock::Mock::given(method("POST"))
                        .and(path_regex("/_validate/query$"))
                        .respond_with(validated(0, &[("logs-1", Some(ON_A_DATE))]))
                        .mount(server),
                );
            },
            &DeployRequest::new(rule_id.clone(), operation, body.clone()),
            false,
        )
    };
    for operation in [Operation::Create, Operation::Update] {
        let (outcome, asked) = deploy(operation);
        let error = outcome.unwrap_err();
        assert_eq!(error.failure.code, "elasticsearch_checks_failed");
        assert!(
            error
                .failure
                .message
                .starts_with("Elasticsearch cannot run the rule's exclusions on index logs-1: "),
            "{error:?}"
        );
        assert_eq!(asked, ["POST /logs-*/_validate/query"]);
    }
    let (outcome, asked) = deploy(Operation::Disable);
    outcome.unwrap();
    assert_eq!(
        asked,
        [
            "GET /api/detection_engine/rules",
            "POST /api/detection_engine/rules"
        ]
    );
}

/// The uuid of the rule whose staging copy is retired.
const STAGED: &str = "11111111-1111-4111-8111-111111111111";

/// Kibana's own answer for a rule it does not hold.
fn kibana_rule_not_found() -> (u16, String) {
    let message = format!("rule_id: \"{STAGED}\" not found");
    let body = serde_json::json!({"message": message, "status_code": 404});
    (404, body.to_string())
}

/// [`STAGED`] as Kibana holds it, with `tags` and `immutable`.
fn staged_rule(tags: &[&str], immutable: bool) -> (u16, String) {
    let body = serde_json::json!({"rule_id": STAGED, "tags": tags, "immutable": immutable});
    (200, body.to_string())
}

/// The staging copy `rule_id` of [`STAGED`] retired against a Kibana that
/// answers the read with `read` and the delete with `delete`: the outcome,
/// and the requests it was sent.
fn retire(
    rule_id: &str,
    read: &(u16, String),
    delete: &(u16, String),
) -> (
    Result<opentide_connectors::connector::Retired, opentide_connectors::connector::DeployError>,
    Vec<String>,
) {
    use wiremock::matchers::method;
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    for (verb, (status, body)) in [("GET", read), ("DELETE", delete)] {
        runtime.block_on(
            wiremock::Mock::given(method(verb))
                .respond_with(wiremock::ResponseTemplate::new(*status).set_body_string(body))
                .mount(&server),
        );
    }
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = opentide_connectors::connector::StagedDelete::new(rule_id, STAGED);
    let outcome = runtime.block_on(Elastic.retire_staged(cx, &request));
    let sent = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|r| format!("{} {}?{}", r.method, r.url.path(), r.url.query().unwrap()))
        .collect();
    (outcome, sent)
}

/// A deploy never changes an Elastic prebuilt rule, so it changes nothing when
/// Kibana's answer does not say in a form it reads whose rule it is (#4803).
#[test]
fn a_rule_whose_origin_does_not_read_is_not_overwritten() {
    let rule = &rules("deploy")[1];
    let runtime = tokio::runtime::Runtime::new().unwrap();
    for (member, odd) in [
        ("immutable", serde_json::json!("true")),
        ("rule_source", serde_json::json!({"type": ["external"]})),
    ] {
        let server = runtime.block_on(wiremock::MockServer::start());
        let mut held = serde_json::json!({"rule_id": rule.rule_id, "type": "query"});
        held[member] = odd;
        runtime.block_on(
            wiremock::Mock::given(wiremock::matchers::any())
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(held))
                .mount(&server),
        );
        let (tenant, http) = stand_tenant(&server.uri());
        let cancel = tokio_util::sync::CancellationToken::new();
        let cx = opentide_connectors::connector::TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let outcome = runtime
            .block_on(Elastic.deploy_rule(cx, rule, &setup_index()))
            .unwrap();
        let said = summary(&outcome.deployed);
        assert!(said.starts_with("get_elastic_rule_failed None: "), "{said}");
        assert!(said.contains(member), "{said}");
        let wrote = runtime
            .block_on(server.received_requests())
            .unwrap()
            .iter()
            .any(|request| {
                request.method.as_str() != "GET" && request.url.path().ends_with("/rules")
            });
        assert!(!wrote, "{member}");
    }
}

/// A closed change's staging copy (elastic 1.9) is deleted only when Kibana
/// shows it to be opentide's: the rule's uuid as its `rule_id`, the whole tag
/// `opentide`, and not prebuilt. Kibana's own rule-not-found, to the read or
/// to the delete, is gone; a copy that fails a check is left, with no delete.
#[test]
fn a_staging_copy_is_deleted_only_when_it_is_proven_opentides() {
    use opentide_connectors::connector::Retired;
    let read = format!("GET /api/detection_engine/rules?rule_id={STAGED}");
    let delete = format!("DELETE /api/detection_engine/rules?rule_id={STAGED}");
    let read_only = [read.clone()];
    let both = [read.clone(), delete.clone()];
    let held = staged_rule(&["Windows", "opentide"], false);
    let deleted = (200, "{}".to_owned());

    let (outcome, sent) = retire(STAGED, &held, &deleted);
    assert_eq!(outcome.unwrap(), Retired::Deleted);
    assert_eq!(sent, both);

    // Deleted by someone else between the read and the delete.
    let (outcome, sent) = retire(STAGED, &held, &kibana_rule_not_found());
    assert_eq!(outcome.unwrap(), Retired::Gone);
    assert_eq!(sent, both);

    let (outcome, sent) = retire(STAGED, &kibana_rule_not_found(), &deleted);
    assert_eq!(outcome.unwrap(), Retired::Gone);
    assert_eq!(sent, read_only);

    for (copy, why) in [
        (staged_rule(&["Windows"], false), "marker tag"),
        (staged_rule(&[], false), "marker tag"),
        (
            staged_rule(&["OpenTide", "opentide-x"], false),
            "marker tag",
        ),
        (staged_rule(&["opentide"], true), "prebuilt"),
    ] {
        let (outcome, sent) = retire(STAGED, &copy, &deleted);
        let Retired::Left(reason) = outcome.unwrap() else {
            panic!("{copy:?} is not proven opentide's");
        };
        assert!(reason.contains(why), "{reason}");
        assert_eq!(sent, read_only, "{copy:?}");
    }

    // Another rule_id than the rule's uuid: nothing is even read.
    let (outcome, sent) = retire("another-rule", &held, &deleted);
    assert!(matches!(outcome.unwrap(), Retired::Left(_)));
    assert!(sent.is_empty(), "{sent:?}");

    // Whether Elastic made it does not read: not deleted, and the next run
    // looks again (#4803).
    let odd = serde_json::json!({"rule_id": STAGED, "tags": ["opentide"], "immutable": "true"});
    let (outcome, sent) = retire(STAGED, &(200, odd.to_string()), &deleted);
    let error = outcome.unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "tenant_refused");
    assert_eq!(sent, read_only);

    // A route's 404 says nothing of the rule: the copy is kept for the next
    // run, whether it answers the read or the delete.
    let route = (404, r#"{"statusCode":404,"error":"Not Found"}"#.to_owned());
    for (read_answer, delete_answer, expected) in [
        (&route, &deleted, &read_only[..]),
        (&held, &route, &both[..]),
    ] {
        let (outcome, sent) = retire(STAGED, read_answer, delete_answer);
        let error = outcome.unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "tenant_refused");
        assert_eq!(sent, expected);
    }
}

/// A read answered with another rule, marker and all, is not the rule to
/// delete.
#[test]
fn a_retire_read_answered_with_another_rule_deletes_nothing() {
    let other = serde_json::json!({"rule_id": "another", "tags": ["opentide"], "immutable": false});
    let (outcome, sent) = retire(STAGED, &(200, other.to_string()), &(200, "{}".to_owned()));
    let error = outcome.unwrap_err();
    assert!(
        format!("{error:?}").contains("is not that rule"),
        "{error:?}"
    );
    assert_eq!(sent.len(), 1, "{sent:?}");
}

/// A KQL query of `limit` rows against a Kibana whose preview raised `alerts`:
/// whether the rows are said to be truncated.
fn kuery_truncated(limit: usize, alerts: usize) -> bool {
    use wiremock::matchers::path_regex;
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(wiremock::MockServer::start());
    let hits = vec![serde_json::json!({"_source": {"n": 1}}); alerts];
    let found = serde_json::json!({
        "timed_out": false,
        "hits": {"total": {"value": alerts}, "hits": hits},
    });
    let previewed = serde_json::json!({"previewId": "p-1", "logs": [], "isAborted": false});
    for (route, answer) in [("/rules/preview$", previewed), ("/_search$", found)] {
        runtime.block_on(
            wiremock::Mock::given(path_regex(route))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(answer))
                .mount(&server),
        );
    }
    let (tenant, http) = stand_tenant(&server.uri());
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = opentide_connectors::connector::TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let inputs = fixture("elastic");
    let mut request = QueryRequest::new(
        "process.name: cmd.exe",
        "",
        window(inputs.get("query").unwrap().get("window").unwrap()),
    );
    request.language = "kuery".into();
    request.limit = limit;
    let outcome = runtime
        .block_on(Elastic.run(cx, &request, &setup_index()))
        .unwrap();
    assert_eq!(outcome.rows.len(), limit.min(alerts));
    outcome.truncated
}

/// Truncated where the preview raised more than the rows asked for, or where
/// it stopped at its own maximum below what was asked.
#[test]
fn a_kql_preview_is_truncated_only_where_rows_may_be_missing() {
    assert!(!kuery_truncated(2, 2));
    assert!(kuery_truncated(2, 3));
    assert!(!kuery_truncated(2000, 0));
    assert!(kuery_truncated(2000, elastic::MAX_PREVIEW_ALERTS));
}

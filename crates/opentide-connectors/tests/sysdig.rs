//! Sysdig against its cassette (`tests/cassettes/sysdig/deploy.json`, recorded
//! by `examples/sysdig_client.rs` since #3450; the Python deployer recorded it
//! before): the tide corpus's Falco rule, compiled here by `opentide-compile`
//! (its macros and lists expanded into the condition), goes through the same
//! ten steps as the client, and every request is the client's, in order (a
//! JSON body as the same data); each step changes deployment state as
//! opentide 0.23.0's did.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use std::path::PathBuf;
use std::sync::Arc;

use cassette_support::{replay, repo, tenant};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, Rule, sysdig as compile};
use opentide_connectors::connector::{Deployer as _, TenantContext};
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{
    self, Action, IdChange, RuleDeploy, RuleOutcome, Warning, deploy_rule,
};
use opentide_connectors::{ConnectorError, Platform};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
use tokio_util::sync::CancellationToken;

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const UUID: &str = "00000000-0000-4000-8003-0000005d1a90";
/// The tenant's policy, by id as a request names it, and its name.
const POLICY: &str = "7";
const POLICY_NAME: &str = "opentide managed detections";
/// The tenant setup naming `POLICY` for the `falco` type.
const TENANT_POLICIES: &str =
    "policies = { falco = [{ id = 7, name = \"opentide managed detections\" }] }";
const SETUP: &str = r#"
ssl = true
url = "https://sysdig-tenant.invalid/"
api_token = "$SYSDIG_SECURE_API_TOKEN"
"#;

/// The corpus rule, with its block's *status* and, when given, a new *name*,
/// compiled for a tenant tagged `team-blue`.
fn compiled(status: &str, name: Option<&str>) -> (compile::FalcoRule, Vec<u8>, StatusStrategy) {
    let text = std::fs::read_to_string(
        repo().join("tests/fixtures/tide_corpus/current/objects/rules/rule-0013-sysdig-falco.yaml"),
    )
    .unwrap();
    let mut text = text.replace("    status: STAGING", &format!("    status: {status}"));
    if let Some(name) = name {
        text = text.replacen("name: Sysdig Falco Rule\n", &format!("name: {name}\n"), 1);
    }
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/rule-0013-sysdig-falco.yaml", text);
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index.get("rule", UUID).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let strategy = compile::strategy(&cx, &rule).unwrap();
    let falco = compile::compile(&cx, &rule, strategy, &["team-blue".to_owned()]).unwrap();
    let body = serde_json::to_vec(&compile::api_body(&falco).unwrap()).unwrap();
    (falco, body, strategy)
}

/// Policy 7, of type `falco`, on *server*: listed, read by id and written,
/// the write held; ahead of any catch-all mock (priority 1).
async fn serve_policy_seven(server: &wiremock::MockServer) {
    use wiremock::matchers::{method, path};
    let policy = Arc::new(std::sync::Mutex::new(serde_json::json!(
        {"id": 7, "name": POLICY_NAME, "type": "falco", "version": 1, "ruleNames": []}
    )));
    let listed = Arc::clone(&policy);
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/policies"))
        .respond_with(move |_: &wiremock::Request| {
            let held = listed.lock().unwrap().clone();
            wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!([held]))
        })
        .with_priority(1)
        .mount(server)
        .await;
    let read = Arc::clone(&policy);
    wiremock::Mock::given(method("GET"))
        .and(path("/api/v2/policies/7"))
        .respond_with(move |_: &wiremock::Request| {
            wiremock::ResponseTemplate::new(200).set_body_json(read.lock().unwrap().clone())
        })
        .with_priority(1)
        .mount(server)
        .await;
    wiremock::Mock::given(method("PUT"))
        .and(path("/api/v2/policies/7"))
        .respond_with(move |request: &wiremock::Request| {
            let mut sent: serde_json::Value = request.body_json().unwrap();
            sent["version"] = serde_json::json!(2);
            *policy.lock().unwrap() = sent.clone();
            wiremock::ResponseTemplate::new(200).set_body_json(sent)
        })
        .with_priority(1)
        .mount(server)
        .await;
}

/// One step of `client.py`.
fn step(action: Action, status: &str, name: Option<&str>, policies: &[&str]) -> RuleDeploy {
    let (falco, body, strategy) = compiled(status, name);
    RuleDeploy {
        action,
        body,
        name: falco.name,
        tuning: falco.tuning,
        disable: strategy == StatusStrategy::Disablement,
        policies: policies.iter().map(|policy| (*policy).to_owned()).collect(),
        recreate_refusal: None,
    }
}

/// A rename's outcome: nothing recorded, the rename refused (#3449).
fn assert_renaming_fails(outcome: RuleOutcome) {
    assert_eq!(outcome.state, IdChange::Keep);
    let message = outcome.failure.unwrap().message;
    assert!(
        message.contains("a rename needs a replacement"),
        "{message}"
    );
}

/// *rule* with its `details.output` changed, so its update is sent.
fn changed_output(mut rule: RuleDeploy) -> RuleDeploy {
    let mut body: serde_json::Value = serde_json::from_slice(&rule.body).unwrap();
    let output = format!("{} (updated)", body["details"]["output"].as_str().unwrap());
    body["details"]["output"] = output.into();
    rule.body = serde_json::to_vec(&body).unwrap();
    rule
}

fn update(id: &str) -> Action {
    Action::Update(id.to_owned())
}

#[test]
fn sysdig_deploy_sends_the_documented_requests() {
    let replay = replay("sysdig/deploy", &[TOKEN]);
    let (tenant, http) = tenant(
        &replay,
        "sysdig",
        "staging",
        SETUP,
        &sysdig::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let deploy = |rule: RuleDeploy| block_on(async { deploy_rule(cx, &rule).await }).unwrap();
    let ok = |state: IdChange| RuleOutcome {
        state,
        warnings: Vec::new(),
        failure: None,
    };
    let renamed = Some("Sysdig Falco Rule (renamed)");

    // Created, recorded, then added to the tenant's policy.
    assert_eq!(
        deploy(step(Action::Create, "STAGING", None, &[POLICY])).unwrap(),
        ok(IdChange::Record("42".to_owned()))
    );
    // Updated (its output changed) with the version the tenant holds;
    // already in the policy.
    assert_eq!(
        deploy(changed_output(step(
            update("42"),
            "STAGING",
            None,
            &[POLICY]
        )))
        .unwrap(),
        ok(IdChange::Keep)
    );
    // Renamed: Sysdig keeps a rule's name on update, so the rule fails
    // before any write until #3449 makes a rename a replacement.
    assert_renaming_fails(deploy(step(update("42"), "STAGING", renamed, &[POLICY])).unwrap());
    // Disabled: out of the policy.
    assert_eq!(
        deploy(step(update("42"), "DISABLED", None, &[POLICY])).unwrap(),
        ok(IdChange::Keep)
    );
    // Deleted: forgotten.
    assert_eq!(
        deploy(step(
            Action::Delete("42".to_owned()),
            "REMOVED",
            None,
            &[POLICY]
        ))
        .unwrap(),
        ok(IdChange::Forget)
    );
    // The recorded rule is gone: created again, with a warning.
    let recreated = deploy(step(update("42"), "STAGING", None, &[POLICY])).unwrap();
    assert_eq!(recreated.state, IdChange::Record("43".to_owned()));
    assert_eq!(
        recreated.warnings,
        [Warning {
            event: "sysdig_rule_recreated",
            detail: "the recorded rule no longer exists on the tenant; creating it again",
        }]
    );
    assert_eq!(recreated.failure, None);
    // Gone, and to be disabled: forgotten, with a warning.
    let forgotten = deploy(step(update("99"), "DISABLED", None, &[POLICY])).unwrap();
    assert_eq!(forgotten.state, IdChange::Forget);
    assert_eq!(forgotten.warnings[0].event, "sysdig_rule_missing");
    // A policy the tenant lacks: the rule is created and recorded, and fails.
    let missing = deploy(step(Action::Create, "STAGING", None, &[POLICY, "99"])).unwrap();
    assert_eq!(missing.state, IdChange::Record("44".to_owned()));
    assert_eq!(
        missing.failure.unwrap().message,
        "sysdig_policy_missing: no runtime policy with id 99 on tenant staging; \
         create it in Sysdig Secure, or change the block's or the tenant's policies"
    );
    // A rule the tenant rejects: nothing recorded.
    let rejected = deploy(step(
        Action::Create,
        "STAGING",
        Some("Rejected rule"),
        &[POLICY],
    ))
    .unwrap();
    assert_eq!(rejected.state, IdChange::Keep);
    let failure = rejected.failure.unwrap();
    assert_eq!(failure.status, Some(422));
    assert_eq!(
        failure.message,
        r#"create rule: HTTP 422: [{"reason":"condition does not compile"}]"#
    );
    // A token the tenant refuses stops the tenant.
    let refused = deploy(step(update("401"), "STAGING", None, &[POLICY])).unwrap_err();
    assert!(
        matches!(&refused, ConnectorError::Refused { message, .. }
            if message == "Tenant staging refused the API token: HTTP 403: Forbidden: missing permission secure.rules.read"),
        "{refused}"
    );
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// The platform's [`Deployer`] (what `opentide::Connection::deploy` runs)
/// adds a created rule to the tenant's policies, as `opentide deploy` does
/// for a block that names none: the cassette's first step, the create and
/// the policy update, request for request.
#[test]
fn sysdig_the_generic_deployer_adds_a_created_rule_to_the_tenants_policies() {
    let recorded = cassette_first_step();
    let replay = cassette_support::replay_cassette(recorded, &[TOKEN]);
    let setup = format!("{SETUP}{TENANT_POLICIES}\n");
    let (tenant, http) = tenant(
        &replay,
        "sysdig",
        "staging",
        &setup,
        &sysdig::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request = opentide_connectors::connector::DeployRequest::new(
        UUID.to_owned(),
        opentide_connectors::connector::Operation::Create,
        body,
    );
    let platform = sysdig::Sysdig::default();
    let outcome = block_on(async { platform.deployer().unwrap().deploy(cx, &request).await })
        .unwrap()
        .unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some("42"));
    assert_eq!(
        outcome.warnings,
        Vec::new(),
        "a clean create raises nothing"
    );
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// #1142: the generic deployer hands back what the deploy raised. An update
/// of a rule the tenant lost creates it again, and says so, as
/// `opentide deploy` warns `sysdig_rule_recreated`.
#[test]
fn sysdig_the_generic_deployer_reports_a_rule_created_again() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(
                wiremock::ResponseTemplate::new(404).set_body_string(r#"{"message": "not found"}"#),
            )
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(r#"{"id": 43}"#))
            .expect(1)
            .mount(&server)
            .await;
        serve_policy_seven(&server).await;
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request = opentide_connectors::connector::DeployRequest::new(
        "42".to_owned(),
        opentide_connectors::connector::Operation::Update,
        body,
    )
    .with_policy_ids([7]);
    let platform = sysdig::Sysdig::default();
    let outcome = block_on(async { platform.deployer().unwrap().deploy(cx, &request).await })
        .unwrap()
        .unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some("43"));
    assert_eq!(
        outcome.warnings,
        vec![opentide_connectors::connector::DeployWarning::new(
            "sysdig_rule_recreated",
            "the recorded rule no longer exists on the tenant; creating it again",
        )]
    );
    rt.block_on(server.verify());
}

/// A recorded rule the tenant lost, when deployment state cannot record a
/// new id: the generic deployer fails the rule with the request's refusal,
/// its code kept, and creates nothing.
#[test]
fn sysdig_the_generic_deployer_refuses_to_create_again_with_the_requests_refusal() {
    use opentide_connectors::connector::{DeployFailure, DeployRequest, DeployScope, Operation};
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(
                wiremock::ResponseTemplate::new(404).set_body_string(r#"{"message": "not found"}"#),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(r#"{"id": 43}"#))
            .expect(0)
            .mount(&server)
            .await;
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let refusal = DeployFailure::new(
        "deployment_state_unpersisted",
        "deployment state is not kept here, so the new id would be lost",
    );
    let request = DeployRequest::new("42".to_owned(), Operation::Update, body)
        .with_policy_ids([7])
        .refusing_recreate(refusal.clone());
    let error = block_on(async {
        sysdig::Sysdig::default()
            .deployer()
            .unwrap()
            .deploy(cx, &request)
            .await
    })
    .unwrap()
    .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "deployment_state_unpersisted");
    assert_eq!(error.failure.message, refusal.message);
    // The warning raised before the refusal is kept, as `opentide deploy` logs it.
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial
            .warnings
            .iter()
            .map(|w| w.code.as_str())
            .collect::<Vec<_>>(),
        ["sysdig_rule_recreated"]
    );
    rt.block_on(server.verify());
}

/// #2939: a create Sysdig answers with a blank id fails the rule, as the
/// other by-id connectors' do; recording it would leave a rule no later
/// deploy can update or delete. Here the create of a rule the tenant lost.
#[test]
fn sysdig_a_create_answered_with_a_blank_id_fails_the_rule() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Operation};
    use wiremock::matchers::{method, path};
    for answer in [r#"{"id": ""}"#, r#"{"id": "  "}"#] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(async {
            wiremock::Mock::given(method("GET"))
                .and(path("/api/secure/rules/42"))
                .respond_with(
                    wiremock::ResponseTemplate::new(404)
                        .set_body_string(r#"{"message": "not found"}"#),
                )
                .mount(&server)
                .await;
            wiremock::Mock::given(method("POST"))
                .and(path("/api/secure/rules"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(answer))
                .expect(1)
                .mount(&server)
                .await;
        });
        let (tenant, http) = local(&server);
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let (_, body, _) = compiled("STAGING", None);
        let request =
            DeployRequest::new("42".to_owned(), Operation::Update, body).with_policy_ids([7]);
        let error = block_on(async {
            sysdig::Sysdig::default()
                .deployer()
                .unwrap()
                .deploy(cx, &request)
                .await
        })
        .unwrap()
        .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{answer}");
        assert!(
            error
                .failure
                .message
                .contains("create rule: the response carries no rule id"),
            "{answer}: {}",
            error.failure.message
        );
        assert_eq!(
            error
                .partial
                .as_deref()
                .and_then(|p| p.remote_id.as_deref()),
            None
        );
        rt.block_on(server.verify());
    }
}

/// A create Sysdig takes, then the policies it cannot list: the rule fails
/// with Sysdig's status, and keeps the new id to record (its
/// `sysdig_rule_created` event); refused credentials fail the tenant.
#[test]
fn sysdig_a_rule_created_then_refused_keeps_its_id_and_a_refused_token_fails_the_tenant() {
    use opentide_connectors::connector::{DeployEvent, DeployRequest, DeployScope, Operation};
    use wiremock::matchers::{header, method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .and(header(
                "authorization",
                format!("Bearer {}", TOKEN.1).as_str(),
            ))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(r#"{"id": 43}"#))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(wiremock::ResponseTemplate::new(500).set_body_string("down"))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string("no"))
            .mount(&server)
            .await;
    });
    let (_, body, _) = compiled("STAGING", None);
    let deploy = |token: &str| {
        let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, token)]);
        let tenant = opentide_connectors::Tenant::from_setup(
            "sysdig",
            "staging",
            &toml::from_str(&format!(
                "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
                server.uri()
            ))
            .unwrap(),
            &env,
            opentide_connectors::credentials::Mode::Required,
            &sysdig::http_defaults(),
        )
        .unwrap();
        let http =
            opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = DeployRequest::new("", Operation::Create, body.clone()).with_policy_ids([7]);
        block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
            .unwrap()
            .unwrap_err()
    };
    let error = deploy(TOKEN.1);
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(error.failure.status, Some(500));
    assert_eq!(error.failure.field("tenant"), Some("staging"));
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some("43"));
    assert_eq!(
        partial.events,
        [DeployEvent::new(sysdig::RULE_CREATED).with_field("rule_id", "43")]
    );
    let refused = deploy("another-token");
    assert_eq!(refused.scope, DeployScope::Tenant);
    assert_eq!(refused.partial, None);
}

/// The cassette's first step: the create, the policies listed, the policy
/// read by id, written to take the rule, and read back.
fn cassette_first_step() -> opentide_cassette::Cassette {
    let full = cassette_support::cassette("sysdig/deploy");
    opentide_cassette::Cassette::new(
        &full.scenario,
        full.recorded_from,
        full.interactions[..5].to_vec(),
    )
}

#[test]
fn sysdig_has_a_deployer_only() {
    let platform = sysdig::Sysdig::default();
    assert_eq!(platform.id(), "sysdig");
    assert!(platform.deployer().is_some());
    assert!(platform.live_validator().is_none(), "no live validation");
    assert!(platform.query_runner().is_none(), "no query runner");
}

/// A tenant served by *server* (plain HTTP, no proxy).
fn local(
    server: &wiremock::MockServer,
) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
    local_with(server, "")
}

/// [`local`], its setup ending with *extra*.
fn local_with(
    server: &wiremock::MockServer,
    extra: &str,
) -> (opentide_connectors::Tenant, opentide_connectors::HttpClient) {
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n{extra}",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        "sysdig",
        "staging",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &sysdig::http_defaults(),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http)
}

#[test]
fn sysdig_does_not_create_again_a_rule_deployment_state_cannot_record() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(
                wiremock::ResponseTemplate::new(404).set_body_string(r#"{"message": "not found"}"#),
            )
            .expect(1)
            .mount(&server),
    );
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let mut rule = step(update("42"), "STAGING", None, &[POLICY]);
    rule.recreate_refusal =
        Some("deployment_state_ignored: .opentide/states is ignored".to_owned());
    let outcome = block_on(async { deploy_rule(cx, &rule).await })
        .unwrap()
        .unwrap();
    assert_eq!(outcome.state, IdChange::Keep);
    assert_eq!(outcome.warnings[0].event, "sysdig_rule_recreated");
    assert_eq!(
        outcome.failure.unwrap().message,
        "deployment_state_ignored: .opentide/states is ignored"
    );
    // Only the read: no create, no policy.
    assert_eq!(rt.block_on(server.received_requests()).unwrap().len(), 1);
}

/// A rule update is a `PUT` with the version the tenant held: a 503 after
/// the tenant may have applied it is not answered with a second copy, which
/// would name a stale version. The read before it is a `GET`, retried.
#[test]
fn sysdig_a_versioned_update_is_not_sent_again_after_a_503() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"{"id": 42, "version": 7, "name": "Sysdig Falco Rule"}"#),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path("/api/secure/rules/42"))
            .respond_with(wiremock::ResponseTemplate::new(503).set_body_string("{}"))
            .mount(&server)
            .await;
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("DISABLED", None);
    let request = opentide_connectors::connector::DeployRequest::new(
        "42".to_owned(),
        opentide_connectors::connector::Operation::Disable,
        body,
    );
    let platform = sysdig::Sysdig::default();
    let _outcome = block_on(async { platform.deployer().unwrap().deploy(cx, &request).await });
    let received = rt.block_on(server.received_requests()).unwrap();
    let puts = received
        .iter()
        .filter(|request| request.method.as_str() == "PUT")
        .count();
    assert_eq!(puts, 1, "the update is sent once");
}

#[test]
fn sysdig_the_generic_deployer_disables_with_the_held_version_and_no_policy() {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/42"))
            .respond_with(
                wiremock::ResponseTemplate::new(200)
                    .set_body_string(r#"{"id": 42, "version": 7, "name": "Sysdig Falco Rule"}"#),
            )
            .mount(&server)
            .await;
        // The tenant takes the update: it answers the rule sent, a version
        // up.
        wiremock::Mock::given(method("PUT"))
            .and(path("/api/secure/rules/42"))
            .respond_with(|request: &wiremock::Request| {
                let mut rule: serde_json::Value = request.body_json().unwrap();
                rule["version"] = 8.into();
                wiremock::ResponseTemplate::new(200).set_body_json(rule)
            })
            .mount(&server)
            .await;
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("DISABLED", None);
    let request = opentide_connectors::connector::DeployRequest::new(
        "42".to_owned(),
        opentide_connectors::connector::Operation::Disable,
        body.clone(),
    );
    let platform = sysdig::Sysdig::default();
    let outcome = block_on(async { platform.deployer().unwrap().deploy(cx, &request).await })
        .unwrap()
        .unwrap();
    assert_eq!(outcome.remote_id.as_deref(), Some("42"));
    let received = rt.block_on(server.received_requests()).unwrap();
    assert_eq!(received.len(), 2, "a read and a write, no policy");
    // The body as compiled, with the tenant's id and version last.
    let mut expected = body[..body.len() - 1].to_vec();
    expected.extend_from_slice(b",\"id\":42,\"version\":7}");
    assert_eq!(received[1].body, expected);
}

/// Runs *operation* on rule 42 with *body* and the request's *policies*
/// through the platform's [`Deployer`] on a tenant whose setup names
/// `POLICY` (id 7), which holds *held*: the outcome and the requests sent.
/// The tenant has rule 42, named `Sysdig Falco Rule`, when *found*.
fn deploy_with_policy(
    operation: opentide_connectors::connector::Operation,
    body: Vec<u8>,
    policies: Option<Vec<String>>,
    held: &[&str],
    found: bool,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, ConnectorError>,
    Vec<wiremock::Request>,
) {
    let stand = Stand::new(held);
    if found {
        stand.hold_rule(42, 7);
    }
    let (rt, server) = stand.serve();
    let (tenant, http) = local_with(&server, TENANT_POLICIES);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request =
        opentide_connectors::connector::DeployRequest::new("42".to_owned(), operation, body)
            .with_policies(policies);
    let platform = sysdig::Sysdig::default();
    let outcome = block_on(async {
        platform
            .deployer()
            .unwrap()
            .deploy(cx, &request)
            .await
            .map_err(opentide_connectors::connector::DeployError::into_connector)
    })
    .unwrap();
    (outcome, rt.block_on(server.received_requests()).unwrap())
}

/// The rule names the policy was saved with.
fn saved_policy(requests: &[wiremock::Request]) -> serde_json::Value {
    let put = requests
        .iter()
        .find(|request| {
            request.method.as_str() == "PUT" && request.url.path() == "/api/v2/policies/7"
        })
        .unwrap();
    put.body_json::<serde_json::Value>().unwrap()["ruleNames"].clone()
}

/// A delete sent without a body (as the SDKs send one) reads the rule's
/// name from the tenant and takes it out of the tenant's policies first.
#[test]
fn sysdig_the_generic_deployer_deletes_without_a_body_out_of_the_policies() {
    let (outcome, requests) = deploy_with_policy(
        opentide_connectors::connector::Operation::Delete,
        Vec::new(),
        None,
        &["Other rule", "Sysdig Falco Rule"],
        true,
    );
    assert_eq!(outcome.unwrap().remote_id, None);
    assert_eq!(saved_policy(&requests), serde_json::json!(["Other rule"]));
    let last = requests.last().unwrap();
    assert_eq!(last.method.as_str(), "DELETE");
    assert_eq!(last.url.path(), "/api/secure/rules/42");
}

/// A delete reads the rule from the tenant only to learn the name it must
/// take out of policies: never when there are no policies to leave (none
/// named, and none in the tenant setup), and never when its body names the
/// rule already.
#[test]
fn sysdig_a_delete_reads_the_rule_only_for_policies_to_leave() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let read_rule = |requests: &[wiremock::Request]| {
        requests
            .iter()
            .filter(|request| {
                request.method.as_str() == "GET" && request.url.path() == "/api/secure/rules/42"
            })
            .count()
    };
    // No policies anywhere: a tenant setup without them, a request naming
    // none or leaving them to it.
    for policies in [None, Some(Vec::new())] {
        let stand = Stand::new(&["Other rule"]);
        stand.hold_rule(42, 7);
        let (rt, server) = stand.serve();
        let (tenant, http) = local(&server);
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let request = DeployRequest::delete("42".to_owned()).with_policies(policies.clone());
        let platform = sysdig::Sysdig::default();
        let outcome = block_on(platform.deployer().unwrap().deploy(cx, &request)).unwrap();
        assert!(outcome.is_ok(), "{policies:?}: {outcome:?}");
        let requests = rt.block_on(server.received_requests()).unwrap();
        assert_eq!(
            read_rule(&requests),
            0,
            "{policies:?}: {:#?}",
            sent(&requests)
        );
    }
    // A body that names the rule: its policies are left by that name.
    let stand = Stand::new(&["Other rule", "Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    let (_, body, _) = compiled("STAGING", None);
    let request = DeployRequest::new("42".to_owned(), Operation::Delete, body).with_policy_ids([7]);
    let (outcomes, requests, _) = run_on(&stand, vec![request]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(read_rule(&requests), 0, "{:#?}", sent(&requests));
    assert_eq!(stand.rule_names(), serde_json::json!(["Other rule"]));
}

/// A disable through the platform's [`Deployer`] takes the rule out of the
/// tenant's policies, as `opentide deploy` does.
#[test]
fn sysdig_the_generic_deployer_disables_out_of_the_tenants_policies() {
    let (_, body, _) = compiled("DISABLED", None);
    let (outcome, requests) = deploy_with_policy(
        opentide_connectors::connector::Operation::Disable,
        body,
        None,
        &["Sysdig Falco Rule", "Other rule"],
        true,
    );
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some("42"));
    assert_eq!(saved_policy(&requests), serde_json::json!(["Other rule"]));
}

/// The request's policies replace the tenant's, as a block's own do in
/// `opentide deploy`: none named, none read or changed.
#[test]
fn sysdig_the_generic_deployer_takes_the_requests_policies() {
    let (_, body, _) = compiled("DISABLED", None);
    let (outcome, requests) = deploy_with_policy(
        opentide_connectors::connector::Operation::Disable,
        body,
        Some(Vec::new()),
        &["Sysdig Falco Rule"],
        true,
    );
    assert_eq!(outcome.unwrap().remote_id.as_deref(), Some("42"));
    let paths: Vec<&str> = requests.iter().map(|request| request.url.path()).collect();
    assert_eq!(paths, ["/api/secure/rules/42", "/api/secure/rules/42"]);
}

/// A delete without a body of a rule the tenant no longer has: no name to
/// take out of a policy, the delete is sent and the id forgotten.
#[test]
fn sysdig_the_generic_deployer_deletes_a_rule_the_tenant_lost() {
    let (outcome, requests) = deploy_with_policy(
        opentide_connectors::connector::Operation::Delete,
        Vec::new(),
        None,
        &["Other rule"],
        false,
    );
    assert_eq!(outcome.unwrap().remote_id, None);
    let sent: Vec<(&str, &str)> = requests
        .iter()
        .map(|request| (request.method.as_str(), request.url.path()))
        .collect();
    assert_eq!(
        sent,
        [
            ("GET", "/api/secure/rules/42"),
            ("DELETE", "/api/secure/rules/42")
        ]
    );
}

/// #2662: a rule id is one segment of the path it is asked for by: `a/b?c#d`
/// asked for `/rules/a/b`, with a query, another endpoint of the tenant.
#[test]
fn sysdig_a_rule_id_is_one_segment_of_the_path_it_is_asked_for_by() {
    use wiremock::matchers::method;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .respond_with(
                wiremock::ResponseTemplate::new(404).set_body_string(r#"{"message": "not found"}"#),
            )
            .mount(&server)
            .await;
        wiremock::Mock::given(method("POST"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(r#"{"id": 43}"#))
            .mount(&server)
            .await;
        serve_policy_seven(&server).await;
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request = opentide_connectors::connector::DeployRequest::new(
        "a/b?c#d".to_owned(),
        opentide_connectors::connector::Operation::Update,
        body,
    )
    .with_policy_ids([7]);
    let platform = sysdig::Sysdig::default();
    block_on(async { platform.deployer().unwrap().deploy(cx, &request).await })
        .unwrap()
        .unwrap();
    let received = rt.block_on(server.received_requests()).unwrap();
    let read: Vec<_> = received
        .iter()
        .filter(|request| {
            request.method.as_str() == "GET" && request.url.path().starts_with("/api/secure/")
        })
        .collect();
    assert_eq!(read.len(), 1, "{received:?}");
    assert_eq!(read[0].url.path(), "/api/secure/rules/a%2Fb%3Fc%23d");
    assert_eq!(read[0].url.query(), None);
}

// ---------------------------------------------------------------------------
// Write safety (#3450, RFC 0028), on a stand-in that behaves as the live
// tenant was seen to on 10 December 2026.
// ---------------------------------------------------------------------------

/// `429`s a method is answered first: the method, how many, and their
/// headers.
type Limit = (&'static str, u32, Vec<(&'static str, String)>);

/// A stand-in Sysdig tenant: rules and policy 7 (`POLICY`), each with a
/// `version`. As the live tenant does, a rule `PUT` that names a stale
/// `version` is answered `200` with the rule unchanged, a rule taken is
/// answered as stored (no empty `components`, a `details.description`), and a
/// policy `PUT` is applied whatever its `version` (one without is `400`).
/// Each fault is armed by count.
#[derive(Clone)]
struct Stand(Arc<std::sync::Mutex<Held>>);

#[derive(Default)]
struct Held {
    rules: std::collections::BTreeMap<i64, serde_json::Value>,
    next_id: i64,
    policy: serde_json::Value,
    /// Policy writes another writer undoes right after they land.
    undone: u32,
    /// Policy `PUT`s answered `409`.
    stale_policies: u32,
    /// Rule `PUT`s another writer beat: answered `200`, the rule unchanged.
    beaten: u32,
    /// Rule `PUT`s answered `409`.
    stale_rules: u32,
    /// `429`s to answer first: the method, how many, and their headers.
    limits: Vec<Limit>,
    /// `503`s to answer first: the method, and how many.
    gateway: Vec<(&'static str, u32)>,
}

impl Stand {
    /// The tenant, its policy holding *held*.
    fn new(held: &[&str]) -> Self {
        Self(Arc::new(std::sync::Mutex::new(Held {
            next_id: 42,
            policy: serde_json::json!({
                "id": 7, "name": POLICY_NAME, "type": "falco", "version": 2,
                "ruleNames": held, "rules": [],
            }),
            ..Held::default()
        })))
    }

    /// Holds rule *id*, `Sysdig Falco Rule`, at *version*.
    fn hold_rule(&self, id: i64, version: i64) {
        self.0.lock().unwrap().rules.insert(
            id,
            serde_json::json!({"id": id, "version": version, "name": "Sysdig Falco Rule"}),
        );
    }

    fn arm(&self, arm: impl FnOnce(&mut Held)) {
        arm(&mut self.0.lock().unwrap());
    }

    /// The policy's rule names now.
    fn rule_names(&self) -> serde_json::Value {
        self.0.lock().unwrap().policy["ruleNames"].clone()
    }

    /// The tenant, served.
    fn serve(&self) -> (tokio::runtime::Runtime, wiremock::MockServer) {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(
            wiremock::Mock::given(wiremock::matchers::any())
                .respond_with(self.clone())
                .mount(&server),
        );
        (rt, server)
    }
}

/// A rule as the tenant stores it: no empty `components`, its description
/// copied into `details`.
fn stored(mut rule: serde_json::Value) -> serde_json::Value {
    if let Some(condition) = rule["details"]["condition"].as_object_mut() {
        condition.remove("components");
    }
    let description = rule["description"].clone();
    if let Some(details) = rule["details"].as_object_mut() {
        details.insert("description".to_owned(), description);
    }
    rule
}

impl Held {
    /// A policy `PUT`, as the tenant takes it: applied whatever its
    /// `version` (none is `400`), unless a `409` or another writer is armed.
    fn put_policy(&mut self, sent: serde_json::Value) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let held = self;
        if sent.get("version").is_none() {
            return ResponseTemplate::new(400).set_body_string(
                r#"{"message":"The field 'version' must not be null when updating a policy"}"#,
            );
        }
        if held.stale_policies > 0 {
            held.stale_policies -= 1;
            return ResponseTemplate::new(409).set_body_string(r#"{"message":"stale"}"#);
        }
        let before = held.policy["ruleNames"].clone();
        let version = held.policy["version"].as_i64().unwrap() + 1;
        held.policy = sent;
        held.policy["version"] = version.into();
        let answer = held.policy.clone();
        if held.undone > 0 {
            // Another writer's stale `PUT` lands right after.
            held.undone -= 1;
            held.policy["ruleNames"] = before;
            held.policy["version"] = (version + 1).into();
        }
        ResponseTemplate::new(200).set_body_json(answer)
    }
}

impl wiremock::Respond for Stand {
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        use wiremock::ResponseTemplate;
        let mut held = self.0.lock().unwrap();
        let verb = request.method.as_str();
        if let Some(limit) = held
            .limits
            .iter_mut()
            .find(|(method, left, _)| *method == verb && *left > 0)
        {
            limit.1 -= 1;
            let mut answer = ResponseTemplate::new(429)
                .set_body_string(r#"{"message":"Too many requests, retry in 5 seconds"}"#);
            for (name, value) in &limit.2 {
                answer = answer.insert_header(*name, value.as_str());
            }
            return answer;
        }
        if let Some(gateway) = held
            .gateway
            .iter_mut()
            .find(|(method, left)| *method == verb && *left > 0)
        {
            gateway.1 -= 1;
            return ResponseTemplate::new(503).set_body_string("Service Unavailable");
        }
        let path = request.url.path();
        let body = || request.body_json::<serde_json::Value>().unwrap();
        let rule_id = path
            .strip_prefix("/api/secure/rules/")
            .and_then(|id| id.parse::<i64>().ok());
        match (verb, path, rule_id) {
            ("POST", "/api/secure/rules", _) => {
                let id = held.next_id;
                held.next_id += 1;
                let mut rule = stored(body());
                rule["id"] = id.into();
                rule["version"] = 1.into();
                held.rules.insert(id, rule.clone());
                ResponseTemplate::new(200).set_body_json(rule)
            }
            (_, _, Some(id)) => {
                let Some(rule) = held.rules.get(&id).cloned() else {
                    return ResponseTemplate::new(404)
                        .set_body_string(r#"{"message":"not found"}"#);
                };
                match verb {
                    "GET" => ResponseTemplate::new(200).set_body_json(rule),
                    "DELETE" => {
                        held.rules.remove(&id);
                        ResponseTemplate::new(200)
                    }
                    _ if held.stale_rules > 0 => {
                        held.stale_rules -= 1;
                        ResponseTemplate::new(409).set_body_string(r#"{"message":"stale"}"#)
                    }
                    _ if held.beaten > 0 => {
                        // Another writer took version 8 first: the update
                        // names a stale version, and is dropped.
                        held.beaten -= 1;
                        let mut kept = rule;
                        kept["version"] = 8.into();
                        held.rules.insert(id, kept.clone());
                        ResponseTemplate::new(200).set_body_json(kept)
                    }
                    _ => {
                        // Sysdig keeps a rule's name on update.
                        let mut taken = stored(body());
                        taken["name"] = rule["name"].clone();
                        taken["version"] = (rule["version"].as_i64().unwrap() + 1).into();
                        held.rules.insert(id, taken.clone());
                        ResponseTemplate::new(200).set_body_json(taken)
                    }
                }
            }
            ("GET", "/api/v2/policies", _) => {
                ResponseTemplate::new(200).set_body_json(serde_json::json!([held.policy]))
            }
            ("GET", "/api/v2/policies/7", _) => {
                ResponseTemplate::new(200).set_body_json(held.policy.clone())
            }
            ("PUT", "/api/v2/policies/7", _) => held.put_policy(body()),
            _ => ResponseTemplate::new(404).set_body_string(r#"{"message":"no route"}"#),
        }
    }
}

/// A clock that sleeps by moving its time, and records each sleep.
#[derive(Default)]
struct Recorded {
    now: std::sync::Mutex<std::time::Duration>,
    slept: std::sync::Mutex<Vec<std::time::Duration>>,
}

impl opentide_connectors::pace::Clock for Recorded {
    fn now(&self) -> std::time::Duration {
        *self.now.lock().unwrap()
    }

    fn sleep<'a>(
        &'a self,
        duration: std::time::Duration,
        _cancel: &'a CancellationToken,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<(), ConnectorError>> {
        *self.now.lock().unwrap() += duration;
        self.slept.lock().unwrap().push(duration);
        Box::pin(async { Ok(()) })
    }
}

/// What a run of *requests* through the platform's [`Deployer`] on *stand*
/// (setup naming `POLICY`) ended with, the requests sent and the clock's
/// sleeps; the requests share one tenant run (`begin`'s state).
fn run_on(stand: &Stand, requests: Vec<opentide_connectors::connector::DeployRequest>) -> RunOn {
    run_on_with(stand, TENANT_POLICIES, requests)
}

/// What [`run_on`] gives.
type RunOn = (
    Vec<
        Result<
            opentide_connectors::connector::DeployOutcome,
            opentide_connectors::connector::DeployError,
        >,
    >,
    Vec<wiremock::Request>,
    Vec<std::time::Duration>,
);

/// [`run_on`], on a tenant whose setup ends with *setup* (its `policies`).
fn run_on_with(
    stand: &Stand,
    setup: &str,
    requests: Vec<opentide_connectors::connector::DeployRequest>,
) -> (
    Vec<
        Result<
            opentide_connectors::connector::DeployOutcome,
            opentide_connectors::connector::DeployError,
        >,
    >,
    Vec<wiremock::Request>,
    Vec<std::time::Duration>,
) {
    let (rt, server) = stand.serve();
    let (tenant, http) = local_with(&server, setup);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let clock = Arc::new(Recorded::default());
    let platform = sysdig::Sysdig::with_clock(clock.clone());
    let deployer = platform.deployer().unwrap();
    let state = block_on(deployer.begin(cx)).unwrap().unwrap();
    let mut outcomes = Vec::new();
    for request in requests {
        let request = request.with_state(state.clone());
        outcomes.push(block_on(deployer.deploy(cx, &request)).unwrap());
    }
    let slept = clock.slept.lock().unwrap().clone();
    (
        outcomes,
        rt.block_on(server.received_requests()).unwrap(),
        slept,
    )
}

/// The requests' methods and paths.
fn sent(requests: &[wiremock::Request]) -> Vec<String> {
    requests
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

/// A create of the corpus rule, and an update or a disable of rule 42.
fn create() -> opentide_connectors::connector::DeployRequest {
    opentide_connectors::connector::DeployRequest::new(
        UUID.to_owned(),
        opentide_connectors::connector::Operation::Create,
        compiled("STAGING", None).1,
    )
}

fn update_of(status: &str, name: Option<&str>) -> opentide_connectors::connector::DeployRequest {
    let operation = if status == "DISABLED" {
        opentide_connectors::connector::Operation::Disable
    } else {
        opentide_connectors::connector::Operation::Update
    };
    opentide_connectors::connector::DeployRequest::new(
        "42".to_owned(),
        operation,
        compiled(status, name).1,
    )
}

/// B8: the policy is read by id just before its `PUT`, which carries the
/// `version` read, and read back after; the listing is the run's one.
#[test]
fn sysdig_a_policy_is_read_by_id_before_its_write_and_read_back_after() {
    let stand = Stand::new(&["Other rule"]);
    let (outcomes, requests, _) = run_on(&stand, vec![create()]);
    assert_eq!(
        outcomes[0].as_ref().unwrap().remote_id.as_deref(),
        Some("42")
    );
    assert_eq!(
        sent(&requests),
        [
            "POST /api/secure/rules",
            "GET /api/v2/policies",
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
        ]
    );
    let put: serde_json::Value = requests[3].body_json().unwrap();
    assert_eq!(put["version"], 2, "the version just read");
    assert_eq!(
        put["ruleNames"],
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );
}

/// B8: a join another writer undoes is read back missing, and written once
/// more from a fresh read; one undone twice is `sysdig_policy_write_conflict`,
/// the created rule still recorded.
#[test]
fn sysdig_a_policy_write_undone_meanwhile_is_tried_once_more_then_a_conflict() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.undone = 1);
    let (outcomes, requests, _) = run_on(&stand, vec![create()]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    let puts = sent(&requests)
        .iter()
        .filter(|line| *line == "PUT /api/v2/policies/7")
        .count();
    assert_eq!(puts, 2);
    let second: serde_json::Value = requests
        .iter()
        .filter(|request| request.method.as_str() == "PUT")
        .nth(1)
        .unwrap()
        .body_json()
        .unwrap();
    assert_eq!(
        second["version"], 4,
        "the second write reads the policy again"
    );
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );

    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.undone = 2);
    let (outcomes, requests, _) = run_on(&stand, vec![create()]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::POLICY_WRITE_CONFLICT);
    assert_eq!(
        error.failure.message,
        "update policy 'opentide managed detections': adding rule 'Sysdig Falco Rule' did not \
         hold after a retry (the policy read back without it): the policy is being changed on \
         the tenant meanwhile; deploy again"
    );
    assert_eq!(
        error.partial.as_ref().unwrap().remote_id.as_deref(),
        Some("42"),
        "the rule created is recorded"
    );
    assert_eq!(
        sent(&requests)
            .iter()
            .filter(|line| *line == "PUT /api/v2/policies/7")
            .count(),
        2
    );
}

/// A policy `PUT` answered `409` (the documented stale `version`) is read
/// and written once more.
#[test]
fn sysdig_a_policy_write_answered_409_is_read_and_written_again() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.stale_policies = 1);
    let (outcomes, requests, _) = run_on(&stand, vec![create()]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        sent(&requests)[2..],
        [
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
        ]
    );
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.stale_policies = 2);
    let (outcomes, _, _) = run_on(&stand, vec![create()]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::POLICY_WRITE_CONFLICT);
    assert!(
        error
            .failure
            .message
            .contains("(the tenant refused the version read (HTTP 409))"),
        "{}",
        error.failure.message
    );
}

/// A policy that already is as the deploy wants is read, not written.
#[test]
fn sysdig_a_policy_already_holding_the_rule_is_not_written() {
    let stand = Stand::new(&["Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    let (outcomes, requests, _) = run_on(&stand, vec![update_of("STAGING", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        sent(&requests),
        [
            "GET /api/secure/rules/42",
            "PUT /api/secure/rules/42",
            "GET /api/v2/policies",
            "GET /api/v2/policies/7",
        ]
    );
}

/// B9: a rule update the tenant answers `200` without applying (a stale
/// `version`), or `409`, is `sysdig_rule_write_dropped`, and no policy is
/// touched; an update the tenant takes, answered in its own form (no empty
/// `components`, a `details.description`), is not.
#[test]
fn sysdig_a_rule_update_the_tenant_drops_is_reported() {
    let stand = Stand::new(&["Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    stand.arm(|held| held.beaten = 1);
    let (outcomes, requests, _) = run_on(&stand, vec![update_of("STAGING", None)]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::RULE_WRITE_DROPPED);
    assert_eq!(error.failure.status, Some(200));
    assert_eq!(
        error.failure.message,
        "update rule 42: the tenant answered HTTP 200 without the update (its description, tags, \
         details.append, details.ruleType, details.condition.condition, details.output and \
         details.priority are not the ones sent): the rule changed on the tenant since it was \
         read; deploy again"
    );
    assert_eq!(
        sent(&requests),
        ["GET /api/secure/rules/42", "PUT /api/secure/rules/42"]
    );

    let stand = Stand::new(&["Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    stand.arm(|held| held.stale_rules = 1);
    let (outcomes, _, _) = run_on(&stand, vec![update_of("STAGING", None)]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::RULE_WRITE_DROPPED);
    assert_eq!(error.failure.status, Some(409));

    let stand = Stand::new(&["Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    let (outcomes, _, _) = run_on(&stand, vec![update_of("STAGING", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
}

/// B10: a `429` is sent again whatever the method, a `POST` and a `PUT`
/// included, after `Retry-After`, else `X-RateLimit-Reset`, else 5 s.
#[test]
fn sysdig_a_429_is_waited_out_on_every_method() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| {
        held.limits = vec![
            ("POST", 1, vec![("Retry-After", "2".to_owned())]),
            ("PUT", 1, vec![("X-RateLimit-Reset", "3".to_owned())]),
            ("GET", 1, Vec::new()),
        ];
    });
    let (outcomes, requests, slept) = run_on(&stand, vec![create()]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    let secs = |s| std::time::Duration::from_secs(s);
    assert_eq!(slept, [secs(2), secs(5), secs(3)]);
    assert_eq!(
        sent(&requests),
        [
            "POST /api/secure/rules",
            "POST /api/secure/rules",
            "GET /api/v2/policies",
            "GET /api/v2/policies",
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
        ]
    );
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );
}

/// A request still rate limited after three resends is `sysdig_rate_limited`:
/// sent four times, nothing created.
#[test]
fn sysdig_a_request_still_rate_limited_after_three_resends_fails() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.limits = vec![("POST", 4, Vec::new())]);
    let (outcomes, requests, slept) = run_on(&stand, vec![create()]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::RATE_LIMITED);
    assert_eq!(error.failure.status, Some(429));
    assert_eq!(
        error.failure.message,
        "create rule: still rate limited after 3 retries: Too many requests, retry in 5 seconds"
    );
    assert_eq!(requests.len(), 4);
    assert_eq!(slept, [std::time::Duration::from_secs(5); 3]);
}

/// B11: the policies are listed once for a tenant run, whatever its rules
/// do (a create, an update, a disable); every later read is by id. A request
/// without the run's state lists once for its own rule.
#[test]
fn sysdig_a_tenant_run_lists_the_policies_once() {
    let stand = Stand::new(&["Other rule"]);
    let (outcomes, requests, _) = run_on(
        &stand,
        vec![
            create(),
            update_of("STAGING", None),
            update_of("DISABLED", None),
        ],
    );
    for outcome in &outcomes {
        assert!(outcome.is_ok(), "{outcome:?}");
    }
    let listings = sent(&requests)
        .iter()
        .filter(|line| *line == "GET /api/v2/policies")
        .count();
    assert_eq!(listings, 1, "{:#?}", sent(&requests));
    assert_eq!(stand.rule_names(), serde_json::json!(["Other rule"]));

    // Without the run's state: one listing for the rule.
    let stand = Stand::new(&[]);
    stand.hold_rule(42, 7);
    let (outcome, requests) = {
        let (rt, server) = stand.serve();
        let (tenant, http) = local_with(&server, TENANT_POLICIES);
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let platform = sysdig::Sysdig::default();
        let request = update_of("DISABLED", None);
        let outcome = block_on(platform.deployer().unwrap().deploy(cx, &request)).unwrap();
        (outcome, rt.block_on(server.received_requests()).unwrap())
    };
    assert!(outcome.is_ok(), "{outcome:?}");
    assert_eq!(
        sent(&requests)
            .iter()
            .filter(|line| *line == "GET /api/v2/policies")
            .count(),
        1
    );
    assert_eq!(stand.rule_names(), serde_json::json!([]));
}

/// An unchanged rule, held in the tenant's own form (no `source` for
/// `syscall`, an upper-case priority, no empty `components`), is sent no
/// `PUT`; its policies are still reconciled.
#[test]
fn sysdig_an_unchanged_rule_is_sent_no_put() {
    let stand = Stand::new(&["Other rule"]);
    let mut held = stored(serde_json::from_slice(&compiled("STAGING", None).1).unwrap());
    held["id"] = 42.into();
    held["version"] = 7.into();
    held["details"].as_object_mut().unwrap().remove("source");
    let priority = held["details"]["priority"].as_str().unwrap().to_uppercase();
    held["details"]["priority"] = priority.into();
    stand.arm(|state| {
        state.rules.insert(42, held);
    });
    let (outcomes, requests, _) = run_on(&stand, vec![update_of("STAGING", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        sent(&requests),
        [
            "GET /api/secure/rules/42",
            "GET /api/v2/policies",
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
        ]
    );
}

/// A gateway's `503` to a `GET` is sent again after the standard backoff; a
/// `POST` is sent once, and its `503` fails the rule.
#[test]
fn sysdig_a_gateway_answer_resends_a_get_and_never_a_post() {
    let stand = Stand::new(&["Other rule"]);
    stand.hold_rule(42, 7);
    stand.arm(|held| held.gateway = vec![("GET", 1)]);
    let (outcomes, requests, slept) = run_on(&stand, vec![update_of("STAGING", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        sent(&requests)[..2],
        ["GET /api/secure/rules/42", "GET /api/secure/rules/42"]
    );
    assert_eq!(slept, [std::time::Duration::from_millis(500)]);

    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.gateway = vec![("POST", 1)]);
    let (outcomes, requests, slept) = run_on(&stand, vec![create()]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(error.failure.status, Some(503));
    assert_eq!(sent(&requests), ["POST /api/secure/rules"]);
    assert!(slept.is_empty());
}

/// A gateway that keeps answering `503` to a `GET`: three resends, then the
/// rule fails with the gateway's answer, not as rate limited.
#[test]
fn sysdig_a_read_a_gateway_keeps_refusing_fails_as_the_request() {
    let stand = Stand::new(&["Other rule"]);
    stand.hold_rule(42, 7);
    stand.arm(|held| held.gateway = vec![("GET", 4)]);
    let (outcomes, requests, slept) = run_on(&stand, vec![update_of("STAGING", None)]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(error.failure.status, Some(503));
    assert_eq!(requests.len(), 4);
    assert_eq!(slept.len(), 3);
}

/// A client prints its tenant and its policy listing, never its token.
#[test]
fn sysdig_a_client_prints_its_tenant() {
    let stand = Stand::new(&[]);
    let (_rt, server) = stand.serve();
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let index = sysdig::PolicyIndex::default();
    let printed = format!("{:?}", sysdig::Client::new(cx, &index));
    assert!(
        printed.starts_with("Client { tenant: \"staging\", policies: PolicyIndex"),
        "{printed}"
    );
    assert!(!printed.contains(TOKEN.1), "{printed}");
}

/// Specifications#138: a rule that dropped its last exception, or its
/// `minimum_engine_version`, is not unchanged though the body leaves both
/// out: the tenant's suppressing exception must not stay.
#[test]
fn sysdig_a_rule_that_dropped_its_exception_or_engine_version_is_updated() {
    for extra in [
        serde_json::json!({"exceptions": [{"name": "allow_bash", "fields": ["proc.name"], "comps": ["="], "values": [["bash"]]}]}),
        serde_json::json!({"minimumEngineVersion": 17}),
    ] {
        let stand = Stand::new(&["Sysdig Falco Rule"]);
        let mut held = stored(serde_json::from_slice(&compiled("STAGING", None).1).unwrap());
        held["id"] = 42.into();
        held["version"] = 7.into();
        for (key, value) in extra.as_object().unwrap() {
            held["details"][key] = value.clone();
        }
        stand.arm(|state| {
            state.rules.insert(42, held);
        });
        let (outcomes, requests, _) = run_on(&stand, vec![update_of("STAGING", None)]);
        assert!(outcomes[0].is_ok(), "{extra}: {:?}", outcomes[0]);
        assert!(
            sent(&requests).contains(&"PUT /api/secure/rules/42".to_owned()),
            "{extra}: {:#?}",
            sent(&requests)
        );
    }
}

/// A rename fails before any write until #3449 makes it a replacement: Sysdig
/// keeps a rule's name on update, and no policy is changed.
#[test]
fn sysdig_a_rename_fails_before_any_write() {
    let stand = Stand::new(&["Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    let (outcomes, requests, _) = run_on(
        &stand,
        vec![update_of("STAGING", Some("Sysdig Falco Rule (renamed)"))],
    );
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(
        error.failure.message,
        "update rule 42: the block names the rule 'Sysdig Falco Rule (renamed)', the tenant \
         holds it as 'Sysdig Falco Rule'; Sysdig keeps a rule's name on update, so a rename \
         needs a replacement, which opentide does not make yet (#3449); nothing was changed"
    );
    assert_eq!(sent(&requests), ["GET /api/secure/rules/42"]);
    assert_eq!(stand.rule_names(), serde_json::json!(["Sysdig Falco Rule"]));
}

/// A join writes the rule into `rules` as `{ruleName, enabled: true}`.
#[test]
fn sysdig_a_join_enables_the_rule_in_the_policy() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| {
        held.policy["rules"] = serde_json::json!([
            {"ruleName": "Other rule", "enabled": false},
            {"ruleName": "Sysdig Falco Rule", "enabled": false}
        ]);
    });
    let (outcomes, _, _) = run_on(&stand, vec![create()]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        stand.0.lock().unwrap().policy["rules"],
        serde_json::json!([
            {"ruleName": "Other rule", "enabled": false},
            {"ruleName": "Sysdig Falco Rule", "enabled": true}
        ])
    );
}

/// #3447: a block's policy ids travel as decimal text and are found by id
/// in the run's one listing; text that looks like a number but is no
/// canonical id is `sysdig_policy_id`, refused before any request.
#[test]
fn sysdig_a_policy_is_found_by_its_id_and_a_malformed_id_is_refused() {
    let stand = Stand::new(&["Other rule"]);
    let by_id = create().with_policies(Some(vec!["7".to_owned()]));
    let (outcomes, _, _) = run_on(&stand, vec![by_id]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );

    let stand = Stand::new(&["Other rule"]);
    let absent = create().with_policies(Some(vec!["8".to_owned()]));
    let (outcomes, _, _) = run_on(&stand, vec![absent]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert!(
        error
            .failure
            .message
            .starts_with("sysdig_policy_missing: no runtime policy with id 8"),
        "{}",
        error.failure.message
    );

    for refused in ["007", POLICY_NAME] {
        let stand = Stand::new(&["Other rule"]);
        let malformed = create().with_policies(Some(vec![refused.to_owned()]));
        let (outcomes, requests, _) = run_on(&stand, vec![malformed]);
        let error = outcomes[0].as_ref().unwrap_err();
        assert_eq!(error.failure.code, sysdig::POLICY_ID, "{refused}");
        assert!(requests.is_empty(), "{:?}", sent(&requests));
    }
}

/// sysdig-1.1, Policy resolution: a request that names no policies takes
/// the tenant setup's for the policy type of the rule's source (`falco` for
/// `syscall`), never another type's; with none of that type, a create or an
/// update would join no policy and is refused before any request
/// (`sysdig_policy_required`), as one that names none (`Some([])`) is. A
/// disable is not: it leaves its policies.
#[test]
fn sysdig_a_rule_takes_the_tenants_policies_of_its_sources_type() {
    let other_type = "policies = { awscloudtrail = [{ id = 7, name = \"opentide managed \
                      detections\" }] }";
    for request in [
        create(),
        update_of("STAGING", None),
        create().with_policies(Some(Vec::new())),
    ] {
        let stand = Stand::new(&["Other rule"]);
        stand.hold_rule(42, 7);
        let (outcomes, requests, _) = run_on_with(&stand, other_type, vec![request]);
        let error = outcomes[0].as_ref().unwrap_err();
        assert_eq!(error.failure.code, sysdig::POLICY_REQUIRED);
        assert!(
            error
                .failure
                .message
                .starts_with("sysdig_policy_required: the rule would join no Sysdig policy"),
            "{}",
            error.failure.message
        );
        assert!(requests.is_empty(), "{:#?}", sent(&requests));
        assert_eq!(stand.rule_names(), serde_json::json!(["Other rule"]));
    }
    let stand = Stand::new(&[]);
    stand.hold_rule(42, 7);
    let (outcomes, _, _) = run_on_with(&stand, other_type, vec![update_of("DISABLED", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);

    let stand = Stand::new(&["Other rule"]);
    let both = "policies = { awscloudtrail = [{ id = 8 }], falco = [{ id = 7, name = \
                \"opentide managed detections\" }] }";
    let (outcomes, _, _) = run_on_with(&stand, both, vec![create()]);
    let outcome = outcomes[0].as_ref().unwrap();
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );
    assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
}

/// sysdig-1.1, Tenant setup: a tenant setup label that is not the tenant's
/// name for the policy is `sysdig_policy_renamed`, a warning; the rule
/// still joins the policy, by its id. A request that names its own
/// policies is not checked against the setup's labels.
#[test]
fn sysdig_a_tenant_policy_renamed_on_the_tenant_is_a_warning() {
    let stand = Stand::new(&["Other rule"]);
    let stale = "policies = { falco = [{ id = 7, name = \"old label\" }] }";
    let (outcomes, _, _) = run_on_with(&stand, stale, vec![create()]);
    let outcome = outcomes[0].as_ref().unwrap();
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );
    let codes: Vec<&str> = outcome
        .warnings
        .iter()
        .map(|warning| warning.code.as_str())
        .collect();
    assert_eq!(codes, [sysdig::POLICY_RENAMED]);
    assert_eq!(
        outcome.warnings[0].message,
        "policy 7 is named 'opentide managed detections' on tenant staging, not 'old label' \
         as the tenant setup labels it; it is still addressed by its id"
    );

    let stand = Stand::new(&["Other rule"]);
    let own = create().with_policies(Some(vec![POLICY.to_owned()]));
    let (outcomes, _, _) = run_on_with(&stand, stale, vec![own]);
    assert!(outcomes[0].as_ref().unwrap().warnings.is_empty());

    // Two rules of the run: the label is reported once, on the first.
    let stand = Stand::new(&["Other rule"]);
    stand.hold_rule(42, 7);
    let (outcomes, _, _) = run_on_with(&stand, stale, vec![create(), update_of("STAGING", None)]);
    let counted: Vec<usize> = outcomes
        .iter()
        .map(|outcome| outcome.as_ref().unwrap().warnings.len())
        .collect();
    assert_eq!(counted, [1, 0]);
}

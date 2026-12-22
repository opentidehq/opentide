//! Sysdig against its cassette (`tests/cassettes/sysdig/deploy.json`, recorded
//! by `examples/sysdig_client.rs` since #3450; the Python deployer recorded it
//! before): the tide corpus's Falco rule, compiled here by `opentide-compile`
//! (its macros and lists expanded into the condition), goes through the same
//! eleven steps as the client, and every request is the client's, in order (a
//! JSON body as the same data); each step changes deployment state as
//! opentide 0.23.0's did.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use std::path::PathBuf;
use std::sync::Arc;

use cassette_support::{repo, tenant};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, Rule, sysdig as compile};
use opentide_connectors::connector::{Deployer as _, TenantContext};
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{
    self, Action, IdChange, RuleDeploy, RuleOutcome, Warning, deploy_rule,
};
use opentide_connectors::{ConnectorError, Platform};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::state::sysdig::Recorded as Binding;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
use tokio_util::sync::CancellationToken;

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");
const UUID: &str = "00000000-0000-4000-8003-0000005d1a90";
/// The tenant's policy, by id as a request names it, and its name.
const POLICY: &str = "7";
const POLICY_NAME: &str = "opentide managed detections";
/// The tenant setup listing `POLICY`, a `falco` policy on the tenant.
const TENANT_POLICIES: &str = "policies = [{ id = 7, name = \"opentide managed detections\" }]";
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
        by_type: None,
        recorded: None,
        recreate_refusal: None,
    }
}

/// A clean outcome of the corpus rule, recording it in *policies*
/// (resolved from the policy named, whose id is 7 on the tenant), with the
/// writes that *landed*.
fn ok(state: IdChange, policies: Option<&[i64]>, landed: &[&str]) -> RuleOutcome {
    ok_named("Sysdig Falco Rule", state, policies, landed)
}

/// [`ok`] for the rule named *name*.
fn ok_named(name: &str, state: IdChange, policies: Option<&[i64]>, landed: &[&str]) -> RuleOutcome {
    RuleOutcome {
        state,
        binding: policies.map(|policies| Binding::new(name, policies)),
        warnings: Vec::new(),
        failure: None,
        replaces: None,
        landed: landed.iter().map(|write| (*write).to_owned()).collect(),
        gone: false,
    }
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
#[expect(
    clippy::too_many_lines,
    reason = "the cassette's eleven steps, read in the order they are recorded"
)]
fn sysdig_deploy_sends_the_documented_requests() {
    // The delete of rule 43 reads it first, to tell it held from gone
    // (#3849), which the recorded run did not: its read, as the tenant
    // answered it before (interaction 21), goes before the delete's policy
    // listing (27).
    let mut cassette = cassette_support::cassette("sysdig/deploy");
    let read = cassette.interactions[21].clone();
    assert_eq!(
        (
            read.request.method.as_str(),
            cassette.interactions[28].request.method.as_str()
        ),
        ("GET", "DELETE")
    );
    assert!(read.request.url.ends_with("/api/secure/rules/43"));
    cassette.interactions.insert(27, read);
    let replay = cassette_support::replay_cassette(cassette, &[TOKEN]);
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
    let renamed_name = "Sysdig Falco Rule (renamed)";
    let renamed = Some(renamed_name);

    // Created, recorded, then added to the tenant's policy.
    assert_eq!(
        deploy(step(Action::Create, "STAGING", None, &[POLICY])).unwrap(),
        ok(
            IdChange::Record("42".to_owned()),
            Some(&[7]),
            &[
                "rule 42 created",
                "joined policy 7 ('opentide managed detections')"
            ]
        )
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
        ok(IdChange::Keep, Some(&[7]), &["rule 42 updated"])
    );
    // Renamed: Sysdig keeps a rule's name on update, so the rule is
    // replaced (#3449): the new name checked free, rule 43 created and added
    // to the policy, then rule 42 taken out of it and deleted.
    assert_eq!(
        deploy(step(update("42"), "STAGING", renamed, &[POLICY])).unwrap(),
        ok_named(
            renamed_name,
            IdChange::Record("43".to_owned()),
            Some(&[7]),
            &[
                "rule 43 created",
                "joined policy 7 ('opentide managed detections')",
                "left policy 7 ('opentide managed detections')",
                "rule 42 deleted"
            ]
        )
    );
    // Disabled: out of the policy.
    assert_eq!(
        deploy(step(update("43"), "DISABLED", renamed, &[POLICY])).unwrap(),
        ok_named(
            renamed_name,
            IdChange::Keep,
            Some(&[]),
            &[
                "rule 43 updated",
                "left policy 7 ('opentide managed detections')"
            ]
        )
    );
    // Deleted: forgotten.
    assert_eq!(
        deploy(step(
            Action::Delete("43".to_owned()),
            "REMOVED",
            renamed,
            &[POLICY]
        ))
        .unwrap(),
        ok(IdChange::Forget, None, &["rule 43 deleted"])
    );
    // The recorded rule is gone: created again, with a warning.
    let recreated = deploy(step(update("43"), "STAGING", None, &[POLICY])).unwrap();
    assert_eq!(recreated.state, IdChange::Record("44".to_owned()));
    assert_eq!(
        recreated.warnings,
        [Warning {
            event: "sysdig_rule_recreated",
            detail: "the recorded rule no longer exists on the tenant; creating it again"
                .to_owned(),
        }]
    );
    assert_eq!(recreated.failure, None);
    // Gone, and to be disabled: forgotten, with a warning.
    let forgotten = deploy(step(update("99"), "DISABLED", None, &[POLICY])).unwrap();
    assert_eq!(forgotten.state, IdChange::Forget);
    assert_eq!(forgotten.warnings[0].event, "sysdig_rule_missing");
    // Its name taken (by rule 44, created again): refused before any write.
    let taken = deploy(step(Action::Create, "STAGING", None, &[POLICY])).unwrap();
    assert_eq!(taken.state, IdChange::Keep);
    assert_eq!(taken.landed, Vec::<String>::new());
    let failure = taken.failure.unwrap();
    assert_eq!(failure.code, sysdig::RULE_NAME_TAKEN);
    assert_eq!(
        failure.message,
        "preflight on tenant staging: the rule name 'Sysdig Falco Rule' is taken by rule 44; \
         nothing was written. Rename the block's rule, or, if that rule is this one, record \
         its id in deployment state"
    );
    // A policy the tenant lacks: refused before any write, nothing created.
    let missing = deploy(step(Action::Create, "STAGING", None, &[POLICY, "99"])).unwrap();
    assert_eq!(missing.state, IdChange::Keep);
    let failure = missing.failure.unwrap();
    assert_eq!(failure.code, sysdig::POLICY_MISSING);
    assert_eq!(
        failure.message,
        "preflight on tenant staging: policy 99 is not on the tenant; nothing \
         was written. Name a policy of the tenant that has the type the rule's source joins \
         and that Sysdig does not manage, in the block's or the tenant's policies"
    );
    // A rule Sysdig's server-side validation refuses: nothing recorded.
    let rejected = deploy(step(
        Action::Create,
        "STAGING",
        Some("Rejected rule"),
        &[POLICY],
    ))
    .unwrap();
    assert_eq!(rejected.state, IdChange::Keep);
    let failure = rejected.failure.unwrap();
    assert_eq!(failure.code, sysdig::RULE_INVALID);
    assert_eq!(failure.status, Some(400));
    assert_eq!(
        failure.message,
        "create rule: Sysdig refused the rule (HTTP 400): Error parsing condition: unexpected \
         token at position 12"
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
/// for a block that names none: the cassette's first step, the preflight,
/// the create and the policy update, request for request.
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
/// `opentide deploy` warns `sysdig_rule_recreated`. The rule bound in
/// deployment state does not take its own name (sysdig-1.1, Preflight).
#[test]
fn sysdig_the_generic_deployer_reports_a_rule_created_again() {
    use wiremock::matchers::{method, path, query_param};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .and(query_param("name", "Sysdig Falco Rule"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"[{"id": 42, "name": "Sysdig Falco Rule", "details": {"append": false}}]"#,
            ))
            .expect(1)
            .mount(&server)
            .await;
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
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    // Policy 7 holds the rule's name already: the recreated rule is in it.
    holding_policy_7(&rt, &server, &body);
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
        let (_, body, _) = compiled("STAGING", None);
        holding_policy_7(&rt, &server, &body);
        rt.block_on(async {
            wiremock::Mock::given(method("GET"))
                .and(path("/api/secure/rules/groups"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
                .mount(&server)
                .await;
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

/// A create Sysdig takes, then a policy it cannot read: the rule fails as a
/// partial deploy (B16) with Sysdig's status, and keeps the new id to record
/// (its `sysdig_rule_created` event); refused credentials fail the tenant
/// (`sysdig_tenant_unauthorized`).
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
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"[{"id": 7, "name": "opentide managed detections", "type": "falco"}]"#,
            ))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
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
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL);
    assert_eq!(error.failure.field("cause"), Some(sysdig::REQUEST_FAILED));
    assert_eq!(
        error.failure.message,
        "applied: rule 43 created; not applied (sysdig_request_failed): read policy 'opentide \
         managed detections': HTTP 500: down; the next deploy finishes it"
    );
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
    assert_eq!(refused.failure.code, sysdig::TENANT_UNAUTHORIZED);
    assert_eq!(refused.partial, None);
}

/// A create Sysdig takes, then a refused token on the policy join (the
/// #3449 session's find): the rule is on the tenant, so its id is kept, and
/// the rule fails as a partial deploy whose cause is the tenant's code, not
/// as the tenant with the id dropped.
#[test]
fn sysdig_a_token_refused_after_a_create_keeps_the_created_id() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Operation};
    use wiremock::matchers::{method, path};
    for status in [401_u16, 403] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(async {
            wiremock::Mock::given(method("GET"))
                .and(path("/api/v2/policies"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                    r#"[{"id": 7, "name": "opentide managed detections", "type": "falco"}]"#,
                ))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("GET"))
                .and(path("/api/secure/rules/groups"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("POST"))
                .and(path("/api/secure/rules"))
                .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#))
                // Once through the generic deployer, once through the rule API.
                .expect(2)
                .mount(&server)
                .await;
            wiremock::Mock::given(method("GET"))
                .and(path("/api/v2/policies/7"))
                .respond_with(wiremock::ResponseTemplate::new(status).set_body_string("no"))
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
        let request = DeployRequest::new("", Operation::Create, body)
            .with_policies(Some(vec!["7".to_owned()]));
        let error = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
            .unwrap()
            .unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status}");
        assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL, "{status}");
        assert_eq!(
            error.failure.field("cause"),
            Some(sysdig::TENANT_UNAUTHORIZED),
            "{status}"
        );
        assert!(
            error.failure.message.starts_with(
                "applied: rule 43 created; not applied (sysdig_tenant_unauthorized): "
            ),
            "{}",
            error.failure.message
        );
        assert_eq!(
            error
                .partial
                .as_deref()
                .and_then(|partial| partial.remote_id.as_deref()),
            Some("43"),
            "the created rule's id reaches deployment state"
        );
        // Through the rule API too: the outcome, not the tenant's error.
        let rule = step(Action::Create, "STAGING", None, &["7"]);
        let outcome = block_on(async { deploy_rule(cx, &rule).await });
        let outcome = outcome.unwrap().unwrap();
        assert_eq!(outcome.state, IdChange::Record("43".to_owned()));
        assert_eq!(
            outcome.failure.map(|failure| failure.code),
            Some(sysdig::TENANT_UNAUTHORIZED)
        );
    }
}

/// Sysdig refuses a policy join of a rule its type does not run with `400
/// refers to a rule that does not exist` (sysdig-1.1, Error bodies): that is
/// `sysdig_policy_type_mismatch`, here the cause of a partial deploy since the
/// rule was created; any other refusal of the policy write is not.
#[test]
fn sysdig_a_policy_join_sysdig_refuses_as_unknown_is_a_type_mismatch() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    use wiremock::matchers::{method, path};
    for (status, message, cause) in [
        (
            400_u16,
            "Policy refers to a rule that does not exist: Sysdig Falco Rule",
            sysdig::POLICY_TYPE_MISMATCH,
        ),
        (
            400,
            "The field 'version' is invalid",
            sysdig::REQUEST_FAILED,
        ),
        (
            422,
            "Policy refers to a rule that does not exist: Sysdig Falco Rule",
            sysdig::REQUEST_FAILED,
        ),
    ] {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(wiremock::MockServer::start());
        rt.block_on(async {
            wiremock::Mock::given(method("GET"))
                .and(path("/api/v2/policies"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                    r#"[{"id": 7, "name": "opentide managed detections", "type": "falco"}]"#,
                ))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("GET"))
                .and(path("/api/secure/rules/groups"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("POST"))
                .and(path("/api/secure/rules"))
                .respond_with(
                    wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#),
                )
                .mount(&server)
                .await;
            wiremock::Mock::given(method("GET"))
                .and(path("/api/v2/policies/7"))
                .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                    r#"{"id": 7, "name": "opentide managed detections", "type": "falco", "version": 3, "ruleNames": []}"#,
                ))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("PUT"))
                .and(path("/api/v2/policies/7"))
                .respond_with(
                    wiremock::ResponseTemplate::new(status)
                        .set_body_string(format!(r#"{{"message": "{message}"}}"#)),
                )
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
        let request = DeployRequest::new("", Operation::Create, body)
            .with_policies(Some(vec!["7".to_owned()]));
        let error = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
            .unwrap()
            .unwrap_err();
        assert_eq!(
            error.failure.code,
            sysdig::DEPLOY_PARTIAL,
            "{status} {message}"
        );
        assert_eq!(
            error.failure.field("cause"),
            Some(cause),
            "{status} {message}"
        );
        assert_eq!(error.failure.status, Some(status));
        if cause == sysdig::POLICY_TYPE_MISMATCH {
            assert!(
                error.failure.message.ends_with(
                    "update policy 'opentide managed detections': HTTP 400: Policy refers to a \
                     rule that does not exist: Sysdig Falco Rule: the rule's source does not \
                     join this policy's type, or the rule was deleted meanwhile; the next deploy \
                     finishes it"
                ),
                "{}",
                error.failure.message
            );
        }
    }
}

/// A tenant that cannot be reached stops with `sysdig_tenant_unreachable`
/// (sysdig-1.1, Failure handling), before anything is written.
#[test]
fn sysdig_an_unreachable_tenant_is_sysdig_tenant_unreachable() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Operation};
    // A port nothing listens on: the connection is refused at once. Port 1,
    // which no server of a test running at the same time can take (below
    // every ephemeral range), as a port bound and released can be (#3749).
    let url = "http://127.0.0.1:1";
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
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
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request =
        DeployRequest::new("", Operation::Create, body).with_policies(Some(vec!["7".to_owned()]));
    let error = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, sysdig::TENANT_UNREACHABLE);
    assert_eq!(error.partial, None);
}

/// #3451's review: a policy the rule joins that is switched off on the
/// tenant is the warning `sysdig_policy_disabled`; the rule still deploys
/// and joins it. A rule to disable, which leaves it, is not warned.
#[test]
fn sysdig_a_disabled_policy_is_a_warning_and_the_rule_deploys() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.policy["enabled"] = false.into());
    let (outcomes, requests, _) = run_on(&stand, vec![create()]);
    let done = outcomes[0].as_ref().unwrap();
    assert_eq!(done.remote_id.as_deref(), Some("42"));
    assert_eq!(
        done.warnings,
        [opentide_connectors::connector::DeployWarning::new(
            "sysdig_policy_disabled",
            "policy 7 ('opentide managed detections') is disabled on tenant staging: the rule \
             joins it, but raises no event there until the policy is enabled",
        )]
    );
    assert!(sent(&requests).contains(&"POST /api/secure/rules".to_owned()));
    assert_eq!(
        stand.rule_names(),
        serde_json::json!(["Other rule", "Sysdig Falco Rule"])
    );

    let stand = Stand::new(&["Sysdig Falco Rule"]);
    stand.hold_rule(42, 7);
    stand.arm(|held| held.policy["enabled"] = false.into());
    let (outcomes, _, _) = run_on(&stand, vec![update_of("DISABLED", None)]);
    assert_eq!(
        outcomes[0].as_ref().unwrap().warnings,
        Vec::new(),
        "a rule to disable leaves the policy"
    );
}

/// The raw `200` a stand-in tenant answers *request* (`VERB /path`) with:
/// the policy listing holds policy 7, which the rule names (#3448); any
/// other read (the name check) is an empty list.
fn raw_answer(request: &str) -> Vec<u8> {
    let body = if request.starts_with("GET /api/v2/policies") {
        r#"[{"id": 7, "name": "p7", "type": "falco", "enabled": true, "isDefault": false, "templateId": 0, "version": 1, "ruleNames": [], "rules": []}]"#
    } else {
        "[]"
    };
    format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\
         Connection: close\r\n\r\n{body}",
        body.len()
    )
    .into_bytes()
}

/// A tenant that reads a whole request and drops the connection on a
/// `POST`, answering the name check first: Rust's raw TCP, so the transport
/// sees the connection close once the request was sent.
fn dropping_tenant() -> (String, std::thread::JoinHandle<Vec<String>>) {
    use std::io::{BufRead, BufReader, Read, Write};
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let served = std::thread::spawn(move || {
        let mut seen = Vec::new();
        for stream in listener.incoming().take(3) {
            let mut stream = stream.unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            let mut length = 0;
            loop {
                let mut header = String::new();
                reader.read_line(&mut header).unwrap();
                if header.trim().is_empty() {
                    break;
                }
                if let Some(value) = header.to_ascii_lowercase().strip_prefix("content-length:") {
                    length = value.trim().parse().unwrap();
                }
            }
            let mut body = vec![0; length];
            reader.read_exact(&mut body).unwrap();
            let request = line
                .split_whitespace()
                .take(2)
                .collect::<Vec<_>>()
                .join(" ");
            if request.starts_with("POST") {
                // The whole request was read: drop it unanswered.
                seen.push(request);
                drop(stream);
                break;
            }
            stream.write_all(&raw_answer(&request)).unwrap();
            seen.push(request);
        }
        seen
    });
    (url, served)
}

/// #3451's review: a create whose connection drops after the request was
/// sent may have been taken, so it is `sysdig_create_unconfirmed` (never
/// sent again), not the tenant's `sysdig_tenant_unreachable`.
#[test]
fn sysdig_a_create_whose_connection_drops_after_sending_is_unconfirmed() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Operation};
    let (url, served) = dropping_tenant();
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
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
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request = DeployRequest::new("", Operation::Create, body).with_policy_ids([7]);
    let error = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule, "{error:?}");
    assert_eq!(error.failure.code, sysdig::CREATE_UNCONFIRMED, "{error:?}");
    assert!(
        error
            .failure
            .message
            .starts_with("create rule: no answer ("),
        "{}",
        error.failure.message
    );
    assert_eq!(
        served.join().unwrap(),
        [
            "GET /api/v2/policies",
            "GET /api/secure/rules/groups?name=Sysdig+Falco+Rule",
            "POST /api/secure/rules"
        ],
        "the create was sent once"
    );
}

/// A create that never left (the tenant stopped listening after the name
/// check: the connection is refused) took nothing, so it is the tenant's
/// `sysdig_tenant_unreachable`, not an unconfirmed create.
#[test]
fn sysdig_a_create_that_never_left_is_the_tenant_unreachable() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Operation};
    use std::io::{BufRead, BufReader, Write};
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let served = std::thread::spawn(move || {
        // The policy listing, then the name check.
        let mut listener = Some(listener);
        for answered in 0..2 {
            let Some(open) = listener.as_ref() else { break };
            let (mut stream, _) = open.accept().unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut request = String::new();
            reader.read_line(&mut request).unwrap();
            loop {
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                if line.trim().is_empty() {
                    break;
                }
            }
            // The listener closes before the name check is answered, so the
            // create that follows that answer is always refused. Closed any
            // later, the create's connection can land in the backlog first
            // and be reset instead, which may have carried the request.
            if answered == 1 {
                listener = None;
            }
            stream.write_all(&raw_answer(&request)).unwrap();
        }
    });
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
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
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request = DeployRequest::new("", Operation::Create, body).with_policy_ids([7]);
    let deployed = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await });
    served.join().unwrap();
    let error = deployed.unwrap().unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant, "{error:?}");
    assert_eq!(error.failure.code, sysdig::TENANT_UNREACHABLE, "{error:?}");
}

/// Ctrl-C after a create: the created id is kept, and the partial deploy's
/// cause is `interrupted`, not a request that failed.
#[test]
fn sysdig_an_interrupt_after_a_create_keeps_the_id_and_says_interrupted() {
    use opentide_connectors::connector::{DeployRequest, Operation};
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let cancel = CancellationToken::new();
    let pressed = cancel.clone();
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"[{"id": 7, "name": "opentide managed detections", "type": "falco"}]"#,
            ))
            .mount(&server)
            .await;
        mount_groups(&server).await;
        wiremock::Mock::given(method("POST"))
            .and(path("/api/secure/rules"))
            .respond_with(wiremock::ResponseTemplate::new(201).set_body_string(r#"{"id": 43}"#))
            .mount(&server)
            .await;
        // Ctrl-C while the policy is read.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
            .respond_with(move |_: &wiremock::Request| {
                pressed.cancel();
                wiremock::ResponseTemplate::new(200)
                    .set_delay(std::time::Duration::from_secs(5))
                    .set_body_string("{}")
            })
            .mount(&server)
            .await;
    });
    let (tenant, http) = local(&server);
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let (_, body, _) = compiled("STAGING", None);
    let request =
        DeployRequest::new("", Operation::Create, body).with_policies(Some(vec!["7".to_owned()]));
    let error = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL, "{error:?}");
    assert_eq!(error.failure.field("cause"), Some("interrupted"));
    assert_eq!(
        error
            .partial
            .as_deref()
            .and_then(|partial| partial.remote_id.as_deref()),
        Some("43")
    );
}

/// The preflight's name check on a stand-in: no rule holds the name.
async fn mount_groups(server: &wiremock::MockServer) {
    use wiremock::matchers::{method, path};
    wiremock::Mock::given(method("GET"))
        .and(path("/api/secure/rules/groups"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
        .mount(server)
        .await;
}

/// #3451's review: a rule update that landed, then a token refused on the
/// policy read, is the rule's partial deploy (the update kept in what was
/// applied), not the tenant's failure with nothing said of the update.
#[test]
fn sysdig_a_token_refused_after_an_update_landed_is_a_partial_deploy() {
    use opentide_connectors::connector::{DeployRequest, DeployScope, Operation};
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
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(
                r#"[{"id": 7, "name": "opentide managed detections", "type": "falco"}]"#,
            ))
            .mount(&server)
            .await;
        wiremock::Mock::given(method("PUT"))
            .and(path("/api/secure/rules/42"))
            .respond_with(|request: &wiremock::Request| {
                // Taken: the body sent, at a higher version.
                let mut taken: serde_json::Value = request.body_json().unwrap();
                taken["version"] = 8.into();
                wiremock::ResponseTemplate::new(200).set_body_json(taken)
            })
            .expect(1)
            .mount(&server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string("expired"))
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
        DeployRequest::new("42", Operation::Update, body).with_policies(Some(vec!["7".to_owned()]));
    let error = block_on(async { sysdig::Sysdig::default().deploy(cx, &request).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule, "{error:?}");
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL);
    assert_eq!(
        error.failure.field("cause"),
        Some(sysdig::TENANT_UNAUTHORIZED)
    );
    assert!(
        error
            .failure
            .message
            .starts_with("applied: rule 42 updated; not applied (sysdig_tenant_unauthorized): "),
        "{}",
        error.failure.message
    );
    rt.block_on(server.verify());
}

/// A token refused before anything was written fails the tenant, with
/// nothing to record.
#[test]
fn sysdig_a_token_refused_before_any_write_fails_the_tenant() {
    use wiremock::matchers::method;
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(method("GET"))
            .respond_with(wiremock::ResponseTemplate::new(401).set_body_string("no"))
            .mount(&server),
    );
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let refused =
        block_on(async { deploy_rule(cx, &step(Action::Create, "STAGING", None, &["7"])).await })
            .unwrap();
    assert!(
        matches!(refused, Err(ConnectorError::Refused { .. })),
        "{refused:?}"
    );
}

/// The cassette's first step: the preflight (the policies listed, the name
/// looked up), the create, the policy read by id, written to take the rule,
/// and read back.
fn cassette_first_step() -> opentide_cassette::Cassette {
    let full = cassette_support::cassette("sysdig/deploy");
    opentide_cassette::Cassette::new(
        &full.scenario,
        full.recorded_from,
        full.interactions[..6].to_vec(),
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
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let (_, body, _) = compiled("STAGING", None);
    // The policy the recreated rule is in, mounted before the catch-all.
    holding_policy_7(&rt, &server, &body);
    rt.block_on(async {
        // The preflight's name check: no rule holds the name.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .mount(&server)
            .await;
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
    });
    let (tenant, http) = local(&server);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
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
            request.method.as_str() == "GET"
                && request.url.path() != "/api/secure/rules/groups"
                && !request.url.path().starts_with("/api/v2/policies")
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
            ("GET", "/api/secure/rules/groups", _) => {
                // The rules of the name asked, matched as written.
                let name = request
                    .url
                    .query_pairs()
                    .find(|(key, _)| key == "name")
                    .map(|(_, value)| value.into_owned())
                    .unwrap_or_default();
                let named: Vec<serde_json::Value> = held
                    .rules
                    .values()
                    .filter(|rule| rule["name"] == name.as_str())
                    .cloned()
                    .collect();
                ResponseTemplate::new(200).set_body_json(named)
            }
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
            // Preflight: the policy (listed once), then the name.
            "GET /api/v2/policies",
            "GET /api/secure/rules/groups",
            "POST /api/secure/rules",
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
        ]
    );
    assert_eq!(
        requests[1].url.query(),
        Some("name=Sysdig+Falco+Rule"),
        "the name asked, as written"
    );
    let put: serde_json::Value = requests[4].body_json().unwrap();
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
    // B16: the create landed and the join did not, a partial deploy whose
    // cause is the conflict.
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL);
    assert_eq!(
        error.failure.message,
        "applied: rule 42 created; not applied (sysdig_policy_write_conflict): update policy \
         'opentide managed detections': adding rule 'Sysdig Falco Rule' did not hold after a \
         retry (the policy read back without it): the policy is being changed on the tenant \
         meanwhile; deploy again; the next deploy finishes it"
    );
    assert!(
        error
            .failure
            .fields
            .contains(&("cause".to_owned(), sysdig::POLICY_WRITE_CONFLICT.to_owned())),
        "{:?}",
        error.failure.fields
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
        sent(&requests)[3..],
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
    assert_eq!(error.failure.code, sysdig::DEPLOY_PARTIAL);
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
            // The run's one listing, read when the tenant begins: its
            // listed policies are checked, and the rule's are chosen by type.
            "GET /api/v2/policies",
            "GET /api/secure/rules/42",
            "PUT /api/secure/rules/42",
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
        [
            "GET /api/v2/policies",
            "GET /api/secure/rules/42",
            "PUT /api/secure/rules/42"
        ]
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
    assert_eq!(slept, [secs(5), secs(2), secs(3)]);
    assert_eq!(
        sent(&requests),
        [
            "GET /api/v2/policies",
            "GET /api/v2/policies",
            "GET /api/secure/rules/groups",
            "POST /api/secure/rules",
            "POST /api/secure/rules",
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
    assert_eq!(
        sent(&requests)
            .iter()
            .filter(|line| *line == "POST /api/secure/rules")
            .count(),
        4
    );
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
            "GET /api/v2/policies",
            "GET /api/secure/rules/42",
            "GET /api/v2/policies/7",
            "PUT /api/v2/policies/7",
            "GET /api/v2/policies/7",
        ]
    );
}

/// A gateway's `503` to a `GET` is sent again after the standard backoff; a
/// `POST` is sent once, and its `503` fails the rule as an unconfirmed create
/// (sysdig-1.1, Failure handling): Sysdig may have created it.
#[test]
fn sysdig_a_gateway_answer_resends_a_get_and_never_a_post() {
    let stand = Stand::new(&["Other rule"]);
    stand.hold_rule(42, 7);
    stand.arm(|held| held.gateway = vec![("GET", 1)]);
    let (outcomes, requests, slept) = run_on(&stand, vec![update_of("STAGING", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
    assert_eq!(
        sent(&requests)[..2],
        ["GET /api/v2/policies", "GET /api/v2/policies"]
    );
    assert_eq!(slept, [std::time::Duration::from_millis(500)]);

    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.gateway = vec![("POST", 1)]);
    let (outcomes, requests, slept) = run_on(&stand, vec![create()]);
    let error = outcomes[0].as_ref().unwrap_err();
    assert_eq!(error.failure.code, sysdig::CREATE_UNCONFIRMED);
    assert_eq!(error.failure.status, Some(503));
    assert_eq!(
        error.failure.message,
        "create rule: HTTP 503: Service Unavailable; Sysdig may have created the rule, so it is \
         not sent again. If it did, the next create of this name fails with \
         sysdig_rule_name_taken: delete that rule in Sysdig, or record its id in deployment \
         state"
    );
    assert_eq!(
        error
            .partial
            .as_deref()
            .and_then(|partial| partial.remote_id.as_deref()),
        None,
        "nothing to record"
    );
    assert_eq!(
        sent(&requests),
        [
            "GET /api/v2/policies",
            "GET /api/secure/rules/groups",
            "POST /api/secure/rules"
        ]
    );
    assert!(slept.is_empty());
}

/// A gateway that keeps answering `503` to a `GET`: three resends, then the
/// rule fails with the gateway's answer, not as rate limited.
#[test]
fn sysdig_a_read_a_gateway_keeps_refusing_fails_as_the_request() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.gateway = vec![("GET", 4)]);
    let (rt, server) = stand.serve();
    let (tenant, http) = local_with(&server, TENANT_POLICIES);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let clock = Arc::new(Recorded::default());
    let platform = sysdig::Sysdig::with_clock(clock.clone());
    // The tenant's listing is read as the run begins: the tenant fails with
    // the gateway's answer.
    let error = block_on(platform.deployer().unwrap().begin(cx))
        .unwrap()
        .unwrap_err();
    assert_eq!(error.failure.code, sysdig::REQUEST_FAILED);
    assert_eq!(error.failure.status, Some(503));
    assert_eq!(rt.block_on(server.received_requests()).unwrap().len(), 4);
    assert_eq!(clock.slept.lock().unwrap().len(), 3);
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
    assert_eq!(error.failure.code, sysdig::POLICY_MISSING);
    assert_eq!(
        error.failure.message,
        "preflight on tenant staging: policy 8 is not on the tenant; nothing was written. Name \
         a policy of the tenant that has the type the rule's source joins and that Sysdig does \
         not manage, in the block's or the tenant's policies"
    );

    for refused in ["007", POLICY_NAME] {
        let stand = Stand::new(&["Other rule"]);
        let malformed = create().with_policies(Some(vec![refused.to_owned()]));
        let (outcomes, requests, _) = run_on(&stand, vec![malformed]);
        let error = outcomes[0].as_ref().unwrap_err();
        assert_eq!(error.failure.code, sysdig::POLICY_ID, "{refused}");
        // Only the run's listing is read: nothing is written.
        assert!(
            requests
                .iter()
                .all(|request| request.method.as_str() == "GET"),
            "{:?}",
            sent(&requests)
        );
    }
}

/// sysdig-1.1, Policy resolution: a request that names no policies takes the
/// tenant setup's listed policies whose type on the tenant is the policy type
/// of the rule's source (`falco` for `syscall`), never another type's; with
/// none of that type, a create or an update would join no policy and is
/// refused before any write (`sysdig_policy_required`), as one that names
/// none (`Some([])`) is. A disable is not: it leaves its policies.
#[test]
fn sysdig_a_rule_takes_the_tenants_listed_policies_of_its_sources_type() {
    let listed = "policies = [{ id = 7, name = \"opentide managed detections\" }]";
    for request in [
        create(),
        update_of("STAGING", None),
        create().with_policies(Some(Vec::new())),
    ] {
        let stand = Stand::new(&["Other rule"]);
        stand.arm(|held| held.policy["type"] = "awscloudtrail".into());
        stand.hold_rule(42, 7);
        let (outcomes, requests, _) = run_on_with(&stand, listed, vec![request]);
        let error = outcomes[0].as_ref().unwrap_err();
        assert_eq!(error.failure.code, sysdig::POLICY_REQUIRED);
        assert!(
            error.failure.message.starts_with(
                "sysdig_policy_required: the rule 'Sysdig Falco Rule' names no runtime policy"
            ),
            "{}",
            error.failure.message
        );
        // Only reads: no rule or policy is written.
        assert!(
            requests
                .iter()
                .all(|request| request.method.as_str() == "GET"),
            "{:#?}",
            sent(&requests)
        );
        assert_eq!(stand.rule_names(), serde_json::json!(["Other rule"]));
    }
    let stand = Stand::new(&[]);
    stand.arm(|held| held.policy["type"] = "awscloudtrail".into());
    stand.hold_rule(42, 7);
    let (outcomes, _, _) = run_on_with(&stand, listed, vec![update_of("DISABLED", None)]);
    assert!(outcomes[0].is_ok(), "{:?}", outcomes[0]);
}

/// `Prober::audit` (`doctor --live`): a listed policy the tenant lacks is a
/// finding even when no rule needs a type, and a rule's source with no listed
/// policy of its type is `sysdig_policy_required` even when the setup lists
/// none to audit.
#[test]
fn sysdig_the_setup_audit_reports_a_missing_policy_and_a_source_without_one() {
    let audited = |setup: &str, sources: &[String]| -> Vec<(String, bool)> {
        let stand = Stand::new(&["Other rule"]);
        let (_rt, server) = stand.serve();
        let (tenant, http) = local_with(&server, setup);
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let platform = sysdig::Sysdig::default();
        block_on(platform.prober().unwrap().audit(cx, sources))
            .unwrap()
            .unwrap()
            .unwrap_or_default()
            .into_iter()
            .map(|finding| (finding.code.to_owned(), finding.error))
            .collect()
    };
    let syscall = ["syscall".to_owned()];
    // Policy 9 is not on the tenant; no rule asks for a type.
    assert_eq!(
        audited("policies = [{ id = 9 }]", &[]),
        [("sysdig_policy_missing".to_owned(), true)]
    );
    // Nothing listed, a syscall rule: it joins none.
    assert_eq!(
        audited("", &syscall),
        [("sysdig_policy_required".to_owned(), true)]
    );
    // Policy 7 is a falco policy on the tenant: a syscall rule joins it.
    assert!(audited(TENANT_POLICIES, &syscall).is_empty());
    assert!(audited("", &[]).is_empty());
}

/// A listed policy that is disabled on the tenant is the warning
/// `sysdig_policy_disabled` once a tenant run, not once a rule.
#[test]
fn sysdig_a_disabled_listed_policy_is_warned_once_a_tenant_run() {
    let stand = Stand::new(&["Other rule"]);
    stand.arm(|held| held.policy["enabled"] = false.into());
    stand.hold_rule(42, 7);
    let (outcomes, _, _) = run_on(
        &stand,
        vec![update_of("STAGING", None), update_of("STAGING", None)],
    );
    let counted: Vec<usize> = outcomes
        .iter()
        .map(|outcome| {
            outcome
                .as_ref()
                .unwrap()
                .warnings
                .iter()
                .filter(|warning| warning.code == sysdig::POLICY_DISABLED)
                .count()
        })
        .collect();
    assert_eq!(counted, [1, 0]);
}

/// sysdig-1.1, Tenant policy checks: a policy the tenant setup lists that the
/// tenant lacks (`sysdig_policy_missing`) or that Sysdig manages
/// (`sysdig_policy_managed`) is the tenant's fault, reported once, before the
/// first rule write: the tenant fails and nothing is written.
#[test]
fn sysdig_a_listed_policy_the_tenant_lacks_fails_the_tenant_before_any_write() {
    let stand = Stand::new(&["Other rule"]);
    let both = "policies = [{ id = 8 }, { id = 7, name = \"opentide managed detections\" }]";
    let (rt, server) = stand.serve();
    let (tenant, http) = local_with(&server, both);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let platform = sysdig::Sysdig::default();
    let error = block_on(platform.deployer().unwrap().begin(cx))
        .unwrap()
        .unwrap_err();
    assert_eq!(error.failure.code, "sysdig_policy_missing");
    assert_eq!(
        error.scope,
        opentide_connectors::connector::DeployScope::Tenant
    );
    assert!(
        error
            .failure
            .message
            .contains("policy 8 is not on the tenant"),
        "{}",
        error.failure.message
    );
    let requests = rt.block_on(server.received_requests()).unwrap();
    assert!(
        requests
            .iter()
            .all(|request| request.method.as_str() == "GET"),
        "{:?}",
        sent(&requests)
    );
    assert_eq!(stand.rule_names(), serde_json::json!(["Other rule"]));
}

/// sysdig-1.1, Tenant setup: a tenant setup label that is not the tenant's
/// name for the policy is `sysdig_policy_renamed`, a warning; the rule
/// still joins the policy, by its id. A request that names its own
/// policies is not checked against the setup's labels.
#[test]
fn sysdig_a_tenant_policy_renamed_on_the_tenant_is_a_warning() {
    let stand = Stand::new(&["Other rule"]);
    let stale = "policies = [{ id = 7, name = \"old label\", description = \"ignored\" }]";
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
    let (outcomes, _, _) = run_on_with(
        &stand,
        stale,
        vec![update_of("STAGING", None), update_of("STAGING", None)],
    );
    let counted: Vec<usize> = outcomes
        .iter()
        .map(|outcome| outcome.as_ref().unwrap().warnings.len())
        .collect();
    assert_eq!(counted, [1, 0]);
}

/// Mounts policy 7 on *server*, listed and read by id, already holding the
/// name of the rule *body* compiles to (Sysdig policies hold rules by name).
fn holding_policy_7(rt: &tokio::runtime::Runtime, server: &wiremock::MockServer, body: &[u8]) {
    use wiremock::matchers::{method, path};
    let rule: serde_json::Value = serde_json::from_slice(body).unwrap();
    let name = rule["name"].clone();
    let policy = serde_json::json!({
        "id": 7, "name": "policy 7", "type": "falco", "version": 1,
        "ruleNames": [name], "rules": [{"ruleName": name, "enabled": true}],
        "enabled": true, "isDefault": false, "templateId": 0,
    });
    rt.block_on(async {
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies"))
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_json(serde_json::json!([policy])),
            )
            .mount(server)
            .await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/v2/policies/7"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_json(&policy))
            .mount(server)
            .await;
        // The preflight's name check (#3451): no rule holds the name.
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("[]"))
            .mount(server)
            .await;
    });
}

/// The marker tag of the block in the lookup tests.
const MARK: &str = "opentide_uuid:00000000-0000-4000-8003-0000000000aa";

/// A stand-in tenant for the rule-name lookup (`Client::rules_by_name`): the
/// answer of `GET /api/secure/rules/groups?name=` is the *status* and *body*
/// given; the lookup's requests are counted.
struct Lookup {
    server: wiremock::MockServer,
    tenant: opentide_connectors::Tenant,
    http: opentide_connectors::HttpClient,
    cancel: CancellationToken,
    /// The run's state, kept between lookups as a tenant run keeps it.
    policies: sysdig::PolicyIndex,
}

impl Lookup {
    async fn answering(status: u16, body: &str) -> Self {
        use wiremock::matchers::{method, path};
        let server = wiremock::MockServer::start().await;
        wiremock::Mock::given(method("GET"))
            .and(path("/api/secure/rules/groups"))
            .respond_with(wiremock::ResponseTemplate::new(status).set_body_string(body))
            .mount(&server)
            .await;
        let setup = format!(
            "url = \"{}/\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
            server.uri()
        );
        let setup: opentide_core::json::Object = toml::from_str(&setup).unwrap();
        let env = opentide_connectors::Environment::default().with(TOKEN.0, TOKEN.1);
        let tenant = opentide_connectors::Tenant::from_setup(
            "sysdig",
            "eu3",
            &setup,
            &env,
            opentide_connectors::credentials::Mode::Required,
            &sysdig::http_defaults(),
        )
        .unwrap();
        let http =
            opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            server,
            tenant,
            http,
            cancel: CancellationToken::new(),
            policies: sysdig::PolicyIndex::default(),
        }
    }

    /// The lookup of rule *name*, marked [`MARK`] (`None`: a tuning).
    async fn find(
        &self,
        name: &str,
        marker: Option<&str>,
    ) -> Result<sysdig::NameLookup, sysdig::ApiError> {
        self.find_unbound(name, marker, &[]).await
    }

    /// [`Self::find`], with the ids *elsewhere* bound to other rules.
    async fn find_unbound(
        &self,
        name: &str,
        marker: Option<&str>,
        elsewhere: &[&str],
    ) -> Result<sysdig::NameLookup, sysdig::ApiError> {
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        };
        let bound = elsewhere.iter().map(|id| (*id).to_owned()).collect();
        sysdig::Client::new(cx, &self.policies)
            .rules_by_name(name, marker, &bound)
            .await
            .unwrap()
    }

    /// The requests the stand-in received, as `METHOD path?query`.
    async fn requests(&self) -> Vec<String> {
        self.server
            .received_requests()
            .await
            .unwrap()
            .iter()
            .map(|request| {
                format!(
                    "{} {}?{}",
                    request.method,
                    request.url.path(),
                    request.url.query().unwrap_or_default()
                )
            })
            .collect()
    }
}

/// A [`sysdig::NameLookup`] of these ids.
fn found(candidates: &[&str], taken: &[&str]) -> sysdig::NameLookup {
    let owned = |ids: &[&str]| ids.iter().map(|id| (*id).to_owned()).collect();
    sysdig::NameLookup {
        candidates: owned(candidates),
        taken: owned(taken),
    }
}

/// A rule of the lookup's answer.
fn listed(id: i64, name: &str, origin: &str, tags: &[&str], append: bool) -> serde_json::Value {
    serde_json::json!({
        "id": id, "name": name, "origin": origin, "tags": tags,
        "details": {"append": append},
    })
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_name_lookup_with_one_marked_custom_rule_returns_its_id() {
    let body = serde_json::json!([
        listed(42, "my rule", "Secure UI", &["x", MARK], false),
        listed(43, "my rule 2", "Secure UI", &[MARK], false),
    ]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    assert_eq!(
        tenant.find("my rule", Some(MARK)).await.unwrap(),
        found(&["42"], &[])
    );
    // One request per lookup, with the name as written (and encoded).
    assert_eq!(
        tenant.requests().await,
        ["GET /api/secure/rules/groups?name=my+rule"]
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_name_lookup_with_two_marked_rules_returns_both_in_answer_order() {
    let body = serde_json::json!([
        listed(9, "r", "Secure UI", &[MARK], false),
        listed(3, "r", "Secure UI", &[MARK], false),
    ]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    assert_eq!(
        tenant.find("r", Some(MARK)).await.unwrap(),
        found(&["9", "3"], &[])
    );
    assert_eq!(tenant.requests().await.len(), 1);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_name_lookup_with_no_rule_finds_nothing() {
    let tenant = Lookup::answering(200, "[]").await;
    assert_eq!(tenant.find("r", Some(MARK)).await.unwrap(), found(&[], &[]));
    assert_eq!(tenant.find("r", None).await.unwrap(), found(&[], &[]));
    assert_eq!(tenant.requests().await.len(), 1, "kept for the run");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_custom_rule_of_the_name_without_the_marker_is_taken_not_adopted() {
    let body = serde_json::json!([
        listed(1, "r", "Secure UI", &[], false),
        listed(2, "r", "Secure UI", &["opentide_uuid:other"], false),
        listed(3, "r", "Secure UI", &[&format!("{MARK}-longer")], false),
        listed(4, "r", "Secure UI", &[MARK], false),
    ]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    assert_eq!(
        tenant.find("r", Some(MARK)).await.unwrap(),
        found(&["4"], &["1", "2", "3"])
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_marker_is_matched_as_a_whole_tag_trimmed_and_case_insensitively() {
    let upper = format!("  {}  ", MARK.to_ascii_uppercase());
    let body = serde_json::json!([listed(1, "r", "Secure UI", &[&upper], false)]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    assert_eq!(
        tenant.find("r", Some(MARK)).await.unwrap(),
        found(&["1"], &[])
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_sysdig_managed_rule_of_the_name_is_never_adopted() {
    let body = serde_json::json!([
        listed(1, "r", "Sysdig", &[MARK], false),
        listed(2, "r", "Sysdig", &[], false),
    ]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    assert_eq!(tenant.find("r", Some(MARK)).await.unwrap(), found(&[], &[]));
    assert_eq!(tenant.requests().await.len(), 1);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_is_never_a_tuning_and_a_tuning_is_never_adopted() {
    let body = serde_json::json!([
        listed(1, "r", "Secure UI", &[MARK], false),
        listed(2, "r", "Secure UI", &[MARK], true),
        listed(3, "r", "Secure UI", &[], true),
    ]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    // A rule: its candidate is the non-tuning; the tunings are not its.
    assert_eq!(
        tenant.find("r", Some(MARK)).await.unwrap(),
        found(&["1"], &[])
    );
    // A tuning: no candidate ever, every custom tuning of the name taken.
    assert_eq!(
        tenant.find("r", None).await.unwrap(),
        found(&[], &["2", "3"])
    );
    assert_eq!(tenant.requests().await.len(), 1, "one lookup, kept");
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_name_lookup_leaves_out_ids_bound_to_other_rules() {
    let body = serde_json::json!([
        listed(1, "r", "Secure UI", &[MARK], false),
        listed(2, "r", "Secure UI", &[MARK], false),
        listed(3, "r", "Secure UI", &[], false),
    ]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    let with = |elsewhere: &'static [&'static str]| tenant.find_unbound("r", Some(MARK), elsewhere);
    assert_eq!(with(&["1"]).await.unwrap(), found(&["2"], &["3"]));
    assert_eq!(with(&["1", "2", "3"]).await.unwrap(), found(&[], &[]));
    assert_eq!(with(&[]).await.unwrap(), found(&["1", "2"], &["3"]));
}

#[tokio::test(flavor = "multi_thread")]
async fn a_failed_rule_name_lookup_is_an_error() {
    let tenant = Lookup::answering(500, r#"{"message": "boom"}"#).await;
    let error = tenant.find("r", Some(MARK)).await.unwrap_err();
    assert_eq!(error.code, sysdig::RULE_LOOKUP_FAILED);
    assert!(error.message.contains("look up rule name 'r'"), "{error}");
    assert_eq!(tenant.requests().await.len(), 1);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_name_lookup_answered_with_no_list_of_identified_rules_is_an_error() {
    for body in [
        r#"{"id": 1, "name": "r", "tags": []}"#,
        r#""rules""#,
        "null",
        // An item without an id, or without a tags list: never "no match".
        r#"[{"id": 1, "name": "other", "tags": []}, {"name": "r", "tags": [], "origin": "Secure UI"}]"#,
        r#"[{"id": 1, "name": "r"}]"#,
        r#"[{"id": 1, "name": "r", "tags": "x"}]"#,
        r#"[{"id": 1, "name": "r", "tags": []}, "r"]"#,
    ] {
        let tenant = Lookup::answering(200, body).await;
        let error = tenant.find("r", Some(MARK)).await.unwrap_err();
        assert_eq!(error.code, sysdig::RULE_LOOKUP_FAILED, "{body}");
        assert_eq!(
            error.message,
            "look up rule name 'r': the response is not a list of rules, each with an id and tags",
            "{body}"
        );
        assert_eq!(tenant.requests().await.len(), 1, "{body}");
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn a_rule_name_is_looked_up_once_a_run_and_each_name_once() {
    let body = serde_json::json!([listed(1, "r", "Secure UI", &[MARK], false)]);
    let tenant = Lookup::answering(200, &body.to_string()).await;
    let first = tenant.find("r", Some(MARK)).await.unwrap();
    assert_eq!(first, found(&["1"], &[]));
    // The same name again, as a tuning or with other bindings: kept.
    assert_eq!(tenant.find("r", Some(MARK)).await.unwrap(), first);
    assert_eq!(tenant.find("r", None).await.unwrap(), found(&[], &[]));
    assert_eq!(
        tenant.find_unbound("r", Some(MARK), &["1"]).await.unwrap(),
        found(&[], &[])
    );
    assert_eq!(
        tenant.requests().await,
        ["GET /api/secure/rules/groups?name=r"]
    );
    // Another name is another request.
    tenant.find("s", Some(MARK)).await.unwrap();
    tenant.find("s", Some(MARK)).await.unwrap();
    assert_eq!(
        tenant.requests().await,
        [
            "GET /api/secure/rules/groups?name=r",
            "GET /api/secure/rules/groups?name=s"
        ]
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn a_failed_rule_name_lookup_is_not_kept() {
    let tenant = Lookup::answering(500, r#"{"message": "boom"}"#).await;
    assert!(tenant.find("r", Some(MARK)).await.is_err());
    assert!(tenant.find("r", Some(MARK)).await.is_err());
    assert_eq!(tenant.requests().await.len(), 2, "each failure asked again");
    // A non-list answer is not kept either: asked again, the tenant
    // answering well now.
    tenant.server.reset().await;
    wiremock::Mock::given(wiremock::matchers::method("GET"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_string("{}"))
        .up_to_n_times(1)
        .with_priority(1)
        .mount(&tenant.server)
        .await;
    let good = serde_json::json!([listed(5, "r", "Secure UI", &[MARK], false)]);
    wiremock::Mock::given(wiremock::matchers::method("GET"))
        .respond_with(wiremock::ResponseTemplate::new(200).set_body_string(good.to_string()))
        .with_priority(2)
        .mount(&tenant.server)
        .await;
    assert!(tenant.find("r", Some(MARK)).await.is_err());
    assert_eq!(
        tenant.find("r", Some(MARK)).await.unwrap(),
        found(&["5"], &[])
    );
    assert_eq!(
        tenant.find("r", Some(MARK)).await.unwrap(),
        found(&["5"], &[])
    );
    assert_eq!(tenant.requests().await.len(), 2);
}

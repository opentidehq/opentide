//! CrowdStrike against the cassettes the Python client recorded
//! (`tests/cassettes/crowdstrike/`): the deployer and the CQL runner send
//! the Python client's requests, in order (a JSON body as the same data), and read the
//! answers as it does (the outcomes `client.py` printed when it recorded).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod cassette_support;

use std::time::Duration;

use cassette_support::{json, replay, rows, tenant, window};
use opentide_compile::Json;
use opentide_compile::json::Object;
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{
    DEFAULT_LIMIT, DEFAULT_QUERY_TIMEOUT, DeployError, DeployRequest, Operation, QueryRequest,
    TenantContext,
};
use opentide_connectors::crowdstrike::{self, Crowdstrike};
use opentide_connectors::deploy::outcome::{
    Applied, Plan, RemoteId, RuleOutcome, StateChange, keeps, settle,
};
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Platform, Registry};
use opentide_schema::platforms::PlatformId;
use tokio_util::sync::CancellationToken;

const SECRET: (&str, &str) = ("CROWDSTRIKE_CLIENT_SECRET", "cs-test-secret-only");

const SETUP: &str = r#"
ssl = true
api = "EU-1"
client_id = "opentide-client"
client_secret = "$CROWDSTRIKE_CLIENT_SECRET"
customer_id = "0123456789ABCDEF-12"
"#;

/// The correlation rule `client.py` deploys (`DetectionRule`, `null`s left
/// out), in its dataclass's key order.
fn rule(name: &str, status: &str) -> Object {
    let object = |pairs: Vec<(&str, Json)>| {
        Json::Object(pairs.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
    };
    let Json::Object(body) = object(vec![
        ("name", name.into()),
        (
            "description",
            "Encoded PowerShell — Ünïcode \"quoted\"\nopentide: 00000000-0000-4000-8003-000000000051"
                .into(),
        ),
        ("customer_id", "0123456789abcdef".into()),
        ("severity", Json::Int(70)),
        (
            "search",
            object(vec![
                ("outcome", "detection".into()),
                (
                    "filter",
                    "#event_simpleName=ProcessRollup2 CommandLine=/-enc/i\n| groupBy([aid])".into(),
                ),
                ("lookback", "1h0m".into()),
                ("trigger_mode", "summary".into()),
            ]),
        ),
        (
            "operation",
            object(vec![
                (
                    "schedule",
                    object(vec![("definition", "@every 1h0m".into())]),
                ),
                ("start_on", "2025-04-15T19:00:00Z".into()),
            ]),
        ),
        ("status", status.into()),
        ("tactic", "TA0002".into()),
        (
            "comment",
            "Updated by opentide Crowdstrike Deployer - Author(s) : Amine, Zoé".into(),
        ),
    ]) else {
        unreachable!()
    };
    body
}

/// A create's body.
fn create(name: &str) -> Vec<u8> {
    serde_json::to_vec(&Json::Object(rule(name, "active"))).unwrap()
}

/// An update's body: the one-rule list with the id last.
fn update(id: &str, name: &str, status: &str) -> Vec<u8> {
    let mut body = rule(name, status);
    body.insert("id".into(), id.into());
    serde_json::to_vec(&Json::Array(vec![Json::Object(body)])).unwrap()
}

fn registry() -> Registry {
    let mut registry = Registry::new();
    registry.register(Box::new(Crowdstrike::new())).unwrap();
    registry
}

fn refusal(error: &ConnectorError) -> (String, Option<String>) {
    match error {
        ConnectorError::Refused {
            message, detail, ..
        }
        | ConnectorError::QueryTimedOut {
            message, detail, ..
        } => (message.clone(), detail.clone()),
        other => panic!("not a refusal: {other}"),
    }
}

#[test]
fn crowdstrike_deploy_sends_the_documented_requests() {
    // The read of `cs-rule-missing` after its `DELETE`'s `404` (#3849),
    // which the Python client did not send: answered as the stand-in
    // tenant answers a path it does not serve.
    let mut cassette = cassette_support::cassette("crowdstrike/deploy");
    let missing = cassette.interactions.last().unwrap().clone();
    cassette
        .interactions
        .push(read_of(&missing, 404, NOT_SERVED));
    // The read of `cs-rule-1` before each of the three `PATCH`es (#3580),
    // which the Python client did not send: the stand-in holds the rule
    // under another name, so each update is a change and is written. The
    // interactions are `token, POST, PATCH, PATCH, DELETE, POST, PATCH, ...`.
    let delete = cassette.interactions[4].clone();
    assert_eq!(delete.request.method, "DELETE");
    let held = held_rule_body("cs-rule-1", "Encoded PowerShell", "active");
    for at in [6, 3, 2] {
        assert_eq!(cassette.interactions[at].request.method, "PATCH");
        cassette
            .interactions
            .insert(at, read_of(&delete, 200, &held));
    }
    let replay = cassette_support::replay_cassette(cassette, &[SECRET]);
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let registry = registry();
    let platform = registry.get("crowdstrike").unwrap();
    assert!(platform.live_validator().is_none(), "no live validation");
    let deployer = platform.deployer().unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let deploy = |operation, rule_id: &str, body: Vec<u8>| {
        let request = DeployRequest::new(rule_id.to_owned(), operation, body);
        block_on(async {
            deployer
                .deploy(cx, &request)
                .await
                .map_err(DeployError::into_connector)
        })
        .unwrap()
    };
    // One token for the run: the rules after the first reuse it.
    let created = deploy(Operation::Create, "", create("Encoded PowerShell")).unwrap();
    assert_eq!(created.remote_id.as_deref(), Some("cs-rule-1"));
    let tuned = "Encoded PowerShell (tuned)";
    let updated = deploy(
        Operation::Update,
        "cs-rule-1",
        update("cs-rule-1", tuned, "active"),
    )
    .unwrap();
    assert_eq!(updated.remote_id.as_deref(), Some("cs-rule-1"));
    deploy(
        Operation::Disable,
        "cs-rule-1",
        update("cs-rule-1", tuned, "inactive"),
    )
    .unwrap();
    let deleted = deploy(Operation::Delete, "cs-rule-1", Vec::new()).unwrap();
    assert_eq!(deleted.remote_id, None);
    assert!(!deleted.gone(), "a `DELETE` answered 200 deleted the rule");
    assert!(deleted.events.is_empty());

    let refused = deploy(Operation::Create, "", create("Rejected rule")).unwrap_err();
    assert_eq!(
        refusal(&refused).0,
        "Was not able to create rule against tenant falcon - Error Code 400"
    );
    assert!(
        refusal(&refused)
            .1
            .unwrap()
            .contains("search.filter: invalid query")
    );
    let refused = deploy(
        Operation::Update,
        "cs-rule-1",
        update("cs-rule-1", "Rejected rule", "active"),
    )
    .unwrap_err();
    assert_eq!(
        refusal(&refused).0,
        "Was not able to update rule with id cs-rule-1 against tenant falcon - Error Code 400"
    );
    let refused = deploy(Operation::Delete, "cs-rule-missing", Vec::new()).unwrap_err();
    assert_eq!(
        refusal(&refused).0,
        "Was not able to delete rule with ID cs-rule-missing against tenant falcon - Error Code 404"
    );
    // The read after the `404` answered `404` too: no proof the rule is
    // gone, so the rule fails (#3849).
    assert_eq!(
        refusal(&refused).1.as_deref(),
        Some(
            "Verify API permission, and check if the rule was not already removed from the \
             console; reading the rule back answered HTTP 404, which does not show it gone"
        )
    );
    assert_eq!(refused.failure_code(), "command_failed");
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// What the stand-in tenant answers a path it does not serve.
const NOT_SERVED: &str = r#"{"meta":{},"errors":[{"code":404,"message":"not found"}]}"#;

/// The read of the rule the recorded `DELETE` *delete* named (`GET` of the
/// same `?ids=`), answered `status` with *body*.
fn read_of(
    delete: &opentide_cassette::cassette::Interaction,
    status: u16,
    body: &str,
) -> opentide_cassette::cassette::Interaction {
    let mut read = delete.clone();
    read.request.method = "GET".into();
    read.response.status = status;
    read.response.body = opentide_cassette::cassette::Body::Text(body.to_owned());
    read
}

/// The answer of a `GET ?ids=` for the rule `rule_id` the tenant holds as
/// `rule(name, status)`, with what Falcon writes itself.
fn held_rule_body(rule_id: &str, name: &str, status: &str) -> String {
    held_rule_body_stopping(rule_id, name, status, None)
}

/// [`held_rule_body`] for a rule whose schedule the tenant holds ending at
/// `stop` (its `operation.stop_on`).
fn held_rule_body_stopping(rule_id: &str, name: &str, status: &str, stop: Option<&str>) -> String {
    let mut held = rule(name, status);
    if let (Some(stop), Some(Json::Object(operation))) = (stop, held.get_mut("operation")) {
        operation.insert("stop_on".into(), stop.into());
    }
    for (key, value) in [
        ("id", "v7"),
        ("rule_id", rule_id),
        ("created_on", "2025-04-01T10:00:00Z"),
        ("last_updated_on", "2025-04-02T10:00:00Z"),
        ("version", "3"),
        ("user_id", "u1"),
    ] {
        held.insert(key.into(), value.into());
    }
    let answer = Json::Object(
        [
            ("meta".to_owned(), Json::Object(Object::new())),
            (
                "resources".to_owned(),
                Json::Array(vec![Json::Object(held)]),
            ),
            ("errors".to_owned(), Json::Array(Vec::new())),
        ]
        .into_iter()
        .collect(),
    );
    serde_json::to_string(&answer).unwrap()
}

/// The reads of a rule after its `DELETE`, each its status and body.
type Reads<'a> = &'a [(u16, &'a str)];

/// The delete of `cs-rule-missing` through the deployer: the cassette's
/// sign-in and its `DELETE` answered `delete_status`, then each read of the
/// rule of *reads*, answered `status` with `body`.
fn delete_missing(
    delete_status: u16,
    reads: Reads<'_>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, ConnectorError>,
    cassette_support::Replay,
) {
    let full = cassette_support::cassette("crowdstrike/deploy");
    let mut delete = full.interactions.last().unwrap().clone();
    assert_eq!(delete.request.method, "DELETE");
    delete.response.status = delete_status;
    let mut interactions = vec![full.interactions[0].clone(), delete.clone()];
    for (status, body) in reads {
        interactions.push(read_of(&delete, *status, body));
    }
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(&full.scenario, full.recorded_from, interactions),
        &[SECRET],
    );
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new("cs-rule-missing", Operation::Delete, Vec::new());
    let done = block_on(async {
        opentide_connectors::connector::Deployer::deploy(&Crowdstrike::new(), cx, &request)
            .await
            .map_err(DeployError::into_connector)
    })
    .unwrap();
    (done, replay)
}

/// A REMOVED rule CrowdStrike no longer holds (#3849): its `DELETE`
/// answers `404` (`409` while a delete runs), which a route answers too, so
/// the rule is read back; a `200` read that does not hold it (CrowdStrike's
/// `404` error in `errors`, or no item) confirms it gone: the deploy is
/// [`RULE_GONE`](opentide_connectors::connector::RULE_GONE), not a delete,
/// and nothing more is sent. A rule the read lists `deleting` is read again
/// until a read omits it.
#[test]
fn crowdstrike_a_delete_of_a_rule_the_read_confirms_gone_is_gone() {
    let omitted =
        r#"{"meta":{},"resources":[],"errors":[{"code":404,"message":"rule not found"}]}"#;
    let deleting = r#"{"meta":{},"resources":[{"id":"v3","rule_id":"cs-rule-missing","status":"deleting"}],"errors":[]}"#;
    let cases: [(u16, Reads<'_>); 5] = [
        (404, &[(200, omitted)]),
        (404, &[(200, r#"{"meta":{},"resources":[],"errors":[]}"#)]),
        (409, &[(200, omitted)]),
        (409, &[(200, deleting), (200, omitted)]),
        (404, &[(200, deleting), (200, deleting), (200, omitted)]),
    ];
    for (delete, reads) in cases {
        let (done, replay) = delete_missing(delete, reads);
        let done = done.unwrap();
        assert!(done.gone(), "{delete} {reads:?}");
        let events: Vec<_> = done
            .events
            .iter()
            .map(|event| (event.name.as_str(), event.fields.clone()))
            .collect();
        assert_eq!(
            events,
            [(
                "rule_gone",
                vec![("rule_id".to_owned(), "cs-rule-missing".to_owned())]
            )],
            "{reads:?}"
        );
        assert_eq!(done.remote_id, None);
        // The sign-in, the `DELETE`, the reads: nothing else.
        assert_eq!(replay.proxy.verify(), Vec::new(), "{reads:?}");
    }
}

/// A read that does not confirm the rule gone fails the rule with the
/// `DELETE`'s refusal and what the read showed (#3849): the rule still held
/// (by its `rule_id`), still `deleting` after three reads, a read answered
/// otherwise than 2xx (a `404` naming the rule too), a 2xx that is not
/// CrowdStrike's envelope. Another refusal of the `DELETE` (`400`, `403`)
/// reads nothing.
#[test]
fn crowdstrike_a_delete_the_read_does_not_confirm_gone_fails() {
    let refused = |delete, reads: Reads<'_>| {
        let (done, replay) = delete_missing(delete, reads);
        assert_eq!(replay.proxy.verify(), Vec::new(), "{reads:?}");
        let error = done.unwrap_err();
        let (message, detail) = refusal(&error);
        assert_eq!(
            message,
            format!(
                "Was not able to delete rule with ID cs-rule-missing against tenant falcon - \
                 Error Code {delete}"
            )
        );
        detail.unwrap()
    };
    let hint = "Verify API permission, and check if the rule was not already removed from the \
                console";
    let deleting = r#"{"meta":{},"resources":[{"id":"v3","rule_id":"cs-rule-missing","status":"deleting"}],"errors":[]}"#;
    let active = r#"{"meta":{},"resources":[{"id":"v2","rule_id":"cs-rule-missing","status":"active"}],"errors":[]}"#;
    let cases: [(u16, Reads<'_>, &str); 7] = [
        (404, &[(200, active)], "the tenant still lists the rule"),
        (
            409,
            &[(
                200,
                r#"{"meta":{},"resources":[{"id":"cs-rule-missing"}],"errors":[]}"#,
            )],
            "the tenant still lists the rule",
        ),
        (
            409,
            &[(200, deleting), (200, deleting), (200, deleting)],
            "the tenant still lists the rule (deleting) after 3 reads",
        ),
        (
            404,
            &[(200, deleting), (200, active)],
            "the tenant still lists the rule",
        ),
        (
            409,
            &[(200, deleting), (500, NOT_SERVED)],
            "reading the rule back answered HTTP 500, which does not show it gone",
        ),
        (
            404,
            &[(
                200,
                r#"{"meta":{},"resources":[],"errors":[{"code":500,"message":"busy"}]}"#,
            )],
            "reading the rule back answered HTTP 200 without a readable list of rules",
        ),
        (
            404,
            &[(200, "<html>gateway</html>")],
            "reading the rule back answered HTTP 200 without a readable list of rules",
        ),
    ];
    for (delete, reads, shown) in cases {
        assert_eq!(
            refused(delete, reads),
            format!("{hint}; {shown}"),
            "{reads:?}"
        );
    }
    for status in [404, 403, 500] {
        assert_eq!(
            refused(404, &[(status, NOT_SERVED)]),
            format!(
                "{hint}; reading the rule back answered HTTP {status}, which does not show it \
                 gone"
            )
        );
    }
    for delete in [400, 403, 500] {
        assert_eq!(refused(delete, &[]), hint, "{delete}");
    }
}

/// An update or a disable of `cs-rule-1` through the deployer, against the
/// cassette's sign-in, the read of the rule answered `read_status` with
/// `read_body`, and (when *written*) its recorded `PATCH` at *patch*. The
/// replay verifies the requests sent are exactly these, in order.
fn update_after_read(
    operation: Operation,
    body: Vec<u8>,
    (read_status, read_body): (u16, &str),
    patch: Option<usize>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, ConnectorError>,
    cassette_support::Replay,
) {
    let full = cassette_support::cassette("crowdstrike/deploy");
    let delete = full.interactions[4].clone();
    assert_eq!(delete.request.method, "DELETE");
    let mut interactions = vec![
        full.interactions[0].clone(),
        read_of(&delete, read_status, read_body),
    ];
    if let Some(at) = patch {
        assert_eq!(full.interactions[at].request.method, "PATCH");
        interactions.push(full.interactions[at].clone());
    }
    let (done, replay) = deploy_through(operation, body, interactions);
    (done.map_err(DeployError::into_connector), replay)
}

/// A deploy request for `cs-rule-1` through the deployer, against exactly
/// the *interactions* (the sign-in first): the replay verifies the requests
/// sent are these, in order, and fails the one that is not.
fn deploy_through(
    operation: Operation,
    body: Vec<u8>,
    interactions: Vec<opentide_cassette::cassette::Interaction>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    cassette_support::Replay,
) {
    deploy_with(operation, body, interactions, |request| request)
}

/// [`deploy_through`], the request as *with* makes it.
fn deploy_with(
    operation: Operation,
    body: Vec<u8>,
    interactions: Vec<opentide_cassette::cassette::Interaction>,
    with: impl FnOnce(DeployRequest) -> DeployRequest,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    cassette_support::Replay,
) {
    let full = cassette_support::cassette("crowdstrike/deploy");
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(&full.scenario, full.recorded_from, interactions),
        &[SECRET],
    );
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = with(DeployRequest::new("cs-rule-1", operation, body));
    let done = block_on(async {
        opentide_connectors::connector::Deployer::deploy(&Crowdstrike::new(), cx, &request).await
    })
    .unwrap();
    (done, replay)
}

/// An update or a disable of a rule the tenant already holds as the update
/// would write it (#3580) sends nothing but its read: the outcome is
/// `rule_unchanged`, whatever Falcon writes itself, and the tenant's rule is
/// not touched.
#[test]
fn crowdstrike_an_update_the_tenant_already_holds_is_not_sent() {
    let tuned = "Encoded PowerShell (tuned)";
    for (operation, status) in [
        (Operation::Update, "active"),
        (Operation::Disable, "inactive"),
    ] {
        let (done, replay) = update_after_read(
            operation,
            update("cs-rule-1", tuned, status),
            (200, &held_rule_body("cs-rule-1", tuned, status)),
            None,
        );
        let done = done.unwrap();
        assert!(done.unchanged(), "{operation:?}");
        let events: Vec<_> = done
            .events
            .iter()
            .map(|event| (event.name.as_str(), event.fields.clone()))
            .collect();
        assert_eq!(
            events,
            [(
                "rule_unchanged",
                vec![("rule_id".to_owned(), "cs-rule-1".to_owned())]
            )],
            "{operation:?}"
        );
        assert_eq!(done.remote_id.as_deref(), Some("cs-rule-1"));
        assert_eq!(done.operation, operation);
        // The sign-in and the read: no `PATCH`.
        assert_eq!(replay.proxy.verify(), Vec::new(), "{operation:?}");
    }
}

/// A rule the tenant holds differently, or not at all, is written after its
/// read: the `PATCH` follows, and the outcome is not unchanged.
#[test]
fn crowdstrike_an_update_the_tenant_holds_differently_is_sent_after_its_read() {
    let tuned = "Encoded PowerShell (tuned)";
    let held_by_hand = {
        // Disabled by hand on the tenant: the update would enable it.
        held_rule_body("cs-rule-1", tuned, "inactive")
    };
    let renamed = held_rule_body("cs-rule-1", "Another name", "active");
    let not_held =
        r#"{"meta":{},"resources":[],"errors":[{"code":404,"message":"rule not found"}]}"#;
    for (read, why) in [
        (held_by_hand.as_str(), "disabled on the tenant"),
        (renamed.as_str(), "renamed on the tenant"),
        (not_held, "not held by the tenant"),
    ] {
        let (done, replay) = update_after_read(
            Operation::Update,
            update("cs-rule-1", tuned, "active"),
            (200, read),
            Some(2),
        );
        let done = done.unwrap();
        assert!(!done.unchanged(), "{why}");
        assert!(done.events.is_empty(), "{why}");
        assert_eq!(done.remote_id.as_deref(), Some("cs-rule-1"), "{why}");
        assert_eq!(replay.proxy.verify(), Vec::new(), "{why}");
    }
}

/// The stop bound the tenant's rule holds.
const STOP: &str = "2026-01-01T10:00:00Z";

/// The recorded interactions a recreation is replayed from: the sign-in, the
/// read of `cs-rule-1` the tenant holds ending at a `stop_on`, its `DELETE`
/// (answered 200), and the create at *create* of the recorded cassette (its
/// body and its answer: `POST` of `Encoded PowerShell`, or the one the
/// tenant refuses, `Rejected rule`).
fn recreation_interactions(
    create: usize,
    answered: Option<&str>,
) -> Vec<opentide_cassette::cassette::Interaction> {
    let full = cassette_support::cassette("crowdstrike/deploy");
    let delete = full.interactions[4].clone();
    assert_eq!(delete.request.method, "DELETE");
    let mut post = full.interactions[create].clone();
    assert_eq!(post.request.method, "POST");
    if let Some(body) = answered {
        post.response.body = opentide_cassette::cassette::Body::Text(body.to_owned());
    }
    let held = held_rule_body_stopping("cs-rule-1", "Encoded PowerShell", "active", Some(STOP));
    vec![
        full.interactions[0].clone(),
        read_of(&delete, 200, &held),
        delete,
        post,
    ]
}

/// *read*, a read of `cs-rule-1`, as one of *id* answered *body*.
fn read_of_id(
    read: &opentide_cassette::cassette::Interaction,
    id: &str,
    body: &str,
) -> opentide_cassette::cassette::Interaction {
    let mut read = read.clone();
    let asked = serde_json::to_string(&read.request).unwrap();
    assert!(asked.contains("cs-rule-1"), "{asked}");
    read.request = serde_json::from_str(&asked.replace("cs-rule-1", id)).unwrap();
    read.response.body = opentide_cassette::cassette::Body::Text(body.to_owned());
    read
}

fn events_of(
    done: &opentide_connectors::connector::DeployOutcome,
) -> Vec<(&str, Vec<(String, String)>)> {
    done.events
        .iter()
        .map(|event| (event.name.as_str(), event.fields.clone()))
        .collect()
}

/// A `stop_on` the tenant holds that the update does not send cannot be
/// cleared by a `PATCH` (CrowdStrike's Terraform provider documents that
/// removing a set `stop_on` takes a destroy and a create): the rule is read,
/// deleted and created again (#3580), the request that creates it the update
/// as a create body, and the outcome carries the new rule's id.
#[test]
fn crowdstrike_a_removed_stop_deletes_the_rule_and_creates_it_again() {
    let created = r#"{"meta":{},"resources":[{"id":"cs-rule-2"}],"errors":[]}"#;
    for operation in [Operation::Update, Operation::Disable] {
        let (done, replay) = deploy_through(
            operation,
            update("cs-rule-1", "Encoded PowerShell", "active"),
            recreation_interactions(1, Some(created)),
        );
        let done = done.unwrap();
        // The sign-in, `GET`, `DELETE` and `POST` of the interactions, and
        // no `PATCH`: the replay holds none.
        assert_eq!(replay.proxy.verify(), Vec::new(), "{operation:?}");
        assert_eq!(
            done.remote_id.as_deref(),
            Some("cs-rule-2"),
            "{operation:?}"
        );
        assert_eq!(done.operation, operation);
        assert!(!done.unchanged());
        assert_eq!(
            events_of(&done),
            [(
                "crowdstrike_rule_recreated",
                vec![
                    ("rule_id".to_owned(), "cs-rule-1".to_owned()),
                    ("new_rule_id".to_owned(), "cs-rule-2".to_owned()),
                    ("reason".to_owned(), "a stop bound was removed".to_owned()),
                ]
            )],
            "{operation:?}"
        );
        assert!(done.warnings.is_empty());
    }
}

/// Row 3c (#4606): a run that cannot persist state never deletes and creates
/// again the rule the shard binds for production. The update is sent without
/// the stop's removal, which the warning leaves to the production run. So is
/// any rule while production's binding is not known (#4597). A rule the shard
/// does not bind (another id there) is the change's own copy,
/// and is created again.
#[test]
fn crowdstrike_a_removed_stop_leaves_productions_rule_in_place() {
    use opentide_connectors::connector::DeployWarning;
    let kept = |bound: Option<&'static str>| {
        move |request: DeployRequest| {
            let request =
                request.keeping_bound(DeployWarning::new("deployment_state_shard_kept", "kept"));
            match bound {
                Some(id) => request.with_shard_bound(id),
                None => request,
            }
        }
    };
    let full = cassette_support::cassette("crowdstrike/deploy");
    for (bound, whose) in [
        (Some("cs-rule-1"), "the deployment shard binds this id"),
        (None, "no deployment shard says it is not production's"),
    ] {
        let mut interactions = recreation_interactions(1, None);
        interactions.truncate(2);
        let mut patch = full.interactions[2].clone();
        // The bound the run keeps is sent with the rest of the rule.
        let sent = update("cs-rule-1", "Encoded PowerShell (tuned)", "active");
        let sent: Json = serde_json::from_slice(&sent).unwrap();
        let sent = crowdstrike::with_stop(&sent, STOP);
        patch.request.body =
            opentide_cassette::cassette::Body::Text(serde_json::to_string(&sent).unwrap());
        interactions.push(patch);
        let (done, replay) = deploy_with(
            Operation::Update,
            update("cs-rule-1", "Encoded PowerShell (tuned)", "active"),
            interactions,
            kept(bound),
        );
        let done = done.unwrap();
        // The sign-in, the `GET` and the `PATCH`: no `DELETE`, no `POST`.
        assert_eq!(replay.proxy.verify(), Vec::new());
        assert_eq!(done.remote_id.as_deref(), Some("cs-rule-1"));
        assert_eq!(
            events_of(&done),
            [(
                "crowdstrike_stop_bound_kept",
                vec![
                    ("rule_id".to_owned(), "cs-rule-1".to_owned()),
                    ("stop_on".to_owned(), STOP.to_owned())
                ]
            )]
        );
        assert_eq!(crowdstrike::kept_stop(&done), Some(STOP));
        let [warning] = &done.warnings[..] else {
            panic!("{:?}", done.warnings);
        };
        assert_eq!(warning.code, "deployment_state_shard_kept");
        assert!(
            warning
                .message
                .contains("rule cs-rule-1 on tenant \"falcon\" keeps its stop bound"),
            "{}",
            warning.message
        );
        assert!(warning.message.contains(whose), "{}", warning.message);

        // A rule that differs by the kept bound alone is sent nothing (#4839).
        let mut interactions = recreation_interactions(1, None);
        interactions.truncate(2);
        let (done, replay) = deploy_with(
            Operation::Update,
            update("cs-rule-1", "Encoded PowerShell", "active"),
            interactions,
            kept(bound),
        );
        let done = done.unwrap();
        assert_eq!(replay.proxy.verify(), Vec::new());
        assert!(done.unchanged(), "{:?}", done.events);
        assert_eq!(crowdstrike::kept_stop(&done), Some(STOP));
        assert_eq!(done.warnings.len(), 1);
    }

    // Another id than the shard's is the change's own copy while the tenant
    // holds the shard's rule.
    let created = r#"{"meta":{},"resources":[{"id":"cs-rule-2"}],"errors":[]}"#;
    let mut interactions = recreation_interactions(1, Some(created));
    let theirs = held_rule_body_stopping("cs-rule-7", "Encoded PowerShell", "active", None);
    interactions.insert(2, read_of_id(&interactions[1], "cs-rule-7", &theirs));
    let (done, replay) = deploy_with(
        Operation::Update,
        update("cs-rule-1", "Encoded PowerShell", "active"),
        interactions,
        kept(Some("cs-rule-7")),
    );
    let done = done.unwrap();
    assert_eq!(replay.proxy.verify(), Vec::new());
    assert_eq!(done.remote_id.as_deref(), Some("cs-rule-2"));
    assert!(done.warnings.is_empty());
}

/// #4895: the shard names a rule the tenant no longer holds, so production made
/// its rule again since the shard was read, and the rule an earlier run of the
/// pull request found by its marker and recorded may be that one: it is never
/// deleted to be created again.
#[test]
fn crowdstrike_a_recorded_rule_is_kept_while_the_shards_rule_is_gone() {
    use opentide_connectors::connector::DeployWarning;
    let mut interactions = recreation_interactions(1, None);
    interactions.truncate(2);
    let none = r#"{"meta":{},"resources":[],"errors":[]}"#;
    interactions.push(read_of_id(&interactions[1], "cs-rule-7", none));
    let (done, replay) = deploy_with(
        Operation::Update,
        update("cs-rule-1", "Encoded PowerShell", "active"),
        interactions,
        |request: DeployRequest| {
            request
                .keeping_bound(DeployWarning::new("deployment_state_shard_kept", "kept"))
                .with_shard_bound("cs-rule-7")
        },
    );
    let done = done.unwrap();
    // The sign-in and the two reads: no `DELETE`, no `POST`.
    assert_eq!(replay.proxy.verify(), Vec::new());
    assert_eq!(done.remote_id.as_deref(), Some("cs-rule-1"));
    let [warning] = &done.warnings[..] else {
        panic!("{:?}", done.warnings);
    };
    assert_eq!(warning.code, "deployment_state_shard_kept");
}

/// A copy another change uses too is created again for both, disabled or not
/// (#4756). While nobody can say whose the rule is, the update fails with
/// nothing written rather than leave the stop bound in place unsaid.
#[test]
fn crowdstrike_a_removed_stop_of_a_shared_copy_creates_it_again() {
    use opentide_workspace::state::delete::{Clearance, Reason};
    let cleared = |others: Option<Vec<String>>| Clearance {
        reason: Reason::Asked,
        persists: false,
        production: Vec::new(),
        others,
        shared: vec!["cs-rule-1".to_owned()],
    };
    let created = r#"{"meta":{},"resources":[{"id":"cs-rule-2"}],"errors":[]}"#;
    let (done, replay) = deploy_with(
        Operation::Disable,
        update("cs-rule-1", "Encoded PowerShell", "active"),
        recreation_interactions(1, Some(created)),
        |request| request.with_clearance(cleared(Some(Vec::new()))),
    );
    assert_eq!(replay.proxy.verify(), Vec::new());
    assert_eq!(done.unwrap().remote_id.as_deref(), Some("cs-rule-2"));

    let mut read = recreation_interactions(1, None);
    read.truncate(2);
    let (done, replay) = deploy_with(
        Operation::Update,
        update("cs-rule-1", "Encoded PowerShell", "active"),
        read,
        |request| {
            let request = request.with_clearance(cleared(None));
            request.bound_unknown("a.json cannot be read")
        },
    );
    assert_eq!(replay.proxy.verify(), Vec::new());
    let failure = done.unwrap_err().failure;
    assert_eq!(failure.code, "deployment_state_delete_undecided");
    assert!(failure.message.contains("a.json"), "{}", failure.message);
}

/// A rule deleted to be created again whose create the tenant refuses is
/// gone from the tenant: the rule fails, saying so and that it is to be
/// deployed again, and deployment state forgets the id of the deleted rule
/// (the next deploy creates the rule).
#[test]
fn crowdstrike_a_recreation_whose_create_fails_says_the_rule_was_deleted() {
    let (done, replay) = deploy_through(
        Operation::Update,
        update("cs-rule-1", "Rejected rule", "active"),
        recreation_interactions(5, None),
    );
    let error = done.unwrap_err();
    assert_eq!(replay.proxy.verify(), Vec::new());
    assert_eq!(
        error.failure.message,
        "Was not able to create rule against tenant falcon - Error Code 400; rule cs-rule-1 \
         was deleted from tenant falcon to remove its stop bound and was not created again: \
         deploy it again to create it"
    );
    assert_eq!(
        error.scope,
        opentide_connectors::connector::DeployScope::Rule
    );
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(
        partial
            .warnings
            .iter()
            .map(|warning| (warning.code.as_str(), warning.raised))
            .collect::<Vec<_>>(),
        [("crowdstrike_rule_deleted", true)]
    );
    // What the command line does with it: the stored id is forgotten.
    let plan = Plan {
        stored: Some("cs-rule-1"),
        keeps: keeps(PlatformId::Crowdstrike),
        refusal: None,
        absent_on_not_found: false,
    };
    assert!(matches!(
        settle(Err(error), &plan),
        RuleOutcome::RuleFailed {
            state: StateChange::Forget,
            ..
        }
    ));
}

/// A `DELETE` the tenant refuses leaves the rule where it is: nothing is
/// created (the replay holds no `POST`), and the rule's id stays.
#[test]
fn crowdstrike_a_removed_stop_whose_delete_fails_creates_nothing() {
    let mut interactions = recreation_interactions(1, None);
    interactions.pop();
    interactions[2].response.status = 403;
    let (done, replay) = deploy_through(
        Operation::Update,
        update("cs-rule-1", "Encoded PowerShell", "active"),
        interactions,
    );
    let error = done.unwrap_err();
    assert_eq!(replay.proxy.verify(), Vec::new());
    assert_eq!(
        error.failure.message,
        "Was not able to delete rule with ID cs-rule-1 against tenant falcon - Error Code 403"
    );
    assert!(error.partial.is_none());
    let plan = Plan {
        stored: Some("cs-rule-1"),
        keeps: keeps(PlatformId::Crowdstrike),
        refusal: None,
        absent_on_not_found: false,
    };
    assert!(matches!(
        settle(Err(error), &plan),
        RuleOutcome::RuleFailed {
            state: StateChange::None,
            ..
        }
    ));
}

/// What deployment state does with a recreated rule's outcome: the new id
/// replaces the stored one (an update's answered id is recorded).
#[test]
fn crowdstrike_a_recreated_rule_records_its_new_id() {
    let created = r#"{"meta":{},"resources":[{"id":"cs-rule-2"}],"errors":[]}"#;
    let (done, _replay) = deploy_through(
        Operation::Update,
        update("cs-rule-1", "Encoded PowerShell", "active"),
        recreation_interactions(1, Some(created)),
    );
    let done = done.unwrap();
    let plan = Plan {
        stored: Some("cs-rule-1"),
        keeps: keeps(PlatformId::Crowdstrike),
        refusal: None,
        absent_on_not_found: false,
    };
    let RuleOutcome::Done { state, applied, .. } = settle(Ok(done), &plan) else {
        panic!("the rule is deployed");
    };
    assert_eq!(
        state,
        StateChange::Record(RemoteId::Text("cs-rule-2".into()))
    );
    assert_eq!(applied, Applied::Updated);
}

/// A tenant that holds no stop for a rule whose update sends none is not a
/// removed stop: the `PATCH` is as before (or nothing, when unchanged).
#[test]
fn crowdstrike_an_update_without_a_stop_the_tenant_does_not_hold_is_not_recreated() {
    let tuned = "Encoded PowerShell (tuned)";
    let (done, replay) = update_after_read(
        Operation::Update,
        update("cs-rule-1", tuned, "active"),
        (
            200,
            &held_rule_body("cs-rule-1", "Encoded PowerShell", "active"),
        ),
        Some(2),
    );
    let done = done.unwrap();
    assert!(done.events.is_empty());
    assert_eq!(done.remote_id.as_deref(), Some("cs-rule-1"));
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// A block with no start bound sends no `start_on` (CrowdStrike requires
/// one): a `start_on` the tenant holds is not a difference, so a rule that
/// matches otherwise is sent nothing, and a rule that differs is `PATCH`ed
/// without one (never recreated: the start is no stop).
#[test]
fn crowdstrike_a_start_the_block_does_not_set_is_the_tenants_and_kept() {
    let tuned = "Encoded PowerShell (tuned)";
    let without_start = |name: &str| {
        let mut body = rule(name, "active");
        let Some(Json::Object(operation)) = body.get_mut("operation") else {
            unreachable!()
        };
        operation.shift_remove("start_on");
        body.insert("id".into(), "cs-rule-1".into());
        serde_json::to_vec(&Json::Array(vec![Json::Object(body)])).unwrap()
    };
    // Held with the start the rule was created with: nothing is sent.
    let (done, replay) = update_after_read(
        Operation::Update,
        without_start(tuned),
        (200, &held_rule_body("cs-rule-1", tuned, "active")),
        None,
    );
    let done = done.unwrap();
    assert!(done.unchanged());
    assert_eq!(done.remote_id.as_deref(), Some("cs-rule-1"));
    assert_eq!(replay.proxy.verify(), Vec::new());
    // A change to the rule is written, as a `PATCH` that holds no start.
    let mut full = cassette_support::cassette("crowdstrike/deploy");
    let patch = full.interactions.remove(2);
    assert_eq!(patch.request.method, "PATCH");
    let patched = {
        let mut patch = patch;
        let body = String::from_utf8(without_start(tuned)).unwrap();
        patch.request.body = opentide_cassette::cassette::Body::Text(body);
        patch
    };
    let delete = full.interactions[3].clone();
    let (done, replay) = deploy_through(
        Operation::Update,
        without_start(tuned),
        vec![
            full.interactions[0].clone(),
            read_of(
                &delete,
                200,
                &held_rule_body("cs-rule-1", "Another name", "active"),
            ),
            patched,
        ],
    );
    let done = done.unwrap();
    assert!(!done.unchanged());
    assert!(done.events.is_empty());
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// A read the tenant refuses, or answers with what is not a list of rules,
/// fails the rule and never falls through to the `PATCH`: the replay holds
/// no write, so one sent would be a mismatch.
#[test]
fn crowdstrike_a_failed_read_before_an_update_fails_the_rule_without_a_write() {
    let tuned = "Encoded PowerShell (tuned)";
    for (status, body, shown) in [
        (403, NOT_SERVED, "credentials refused (HTTP 403)"),
        (404, NOT_SERVED, "tenant route not found (HTTP 404)"),
        (500, NOT_SERVED, "tenant unavailable (HTTP 500)"),
        (
            200,
            "<html>gateway</html>",
            "answer not readable (HTTP 200)",
        ),
    ] {
        let (done, replay) = update_after_read(
            Operation::Update,
            update("cs-rule-1", tuned, "active"),
            (status, body),
            None,
        );
        let error = done.unwrap_err();
        let (message, detail) = refusal(&error);
        assert_eq!(
            message,
            format!(
                "Was not able to read rule with id cs-rule-1 against tenant falcon before \
                 updating it - {shown}"
            ),
            "{status}"
        );
        assert_eq!(detail, None, "{status}: the vendor's text is not shown");
        assert_eq!(replay.proxy.verify(), Vec::new(), "{status}");
    }
}

#[test]
fn crowdstrike_a_body_one_byte_off_fails_the_replay() {
    let replay = replay("crowdstrike/deploy", &[SECRET]);
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new(
        String::new(),
        Operation::Create,
        create("Encoded PowerShelL"),
    );
    let platform = Crowdstrike::new();
    let _ = block_on(async { platform.deployer().unwrap().deploy(cx, &request).await });
    let mismatches = replay.proxy.verify();
    assert_eq!(
        mismatches.first().map(|m| m.index),
        Some(1),
        "{mismatches:?}"
    );
}

fn query(text: &str, limit: usize, index: &[&str], timeout: Duration) -> QueryRequest {
    QueryRequest {
        text: text.to_owned(),
        language: "cql".to_owned(),
        window: window(),
        limit,
        index: index.iter().map(|name| (*name).to_owned()).collect(),
        data_view: None,
        timeout,
    }
}

/// What a search of the run answers.
type Run<'a> = &'a dyn Fn(
    QueryRequest,
) -> Result<opentide_connectors::connector::QueryOutcome, ConnectorError>;

fn a_search_is_polled_until_done_and_cut_to_its_limit(run: Run<'_>) {
    // Polled until done, cut to its limit of 1. Its timeout is too long for
    // the clock (`--timeout 1e300`, an SDK caller's `Duration::MAX`): the
    // wait has no deadline, and no panic adding it to the clock (#2600).
    let first = run(query(
        "#event_simpleName=ProcessRollup2",
        1,
        &[],
        Duration::MAX,
    ))
    .unwrap();
    let columns: Vec<&str> = first.columns.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(columns, ["ComputerName", "aid.id", "aid.cid", "@timestamp"]);
    assert_eq!(
        rows(&first.rows),
        json(
            r#"[{"ComputerName": "ws-01", "aid.id": "a1", "aid.cid": "c1", "@timestamp": 1761465600000}]"#
        )
    );
    assert!(first.truncated);
    // A job with messages is partial (`completeness::crowdstrike`).
    assert_eq!(
        first.warnings,
        [
            "the search hit a limit",
            "plain warning",
            "partial result: Next-Gen SIEM cancelled the search or reported messages on it"
        ]
    );
    assert!(!first.completeness.is_complete());
    assert_eq!(first.vendor_query_id.as_deref(), Some("search-all-job-1"));
    assert_eq!(
        first.sent.as_deref(),
        Some("#event_simpleName=ProcessRollup2\n| head(limit=2)")
    );
    assert_eq!(first.language.as_deref(), Some("cql"));
}

fn a_search_with_its_own_head_is_sent_as_written(run: Run<'_>) {
    // Its own head, sent as written (trimmed); every event that is an object.
    let second = run(query(
        "  #event_simpleName=DnsRequest | head(limit=5)  ",
        DEFAULT_LIMIT,
        &["investigate_view"],
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap();
    assert_eq!(
        rows(&second.rows),
        json(
            r#"[{"ComputerName": "ws-01", "aid.id": "a1", "aid.cid": "c1", "@timestamp": 1761465600000},
                {"ComputerName": "ws-02", "aid.id": "a2", "UserName": "Ünïcode", "tags": ["x", 1]}]"#
        )
    );
    assert_eq!(second.columns.len(), 6);
    assert!(!second.truncated);
    assert_eq!(second.sent, None);
}

fn searches_that_cannot_run_are_refused_or_stopped(run: Run<'_>) {
    // Outlives its timeout: stopped with a DELETE.
    let slow = run(query("x", DEFAULT_LIMIT, &["slow_view"], Duration::ZERO)).unwrap_err();
    assert!(matches!(slow, ConnectorError::QueryTimedOut { .. }));
    assert_eq!(
        refusal(&slow),
        (
            "the search did not finish within 0s on falcon".to_owned(),
            Some("narrow the window or raise --timeout".to_owned())
        )
    );
    // Cancelled by the tenant: stopped too.
    let cancelled = run(query(
        "x",
        DEFAULT_LIMIT,
        &["cancelled_view"],
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    assert_eq!(
        refusal(&cancelled),
        ("the search was cancelled on falcon".to_owned(), None)
    );
    // A 403 names the scope; nothing to stop.
    let forbidden = run(query(
        "x",
        DEFAULT_LIMIT,
        &["forbidden_view"],
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    let ConnectorError::Authentication {
        message,
        status: Some(403),
        ..
    } = &forbidden
    else {
        panic!("{forbidden:?}")
    };
    assert_eq!(
        message,
        "Next-Gen SIEM could not start the search on falcon (HTTP 403): the API client needs \
         the NGSIEM: Read and Write scopes"
    );
    // Two repositories: refused before any request.
    let two = run(query(
        "x",
        DEFAULT_LIMIT,
        &["a", "b"],
        DEFAULT_QUERY_TIMEOUT,
    ))
    .unwrap_err();
    assert_eq!(
        refusal(&two),
        (
            "a Next-Gen SIEM search reads one repository: pass --index once".to_owned(),
            Some("got a, b".to_owned())
        )
    );
}

#[test]
fn crowdstrike_query_jobs_run_and_stop_with_the_documented_requests() {
    let replay = replay("crowdstrike/query", &[SECRET]);
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let registry = registry();
    let runner = registry.get("crowdstrike").unwrap().query_runner().unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let run = |request: QueryRequest| block_on(async { runner.run(cx, &request).await }).unwrap();

    a_search_is_polled_until_done_and_cut_to_its_limit(&run);
    a_search_with_its_own_head_is_sent_as_written(&run);
    searches_that_cannot_run_are_refused_or_stopped(&run);
    assert_eq!(replay.proxy.verify(), Vec::new());
    // One token (expires_in 1799 s) serves every search of the run, where
    // the recording client signed in before each.
    let sign_ins = replay
        .proxy
        .requests()
        .iter()
        .filter(|request| request.url.ends_with("/oauth2/token"))
        .count();
    assert_eq!(sign_ins, 1);
}

#[test]
fn crowdstrike_stops_the_search_a_cancelled_run_stops_waiting_for() {
    // The run is cancelled while the job polls: the job is still stopped
    // (the DELETE goes out on a token of its own), and the run reports the
    // cancellation. Recorded: the second search, cut after its first poll.
    let replay = replay("crowdstrike/query", &[SECRET]);
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let runner = Crowdstrike::new();
    let request = query(
        "#event_simpleName=ProcessRollup2",
        1,
        &[],
        DEFAULT_QUERY_TIMEOUT,
    );
    // Cancel between the first poll and the second (0.5 s apart): once the proxy has the first
    // poll (the third request), not on a timer that could fire before it. A cancel while that
    // poll is still answered stops the search the same way: the poll was sent. The proxy is read
    // from a thread of its own (it blocks on a runtime of its own). The watcher stops when the
    // run ends, even by a panic (`Done` sets the flag on drop, unwinding included), and after
    // 10 s at most, so a run that never reaches the first poll fails instead of hanging the scope.
    struct Done<'a>(&'a std::sync::atomic::AtomicBool);
    impl Drop for Done<'_> {
        fn drop(&mut self) {
            self.0.store(true, std::sync::atomic::Ordering::SeqCst);
        }
    }
    let done = std::sync::atomic::AtomicBool::new(false);
    let outcome = std::thread::scope(|scope| {
        scope.spawn(|| {
            let deadline = std::time::Instant::now() + Duration::from_secs(10);
            while !done.load(std::sync::atomic::Ordering::SeqCst)
                && replay.proxy.requests().len() < 3
                && std::time::Instant::now() < deadline
            {
                std::thread::sleep(Duration::from_millis(2));
            }
            cancel.cancel();
        });
        let _done = Done(&done);
        block_on(opentide_connectors::connector::QueryRunner::run(
            &runner, cx, &request,
        ))
        .unwrap()
    });
    assert!(
        matches!(outcome, Err(ConnectorError::Cancelled)),
        "{outcome:?}"
    );
    // Opentide 0.23.0's run polled again; this one stopped instead: the
    // DELETE is the fourth request, and nothing after it was sent.
    let mismatches = replay.proxy.verify();
    assert_eq!(mismatches[0].index, 3, "{mismatches:?}");
    assert!(mismatches[0].detail.contains("DELETE"), "{}", mismatches[0]);
    assert!(
        mismatches[1..]
            .iter()
            .all(|mismatch| mismatch.detail.ends_with("was recorded and never sent")),
        "{mismatches:?}"
    );
}

/// #1142: a search the API answers with a redirect it cannot follow (a 307
/// without `Location`) is refused, not read as a started job.
#[test]
fn crowdstrike_a_redirect_answer_is_a_refusal() {
    let full = cassette_support::cassette("crowdstrike/query");
    let mut started = full.interactions[1].clone();
    started.response.status = 307;
    started
        .response
        .headers
        .retain(|(name, _)| name != "location");
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(
            &full.scenario,
            full.recorded_from,
            vec![full.interactions[0].clone(), started],
        ),
        &[SECRET],
    );
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = query(
        "#event_simpleName=ProcessRollup2",
        1,
        &[],
        DEFAULT_QUERY_TIMEOUT,
    );
    let outcome = block_on(async {
        opentide_connectors::connector::QueryRunner::run(&Crowdstrike::new(), cx, &request).await
    })
    .unwrap();
    let error = outcome.unwrap_err();
    assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    assert!(error.to_string().contains("(HTTP 307)"), "{error}");
}

/// Opening the tenant signs in, as `opentide deploy` does before any rule
/// (#1954): a refused sign-in fails the tenant there, nothing but the sign-in
/// is sent, and a deploy on the opened tenant reuses the token.
#[test]
fn crowdstrike_opening_the_tenant_signs_in_once() {
    use opentide_connectors::connector::{DeployScope, Deployer};
    let full = cassette_support::cassette("crowdstrike/deploy");
    let mut refused = full.interactions[0].clone();
    refused.response.status = 401;
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(&full.scenario, full.recorded_from, vec![refused]),
        &[SECRET],
    );
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let error = block_on(async { Crowdstrike::new().open(cx).await })
        .unwrap()
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant, "{error:?}");
    assert!(error.failure.message.contains("HTTP 401"), "{error:?}");
    assert_eq!(replay.proxy.verify(), Vec::new());
    assert_eq!(replay.proxy.requests().len(), 1, "only the sign-in is sent");
}

/// A sign-in CrowdStrike refuses (a wrong secret's 401) fails the tenant,
/// as `opentide deploy` stops it: no rule can deploy without a token, and
/// nothing but the sign-in is sent.
#[test]
fn crowdstrike_a_refused_sign_in_fails_the_tenant() {
    let full = cassette_support::cassette("crowdstrike/deploy");
    let mut signed = full.interactions[0].clone();
    signed.response.status = 401;
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(&full.scenario, full.recorded_from, vec![signed]),
        &[SECRET],
    );
    let (tenant, http) = tenant(
        &replay,
        "crowdstrike",
        "falcon",
        SETUP,
        &crowdstrike::http_defaults(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let request = DeployRequest::new("rule", Operation::Create, create("Refused sign-in"));
    let error = block_on(async {
        opentide_connectors::connector::Deployer::deploy(&Crowdstrike::new(), cx, &request).await
    })
    .unwrap()
    .unwrap_err();
    assert_eq!(
        error.scope,
        opentide_connectors::connector::DeployScope::Tenant,
        "{error:?}"
    );
    assert!(error.failure.message.contains("HTTP 401"), "{error:?}");
    assert_eq!(replay.proxy.verify(), Vec::new());
}

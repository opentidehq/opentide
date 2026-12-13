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
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Platform, Registry};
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
            "Encoded PowerShell — Ünïcode \"quoted\"".into(),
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

/// The rule as Falcon reads it back: *name* and *status* in `rule`'s other
/// members, with the members Falcon writes itself.
fn held(name: &str, status: &str) -> Json {
    let mut held = rule(name, status);
    for (key, value) in [
        ("id", "cs-rule-1"),
        ("created_on", "2025-04-01T00:00:00Z"),
        ("last_updated_on", "2025-04-02T00:00:00Z"),
        ("user_id", "someone"),
    ] {
        held.insert(key.into(), value.into());
    }
    held.insert("version".into(), Json::Int(3));
    Json::Object(held)
}

/// A read of rule *id* answered *status* with *body*, as the deploy sends it.
fn read(id: &str, status: u16, body: &Json) -> opentide_cassette::Interaction {
    let answer = Json::object([
        ("meta", Json::object([("query_time", Json::Float(0.012))])),
        ("resources", Json::Array(vec![body.clone()])),
        ("errors", Json::Array(Vec::new())),
    ]);
    read_answer(id, status, &answer.to_compact())
}

fn read_answer(id: &str, status: u16, answer: &str) -> opentide_cassette::Interaction {
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    let mut interaction = recorded.interactions[2].clone();
    interaction.request.method = "GET".into();
    interaction.request.url =
        format!("https://api.eu-1.crowdstrike.com/correlation-rules/entities/rules/v1?ids={id}");
    interaction.request.body = opentide_cassette::Body::Text(String::new());
    interaction.response.status = status;
    interaction.response.body = opentide_cassette::Body::Text(answer.to_owned());
    interaction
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
    // Each update (interactions 2, 3 and 6) reads the rule first, and finds
    // it as an earlier deploy left it: the writes follow.
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    let mut interactions = recorded.interactions.clone();
    for (index, name, status) in [
        (6, "Encoded PowerShell", "active"),
        (3, "Encoded PowerShell (tuned)", "active"),
        (2, "Encoded PowerShell", "active"),
    ] {
        interactions.insert(index, read("cs-rule-1", 200, &held(name, status)));
    }
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(
            &recorded.scenario,
            recorded.recorded_from.clone(),
            interactions,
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
    assert_eq!(refused.failure_code(), "command_failed");
    assert_eq!(replay.proxy.verify(), Vec::new());
}

/// A deploy of *operation* on rule *id* with *body* against a tenant whose
/// replay is *interactions* after the sign-in, and the requests it sent
/// (method and URL, in order).
fn deploy_against(
    interactions: Vec<opentide_cassette::Interaction>,
    operation: Operation,
    id: &str,
    body: Vec<u8>,
) -> (
    Result<opentide_connectors::connector::DeployOutcome, DeployError>,
    Vec<(String, String)>,
) {
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    let mut all = vec![recorded.interactions[0].clone()];
    all.extend(interactions);
    // A write in the replay is the one under test: the replay holds the
    // request to its bytes, the body checked and the body sent the same.
    for interaction in &mut all {
        if interaction.request.method == "PATCH" {
            interaction.request.body =
                opentide_cassette::Body::Text(String::from_utf8(body.clone()).unwrap());
        }
    }
    let replay = cassette_support::replay_cassette(
        opentide_cassette::Cassette::new(&recorded.scenario, recorded.recorded_from.clone(), all),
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
    let request = DeployRequest::new(id.to_owned(), operation, body);
    let outcome = block_on(async {
        opentide_connectors::connector::Deployer::deploy(&Crowdstrike::new(), cx, &request).await
    })
    .unwrap();
    assert_eq!(replay.proxy.verify(), Vec::new());
    let sent = replay
        .proxy
        .requests()
        .into_iter()
        .map(|request| (request.method, request.url))
        .collect();
    (outcome, sent)
}

const RULES_URL: &str = "https://api.eu-1.crowdstrike.com/correlation-rules/entities/rules/v1";

#[test]
fn crowdstrike_a_rule_held_as_the_update_has_it_is_sent_nothing() {
    for (operation, status) in [
        (Operation::Update, "active"),
        (Operation::Disable, "inactive"),
    ] {
        let (outcome, sent) = deploy_against(
            vec![read("cs-rule-1", 200, &held("Encoded PowerShell", status))],
            operation,
            "cs-rule-1",
            update("cs-rule-1", "Encoded PowerShell", status),
        );
        let outcome = outcome.unwrap();
        assert!(outcome.unchanged(), "{operation:?}");
        assert_eq!(outcome.remote_id.as_deref(), Some("cs-rule-1"));
        assert_eq!(outcome.operation, operation);
        assert!(outcome.warnings.is_empty());
        assert_eq!(
            outcome.events[0].fields,
            vec![("rule_id".to_owned(), "cs-rule-1".to_owned())]
        );
        // The sign-in and the read, and no write.
        assert_eq!(
            sent,
            vec![
                (
                    "POST".to_owned(),
                    "https://api.eu-1.crowdstrike.com/oauth2/token".to_owned()
                ),
                ("GET".to_owned(), format!("{RULES_URL}?ids=cs-rule-1")),
            ]
        );
    }
}

#[test]
fn crowdstrike_a_rule_held_differently_is_read_once_and_written_once() {
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    let write = recorded.interactions[2].clone();
    let (outcome, sent) = deploy_against(
        vec![
            read("cs-rule-1", 200, &held("Encoded PowerShell", "active")),
            write,
        ],
        Operation::Update,
        "cs-rule-1",
        update("cs-rule-1", "Encoded PowerShell (tuned)", "active"),
    );
    let outcome = outcome.unwrap();
    assert!(!outcome.unchanged());
    assert_eq!(outcome.remote_id.as_deref(), Some("cs-rule-1"));
    assert!(outcome.events.is_empty());
    assert_eq!(
        sent[1..].to_vec(),
        vec![
            ("GET".to_owned(), format!("{RULES_URL}?ids=cs-rule-1")),
            ("PATCH".to_owned(), RULES_URL.to_owned()),
        ]
    );
}

/// A change made on the tenant by hand is written over, a cleared tactic
/// the tenant still holds included: the update sends `""` and the tenant's
/// `TA0002` is a difference.
#[test]
fn crowdstrike_a_tactic_the_block_dropped_but_the_tenant_holds_is_written() {
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    let mut dropped = rule("Encoded PowerShell", "active");
    dropped.shift_remove("tactic");
    let mut cleared = dropped.clone();
    cleared.insert("tactic".into(), "".into());
    cleared.insert("technique".into(), "".into());
    cleared.insert("id".into(), "cs-rule-1".into());
    let body = serde_json::to_vec(&Json::Array(vec![Json::Object(cleared)])).unwrap();
    // The tenant holds TA0002: the clear is written.
    let (outcome, sent) = deploy_against(
        vec![
            read("cs-rule-1", 200, &held("Encoded PowerShell", "active")),
            recorded.interactions[2].clone(),
        ],
        Operation::Update,
        "cs-rule-1",
        body.clone(),
    );
    // The recorded write holds the recorded body: only the request shape is checked here.
    let _ = outcome;
    assert_eq!(sent.last().unwrap().0, "PATCH");
    // The tenant holds none: nothing is sent.
    let mut held_rule = held("Encoded PowerShell", "active");
    if let Json::Object(object) = &mut held_rule {
        object.shift_remove("tactic");
    }
    let (outcome, sent) = deploy_against(
        vec![read("cs-rule-1", 200, &held_rule)],
        Operation::Update,
        "cs-rule-1",
        body,
    );
    assert!(outcome.unwrap().unchanged());
    assert_eq!(sent.len(), 2, "{sent:?}");
}

#[test]
fn crowdstrike_a_rule_the_tenant_does_not_hold_is_written_as_before() {
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    for answer in [
        read_answer(
            "cs-rule-1",
            404,
            r#"{"errors":[{"code":404,"message":"not found"}]}"#,
        ),
        read_answer(
            "cs-rule-1",
            200,
            r#"{"meta":{},"resources":[],"errors":[]}"#,
        ),
    ] {
        let (outcome, sent) = deploy_against(
            vec![answer, recorded.interactions[2].clone()],
            Operation::Update,
            "cs-rule-1",
            update("cs-rule-1", "Encoded PowerShell (tuned)", "active"),
        );
        assert!(!outcome.unwrap().unchanged());
        assert_eq!(sent.len(), 3, "{sent:?}");
        assert_eq!(sent[2], ("PATCH".to_owned(), RULES_URL.to_owned()));
    }
}

#[test]
fn crowdstrike_a_read_the_tenant_refuses_fails_the_rule_and_writes_nothing() {
    for status in [400, 401, 403, 500] {
        let (outcome, sent) = deploy_against(
            vec![read_answer(
                "cs-rule-1",
                status,
                r#"{"errors":[{"code":0,"message":"nope"}]}"#,
            )],
            Operation::Update,
            "cs-rule-1",
            update("cs-rule-1", "Encoded PowerShell (tuned)", "active"),
        );
        let error = outcome.map_err(DeployError::into_connector).unwrap_err();
        // A 401 gets one new token and one resend (the cassette holds none).
        if status != 401 {
            assert_eq!(
                refusal(&error).0,
                format!(
                    "Was not able to read rule with id cs-rule-1 against tenant falcon - Error Code {status}"
                )
            );
            assert_eq!(error.failure_code(), "command_failed");
            assert_eq!(sent.len(), 2, "{status}: {sent:?}");
            assert_eq!(sent[1].0, "GET");
        }
    }
}

#[test]
fn crowdstrike_the_rule_id_is_a_query_value() {
    let id = "a b&ids=c#d";
    let (outcome, sent) = deploy_against(
        vec![read(
            "a+b%26ids%3Dc%23d",
            200,
            &held("Encoded PowerShell", "active"),
        )],
        Operation::Update,
        id,
        update(id, "Encoded PowerShell", "active"),
    );
    assert!(outcome.unwrap().unchanged());
    assert_eq!(
        sent[1],
        (
            "GET".to_owned(),
            format!("{RULES_URL}?ids=a+b%26ids%3Dc%23d")
        )
    );
}

#[test]
fn crowdstrike_a_body_that_is_not_one_rule_is_sent_without_a_read() {
    let recorded = cassette_support::cassette("crowdstrike/deploy");
    for body in [
        b"{}".to_vec(),
        b"[]".to_vec(),
        b"not json".to_vec(),
        b"[{},{}]".to_vec(),
    ] {
        let (outcome, sent) = deploy_against(
            vec![recorded.interactions[2].clone()],
            Operation::Update,
            "cs-rule-1",
            body,
        );
        let _ = outcome;
        assert_eq!(sent.len(), 2, "{sent:?}");
        assert_eq!(sent[1].0, "PATCH");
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
    assert_eq!(first.warnings, ["the search hit a limit", "plain warning"]);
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
    assert_eq!(
        refusal(&forbidden),
        (
            "Next-Gen SIEM could not start the search on falcon (HTTP 403)".to_owned(),
            Some("the API client needs the NGSIEM: Read scope".to_owned())
        )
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

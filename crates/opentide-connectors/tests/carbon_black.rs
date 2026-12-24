//! Carbon Black Cloud against the cassettes recorded from the Python client
//! (cbc_sdk; `tests/cassettes/carbon_black/`, `cargo xtask cassettes record
//! carbon_black/<scenario>`): every request the connector sends must be the
//! Python client's, in order (a JSON body as the same data), and the answers must read as
//! Python read them (the outcomes `client.py` printed).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use opentide_cassette::cassette::{Body, Interaction};
use opentide_compile::json::Json;
use opentide_connectors::ConnectorError;
use opentide_connectors::carbon_black::{
    self, CarbonBlack, Deployed, Elsewhere, ReportChange, ReportDeploy,
};
use opentide_connectors::connector::QueryRequest;
use opentide_connectors::runtime::block_on;
use support::{Replayed, fixture, items, text, window};

const SETUP: &str = r#"
ssl = true
url = "https://cbc.invalid"
org_key = "ORGKEY01"
token = "$CBC_TOKEN"
watchlist = "opentide"
"#;

fn replay(scenario: &str) -> Replayed {
    Replayed::start(
        scenario,
        carbon_black::PLATFORM,
        SETUP,
        "CBC_TOKEN",
        &carbon_black::http_settings(Duration::from_secs(120)),
    )
}

/// What `_deploy_to_org` works out for one step of `client.py`: tags are
/// the status and the block's own (the rules have no detection model). A
/// step's `report` (the key opentide 0.23.0 had) is not read: since
/// platform-carbon-black-cloud 1.4 each rule is its own report (#3619).
fn plan(step: &Json, now: i64) -> ReportDeploy {
    let status = text(step.get("status").unwrap());
    let name = text(step.get("name").unwrap()).trim().to_owned();
    let mut tags = vec![status.to_owned()];
    if let Some(Json::Array(extra)) = step.get("tags") {
        tags.extend(extra.iter().map(|tag| text(tag).to_owned()));
    }
    let severity = match text(step.get("alert_severity").unwrap()) {
        "High" => 8,
        other => panic!("{other}"),
    };
    ReportDeploy {
        uuid: text(step.get("uuid").unwrap()).to_owned(),
        description: text(step.get("description").unwrap()).trim().to_owned(),
        query: text(step.get("query").unwrap()).to_owned(),
        deployment: !matches!(status, "DISABLED" | "REMOVED"),
        tags,
        severity,
        watchlist: text(step.get("watchlist").unwrap()).to_owned(),
        name,
        now,
    }
}

/// The index, in `carbon_black/deploy`, of the `PUT` that replaces the rule's
/// own report in the second step: its lookup (interaction 6) already answers
/// the report as that `PUT` sends it, so a deploy sends none.
const UPDATE_WRITE: usize = 7;

/// The interactions, in `carbon_black/deploy`, of the steps `shared` and
/// `retire-shared`: opentide 0.23.0 put a second rule's IOC into the other
/// rule's report, then took it out. Since platform-carbon-black-cloud 1.4 no
/// deploy shares a report (#3619); their answers are the reports such a
/// deploy left behind ([`shared_report`]).
const SHARED_STEPS: std::ops::RangeInclusive<usize> = 8..=15;

/// The steps of `client.py` a deploy of 1.4 makes: all but `shared` and
/// `retire-shared`.
fn own_steps(inputs: &Json) -> Vec<&Json> {
    items(inputs.get("deploy").unwrap())
        .iter()
        .filter(|step| !matches!(text(step.get("label").unwrap()), "shared" | "retire-shared"))
        .collect()
}

/// The recording as a deploy of an unchanged report sends it: without the
/// second step's `PUT` (the tenant's report is the body it would send), nor
/// the shared steps.
fn unchanged_second_step() -> Replayed {
    start(unchanged_second_step_cassette(usize::MAX))
}

/// [`unchanged_second_step`]'s recording, cut to its first *len* interactions.
fn unchanged_second_step_cassette(len: usize) -> opentide_cassette::Cassette {
    let recorded = support::cassette("carbon_black/deploy");
    let interactions = recorded
        .interactions
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != UPDATE_WRITE && !SHARED_STEPS.contains(index))
        .map(|(_, interaction)| interaction.clone())
        .take(len)
        .collect();
    opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    )
}

fn start(cassette: opentide_cassette::Cassette) -> Replayed {
    Replayed::start_with(
        cassette,
        carbon_black::PLATFORM,
        SETUP,
        "CBC_TOKEN",
        &carbon_black::http_settings(Duration::from_secs(120)),
    )
}

#[test]
fn carbon_black_deploy_sends_the_documented_requests() {
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let tenant = unchanged_second_step();
    let connector = CarbonBlack::default();
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for step in own_steps(&inputs) {
            outcomes.push(
                connector
                    .deploy_report(tenant.cx(), &plan(step, *now))
                    .await,
            );
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let changes: Vec<Option<Deployed>> = outcomes[..3]
        .iter()
        .map(|outcome| outcome.as_ref().ok().cloned())
        .collect();
    let alone = |change| {
        Some(Deployed {
            change,
            elsewhere: Vec::new(),
            left: Vec::new(),
        })
    };
    assert_eq!(
        changes,
        [
            alone(ReportChange::Created),
            alone(ReportChange::Unchanged),
            alone(ReportChange::Deleted),
        ]
    );
    match &outcomes[3] {
        Err(error @ ConnectorError::Refused { .. }) => assert_eq!(
            error.text(),
            "The CBC Deployer cannot create a detection in a nonexistent Watchlist: absent. \
             Create it on the console before retriggering deployment."
        ),
        other => panic!("{other:?}"),
    }
}

#[test]
fn carbon_black_a_single_byte_off_fails() {
    let inputs = fixture("carbon_black");
    // The report stamped one second later: the create's body differs.
    let step = plan(&items(inputs.get("deploy").unwrap())[0], 1_793_088_001);
    let tenant = replay("carbon_black/deploy");
    let _ = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &step)
            .await
    });
    let mismatches = tenant.verify();
    assert_eq!(
        mismatches.first().map(|m| m.index),
        Some(2),
        "{mismatches:?}"
    );
    assert!(mismatches[0].detail.starts_with("bodies differ at byte "));
}

#[test]
fn carbon_black_query_sends_the_documented_requests() {
    let inputs = fixture("carbon_black");
    let query = inputs.get("query").unwrap();
    let window = window(query.get("window").unwrap());
    let tenant = replay("carbon_black/query");
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for item in items(query.get("queries").unwrap()) {
            let mut request = QueryRequest::new(text(item.get("text").unwrap()), "lucene", window);
            request.limit = usize::try_from(match item.get("limit").unwrap() {
                Json::Int(limit) => *limit,
                _ => 100,
            })
            .unwrap();
            outcomes.push(CarbonBlack::default().run(tenant.cx(), &request).await);
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let first = outcomes[0].as_ref().unwrap();
    assert_eq!(
        first
            .columns
            .iter()
            .map(|c| c.name.as_str())
            .collect::<Vec<_>>(),
        [
            "process_name",
            "process_pid",
            "device_name",
            "device_timestamp",
            "process_guid",
            "backend_timestamp",
            "process_hash",
            "parent.name",
            "parent.pid"
        ]
    );
    assert_eq!(first.rows.len(), 2);
    assert!(first.truncated);
    assert_eq!(first.rows[1].get("parent.pid"), Some(&Json::Int(102)));
    let empty = outcomes[1].as_ref().unwrap();
    assert!(empty.rows.is_empty() && empty.columns.is_empty() && !empty.truncated);
    let refusals: Vec<String> = outcomes[2..]
        .iter()
        .map(|outcome| match outcome {
            Err(error @ ConnectorError::Refused { .. }) => error.text(),
            // A 403 is the credential's role, not the query (#4777).
            Err(ConnectorError::Authentication {
                message,
                status: Some(403),
                ..
            }) => message.clone(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        refusals,
        [
            "Carbon Black Cloud refused the query on replayed: Invalid query: \
             {\"query\":\"process_name:(cmd.exe\",\"sort\":null,\"time_range\":\
             {\"end\":\"2026-10-27T08:00:00.000Z\",\"start\":\"2026-10-26T08:00:00.000Z\"}}: \
             unbalanced parenthesis",
            "Carbon Black Cloud answered HTTP 403 Forbidden to POST \
             https://cbc.invalid/api/investigate/v2/orgs/ORGKEY01/processes/search_jobs: \
             {\"error_code\": \"FORBIDDEN\", \"message\": \"Access denied to process search\"}",
        ]
    );
}

#[test]
fn carbon_black_validate_asks_search_validation() {
    let inputs = fixture("carbon_black");
    let validate = inputs.get("validate").unwrap();
    let window = window(validate.get("window").unwrap());
    let tenant = replay("carbon_black/validate");
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for query in items(validate.get("queries").unwrap()) {
            let request = QueryRequest::new(text(query), "lucene", window).for_check();
            outcomes.push(CarbonBlack::default().check(tenant.cx(), &request).await);
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert!(outcomes[0].is_ok());
    match &outcomes[1] {
        Err(error @ ConnectorError::Refused { .. }) => assert_eq!(
            error.text(),
            "Carbon Black Cloud refused the query on replayed: ensure each term has a value, and \
             escape slashes, colons and spaces"
        ),
        other => panic!("{other:?}"),
    }
}

/// A query's validation only reads it, so a 503 is sent again and the next
/// answer is the check's (#3425).
#[test]
fn carbon_black_a_transient_answer_to_a_validation_is_sent_again() {
    let full = support::cassette("carbon_black/validate");
    let mut unavailable = full.interactions[0].clone();
    unavailable.response.status = 503;
    unavailable.response.body = opentide_cassette::cassette::Body::Text("{}".into());
    let cassette = opentide_cassette::Cassette::new(
        &full.scenario,
        full.recorded_from.clone(),
        vec![unavailable, full.interactions[0].clone()],
    );
    let mut settings = carbon_black::http_settings(Duration::from_secs(120));
    assert_eq!(
        settings.retry,
        opentide_connectors::retry::RetryPolicy::standard()
    );
    settings.retry.base_delay = Duration::from_millis(1);
    let tenant = Replayed::start_with(
        cassette,
        carbon_black::PLATFORM,
        SETUP,
        "CBC_TOKEN",
        &settings,
    );
    let inputs = fixture("carbon_black");
    let validate = inputs.get("validate").unwrap();
    let window = window(validate.get("window").unwrap());
    let query = &items(validate.get("queries").unwrap())[0];
    let request = QueryRequest::new(text(query), "lucene", window).for_check();
    let outcome =
        block_on(async { CarbonBlack::default().check(tenant.cx(), &request).await }).unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert!(outcome.is_ok(), "{outcome:?}");
}

/// The same steps through the `Deployer`, as `opentide deploy` sends them:
/// the report's fields as the body, a retirement as a delete, the request's
/// clock as the report's timestamp. The requests are the recording's, and a
/// deleted report is said (`report_deleted_with_rule`), not raised.
#[test]
fn carbon_black_the_deployer_sends_the_documented_requests() {
    use opentide_connectors::connector::{DeployScope, DeployWarning, Deployer};
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let now = jiff::Timestamp::from_second(*now).unwrap();
    let tenant = unchanged_second_step();
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for step in own_steps(&inputs) {
            outcomes.push(
                CarbonBlack::default()
                    .deploy(tenant.cx(), &request_of(&plan(step, 0), now))
                    .await,
            );
        }
        outcomes
    })
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    // The unchanged report says so, and is still the rule's remote id.
    let second = outcomes[1].as_ref().unwrap();
    assert!(second.unchanged(), "{second:?}");
    assert_eq!(
        second
            .events
            .iter()
            .map(|event| event.name.as_str())
            .collect::<Vec<_>>(),
        ["rule_unchanged"]
    );
    assert_eq!(
        second.remote_id.as_deref(),
        Some(plan(own_steps(&inputs)[1], 0).uuid.as_str())
    );
    assert!(outcomes[0].as_ref().unwrap().events.is_empty());
    assert!(!outcomes[2].as_ref().unwrap().unchanged());
    let warnings: Vec<Vec<DeployWarning>> = outcomes[..3]
        .iter()
        .map(|outcome| outcome.as_ref().unwrap().warnings.clone())
        .collect();
    let [deleted] = warnings[2].as_slice() else {
        panic!("{warnings:?}")
    };
    assert_eq!(deleted.code, "report_deleted_with_rule");
    // It names the report, the rule's name, as the command line logs it.
    assert_eq!(deleted.message, plan(own_steps(&inputs)[2], 0).name);
    assert!(!deleted.raised);
    assert!(warnings[..2].iter().all(Vec::is_empty), "{warnings:?}");
    // The watchlist that does not exist fails the rule.
    let refused = outcomes[3].as_ref().unwrap_err();
    assert_eq!(refused.scope, DeployScope::Rule);
    assert_eq!(refused.failure.code, "tenant_refused");
}

/// The request `opentide deploy` sends the Deployer for *plan* at *now*: the
/// report's fields as the body, a retirement as a delete.
fn request_of(
    plan: &ReportDeploy,
    now: jiff::Timestamp,
) -> opentide_connectors::connector::DeployRequest {
    use opentide_connectors::connector::{DeployRequest, Operation};
    let body = serde_json::json!({
        "uuid": plan.uuid,
        "name": plan.name,
        "description": plan.description,
        "query": plan.query,
        "tags": plan.tags,
        "severity": plan.severity,
        "watchlist": plan.watchlist,
    });
    let operation = if plan.deployment {
        Operation::Update
    } else {
        Operation::Delete
    };
    DeployRequest::new(
        plan.uuid.clone(),
        operation,
        serde_json::to_vec(&body).unwrap(),
    )
    .at(now)
}

/// A retirement whose report the watchlist does not hold reads the watchlist
/// and its reports and writes nothing: a delete is gone already
/// (`RULE_GONE`, #3849), counted as no delete; a disable is no event.
#[test]
fn carbon_black_a_delete_whose_report_the_watchlist_lacks_is_gone() {
    use opentide_connectors::connector::{DeployRequest, Deployer, Operation};
    let inputs = fixture("carbon_black");
    // The first step's report, which the tenant does not hold yet.
    let step = plan(&items(inputs.get("deploy").unwrap())[0], 0);
    let body = serde_json::json!({
        "uuid": step.uuid,
        "name": step.name,
        "description": step.description,
        "query": step.query,
        "tags": step.tags,
        "severity": step.severity,
        "watchlist": step.watchlist,
    });
    for (operation, events) in [
        (Operation::Delete, &["rule_gone"][..]),
        (Operation::Disable, &[][..]),
    ] {
        let mut recorded = support::cassette("carbon_black/deploy");
        // The lookup: the watchlists, then the one report they list.
        recorded.interactions.truncate(2);
        let tenant = start(recorded);
        let request = DeployRequest::new(
            step.uuid.clone(),
            operation,
            serde_json::to_vec(&body).unwrap(),
        );
        let done = block_on(async { CarbonBlack::default().deploy(tenant.cx(), &request).await })
            .unwrap()
            .unwrap();
        assert_eq!(tenant.verify(), Vec::new(), "{operation:?}");
        assert_eq!(
            done.events
                .iter()
                .map(|event| event.name.as_str())
                .collect::<Vec<_>>(),
            events,
            "{operation:?}"
        );
        assert_eq!(done.gone(), operation == Operation::Delete);
        assert!(done.warnings.is_empty());
        assert_eq!(done.remote_id, None);
    }
}

/// The rule's own report as the tenant holds it, answered by lookup
/// (interaction 6), edited by *edit*; the deploy that follows.
fn second_step_over(edit: impl FnOnce(&mut serde_json::Value)) -> (Replayed, ReportChange) {
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let step = plan(&items(inputs.get("deploy").unwrap())[1], *now);
    let mut recorded = support::cassette("carbon_black/deploy");
    let Body::Text(answer) = &mut recorded.interactions[6].response.body else {
        panic!("the lookup's answer is text");
    };
    let mut held: serde_json::Value = serde_json::from_str(answer).unwrap();
    edit(&mut held);
    *answer = held.to_string();
    // The first step's writes are not under test.
    recorded.interactions.drain(..4);
    // The lookup's three reads and the one write.
    recorded.interactions.truncate(4);
    let tenant = start(recorded);
    let change = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &step)
            .await
    })
    .unwrap()
    .unwrap();
    assert!(change.elsewhere.is_empty(), "{change:?}");
    (tenant, change.change)
}

/// The report the tenant holds is the report the deploy would send (its
/// timestamp aside): nothing is written, the lookup's three reads alone.
#[test]
fn carbon_black_a_report_held_as_sent_is_read_and_not_written() {
    // The create's four calls, then the second step's three reads.
    let tenant = start(unchanged_second_step_cassette(7));
    let inputs = fixture("carbon_black");
    let now = 1_793_088_000;
    let steps = items(inputs.get("deploy").unwrap());
    let _ = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &plan(&steps[0], now))
            .await
    });
    let before = tenant.proxy.requests().len();
    let change2 = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &plan(&steps[1], now + 60))
            .await
    })
    .unwrap()
    .unwrap();
    assert_eq!(change2.change, ReportChange::Unchanged);
    assert!(change2.elsewhere.is_empty(), "{change2:?}");
    let sent: Vec<(String, String)> = tenant.proxy.requests()[before..]
        .iter()
        .map(|request| (request.method.clone(), request.url.clone()))
        .collect();
    assert!(sent.iter().all(|(method, _)| method == "GET"), "{sent:?}");
    assert_eq!(sent.len(), 3, "{sent:?}");
    assert!(sent[2].1.ends_with("/reports/report-1"), "{sent:?}");
    assert_eq!(tenant.verify(), Vec::new());
}

/// The same lookup, the report differing in what the deploy sends (a
/// severity the tenant holds lower): exactly one `PUT`, the recorded one.
#[test]
fn carbon_black_a_report_that_differs_is_read_then_written_once() {
    let (tenant, change) = second_step_over(|held| held["severity"] = serde_json::json!(3));
    assert_eq!(change, ReportChange::Updated);
    let puts: Vec<_> = tenant
        .proxy
        .requests()
        .into_iter()
        .filter(|request| request.method == "PUT")
        .collect();
    assert_eq!(puts.len(), 1);
    assert!(puts[0].url.ends_with("/reports/report-1"));
    assert_eq!(tenant.verify(), Vec::new());
}

/// A lookup that answers the report with only a different IOC (the query
/// someone changed in the console) is written.
#[test]
fn carbon_black_a_report_whose_ioc_was_edited_is_written_back() {
    let (tenant, change) = second_step_over(|held| {
        held["iocs_v2"][0]["values"] = serde_json::json!(["process_name:calc.exe"]);
    });
    assert_eq!(change, ReportChange::Updated);
    assert_eq!(tenant.verify(), Vec::new());
}

/// The first step (a new report) reads the watchlists once: the Python
/// client's `watchlist_list or []` read them twice and dropped the first
/// answer (#1932).
#[test]
fn carbon_black_reads_the_watchlists_once() {
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let step = plan(&items(inputs.get("deploy").unwrap())[0], *now);
    let mut cassette = support::cassette("carbon_black/deploy");
    cassette.interactions.truncate(4);
    let tenant = Replayed::start_with(
        cassette,
        carbon_black::PLATFORM,
        SETUP,
        "CBC_TOKEN",
        &carbon_black::http_settings(Duration::from_secs(120)),
    );
    let change = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &step)
            .await
    })
    .unwrap();
    assert_eq!(
        change.ok().map(|done| done.change),
        Some(ReportChange::Created)
    );
    assert_eq!(tenant.verify(), Vec::new());
    let watchlist_reads = tenant
        .proxy
        .requests()
        .iter()
        .filter(|request| request.method == "GET" && request.url.ends_with("/watchlists"))
        .count();
    assert_eq!(watchlist_reads, 1);
}

/// A create answered without a report id fails the rule and leaves the
/// watchlist alone: an empty id is never added to it (#1932).
#[test]
fn carbon_black_refuses_a_created_report_without_an_id() {
    use opentide_cassette::cassette::Body;
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let step = plan(&items(inputs.get("deploy").unwrap())[0], *now);
    for answer in [r#"{"title": "Carbon Black Lucene Rule"}"#, r#"{"id": ""}"#] {
        let mut cassette = support::cassette("carbon_black/deploy");
        // The watchlists, the other rule's report, the create: no watchlist PUT.
        cassette.interactions.truncate(3);
        assert_eq!(cassette.interactions[2].request.method, "POST");
        cassette.interactions[2].response.body = Body::Text(answer.to_owned());
        let tenant = Replayed::start_with(
            cassette,
            carbon_black::PLATFORM,
            SETUP,
            "CBC_TOKEN",
            &carbon_black::http_settings(Duration::from_secs(120)),
        );
        let outcome = block_on(async {
            CarbonBlack::default()
                .deploy_report(tenant.cx(), &step)
                .await
        })
        .unwrap();
        match outcome {
            Err(error @ ConnectorError::Refused { .. }) => assert_eq!(
                error.text(),
                "Carbon Black created the report \"Carbon Black Lucene Rule\" but its answer \
                 carries no id, so it was not added to the watchlist opentide: delete the report \
                 in the console before retriggering deployment."
            ),
            other => panic!("{other:?}"),
        }
        assert_eq!(tenant.verify(), Vec::new());
        assert_eq!(tenant.proxy.requests().len(), 3);
    }
}

/// The first step's create (interactions 0 to 3: the watchlists, the other
/// rule's report, the `POST`, the watchlist's `PUT`), the `PUT` answered
/// *status* with *body*, then the `DELETE` of the new report
/// (`reports/report-1`, as the fifth step recorded it) answered with
/// *deleted* when it is given.
fn refused_put(
    status: u16,
    body: &str,
    deleted: Option<(u16, &str)>,
) -> opentide_cassette::Cassette {
    let recorded = support::cassette("carbon_black/deploy");
    let mut interactions = recorded.interactions[..4].to_vec();
    assert_eq!(interactions[3].request.method, "PUT");
    interactions[3].response.status = status;
    interactions[3].response.body = Body::Text(body.to_owned());
    if let Some((status, body)) = deleted {
        let mut delete = recorded.interactions[19].clone();
        assert_eq!(delete.request.method, "DELETE");
        assert!(delete.request.url.ends_with("/reports/report-1"));
        delete.response.status = status;
        delete.response.body = Body::Text(body.to_owned());
        interactions.push(delete);
    }
    opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    )
}

/// The first step of `client.py`: a new report.
fn first_step() -> ReportDeploy {
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    plan(&items(inputs.get("deploy").unwrap())[0], *now)
}

/// The methods and paths a tenant was sent, the origin left out.
fn sent(tenant: &Replayed) -> Vec<String> {
    tenant
        .proxy
        .requests()
        .iter()
        .map(|request| {
            let path = request
                .url
                .split_once("/threathunter/watchlistmgr/v3/orgs/ORGKEY01")
                .map_or(request.url.as_str(), |(_, path)| path);
            format!("{} {path}", request.method)
        })
        .collect()
}

const WATCHLIST_PUT: &str =
    "https://cbc.invalid/threathunter/watchlistmgr/v3/orgs/ORGKEY01/watchlists/wl-1";
const REPORT_1: &str =
    "https://cbc.invalid/threathunter/watchlistmgr/v3/orgs/ORGKEY01/reports/report-1";

/// #3682: a report the watchlist refuses is deleted again, and the failure
/// names it. The next deploy creates the report once: the tenant never
/// holds two, one of them unwatched.
#[test]
fn carbon_black_a_report_the_watchlist_refuses_is_deleted_again() {
    let mut cassette = refused_put(400, r#"{"message": "bad report_ids"}"#, Some((204, "")));
    // The next deploy, which the watchlist takes.
    let recorded = support::cassette("carbon_black/deploy");
    cassette
        .interactions
        .extend(recorded.interactions[..4].iter().cloned());
    let tenant = start(cassette);
    let step = first_step();
    let (first, second) = block_on(async {
        let connector = CarbonBlack::default();
        let first = connector.deploy_report(tenant.cx(), &step).await;
        let second = connector.deploy_report(tenant.cx(), &step).await;
        (first, second)
    })
    .unwrap();
    match first {
        Err(error @ ConnectorError::Refused { .. }) => assert_eq!(
            error.text(),
            format!(
                "Carbon Black created the report \"Carbon Black Lucene Rule\" but could not add \
                 it to the watchlist opentide, so the report was deleted again: Carbon Black \
                 Cloud answered HTTP 400 Bad Request to PUT {WATCHLIST_PUT}: \
                 {{\"message\": \"bad report_ids\"}}"
            )
        ),
        other => panic!("{other:?}"),
    }
    assert_eq!(second.unwrap().change, ReportChange::Created);
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        sent(&tenant),
        [
            "GET /watchlists",
            "GET /reports/report-other",
            "POST /reports",
            "PUT /watchlists/wl-1",
            "DELETE /reports/report-1",
            "GET /watchlists",
            "GET /reports/report-other",
            "POST /reports",
            "PUT /watchlists/wl-1",
        ]
    );
}

/// #3682: a report the watchlist refuses and that cannot be deleted either
/// is left behind, unwatched, and no deploy would find it again: the
/// failure names its id, the one place it is said.
#[test]
fn carbon_black_a_report_left_unwatched_is_named_by_its_id() {
    let tenant = start(refused_put(
        400,
        "",
        Some((500, r#"{"message": "try later"}"#)),
    ));
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &first_step())
            .await
    })
    .unwrap();
    match outcome {
        Err(error @ ConnectorError::Refused { .. }) => assert_eq!(
            error.text(),
            format!(
                "Carbon Black created the report \"Carbon Black Lucene Rule\" (id report-1) but \
                 did not confirm that the watchlist opentide lists it, and it could not be \
                 deleted (Carbon Black Cloud answered HTTP 500 Internal Server Error to DELETE \
                 {REPORT_1}: {{\"message\": \"try later\"}}). If the watchlist lists report \
                 report-1, the next deploy uses it; if not, delete it in the console before retriggering deployment: Carbon Black Cloud answered HTTP 400 Bad \
                 Request to PUT {WATCHLIST_PUT}"
            )
        ),
        other => panic!("{other:?}"),
    }
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(sent(&tenant).len(), 5);
}

/// #3682: a token refused between the create and the watchlist's update is
/// still the tenant's failure (every later call fails alike), and it names
/// the report it left behind.
#[test]
fn carbon_black_a_token_refused_after_the_create_names_the_report_left() {
    use opentide_connectors::connector::DeployScope;
    let tenant = start(refused_put(401, "", Some((401, ""))));
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &first_step())
            .await
    })
    .unwrap();
    let error = outcome.unwrap_err();
    assert!(
        matches!(error, ConnectorError::Authentication { .. }),
        "{error:?}"
    );
    assert_eq!(
        error.text(),
        format!(
            "Carbon Black created the report \"Carbon Black Lucene Rule\" (id report-1) but did \
             not confirm that the watchlist opentide lists it, and it could not be deleted \
             (Carbon Black Cloud answered HTTP 401 Unauthorized to DELETE {REPORT_1} (check the \
             API ID and key)). If the watchlist lists report report-1, the next deploy uses it; \
             if not, delete it in the console before retriggering deployment: Carbon Black Cloud \
             answered HTTP 401 Unauthorized to PUT {WATCHLIST_PUT} (check the API ID and key)"
        )
    );
    assert_eq!(
        opentide_connectors::connector::DeployError::from(error).scope,
        DeployScope::Tenant
    );
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(sent(&tenant).len(), 5);
}

/// #3682: a watchlist whose id cannot be a path's segment is refused before
/// the report is created: nothing is left on the tenant.
#[test]
fn carbon_black_a_watchlist_without_an_id_creates_no_report() {
    let recorded = support::cassette("carbon_black/deploy");
    let mut interactions = recorded.interactions[..2].to_vec();
    let Body::Text(answer) = &mut interactions[0].response.body else {
        panic!("the watchlists' answer is text");
    };
    let mut listed: serde_json::Value = serde_json::from_str(answer).unwrap();
    assert_eq!(listed["results"][0]["name"], "opentide");
    listed["results"][0]["id"] = serde_json::json!("");
    *answer = listed.to_string();
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &first_step())
            .await
    })
    .unwrap();
    assert!(
        matches!(outcome, Err(ConnectorError::Refused { .. })),
        "{outcome:?}"
    );
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        sent(&tenant),
        ["GET /watchlists", "GET /reports/report-other"]
    );
}

/// The report `shared` left in `carbon_black/deploy` (the answer of
/// interaction 13): `Another rule`'s report, holding its own IOC and the
/// second rule's, as opentide 0.23.0 shared it. *edit* changes it.
fn shared_report(edit: impl FnOnce(&mut serde_json::Value)) -> serde_json::Value {
    let recorded = support::cassette("carbon_black/deploy");
    let interaction = &recorded.interactions[13];
    assert!(interaction.request.url.ends_with("/reports/report-other"));
    let Body::Text(answer) = &interaction.response.body else {
        panic!("the report's answer is text");
    };
    let mut held: serde_json::Value = serde_json::from_str(answer).unwrap();
    assert_eq!(held["iocs_v2"].as_array().unwrap().len(), 2);
    edit(&mut held);
    held
}

/// A lookup of the second rule (`shared`'s) over a tenant whose
/// `report-other` is *held*: the watchlists, `report-other`, `report-1`.
fn lookup_over(held: &serde_json::Value) -> Vec<opentide_cassette::cassette::Interaction> {
    let recorded = support::cassette("carbon_black/deploy");
    let mut other = recorded.interactions[13].clone();
    other.response.body = Body::Text(held.to_string());
    vec![
        recorded.interactions[8].clone(),
        other,
        recorded.interactions[10].clone(),
    ]
}

/// *interaction* with its request's body *sent*, answered *answer*.
fn exchanged(
    mut interaction: opentide_cassette::cassette::Interaction,
    sent: Option<&serde_json::Value>,
    answer: &str,
) -> opentide_cassette::cassette::Interaction {
    if let Some(sent) = sent {
        interaction.request.body = Body::Text(sent.to_string());
    }
    interaction.response.body = Body::Text(answer.to_owned());
    interaction
}

/// The report the second rule (`shared`'s) creates at *now*, its IOC alone,
/// and the tenant's answer: the report with its id, `report-2`.
fn second_rules_report(now: i64) -> (serde_json::Value, serde_json::Value) {
    let created = serde_json::json!({
        "description": "Simulated Carbon Black rule for CLI E2E corpus.",
        "iocs_v2": [{
            "id": "00000000-0000-4000-8003-0000000000c5",
            "match_type": "query",
            "values": ["process_name:cmd.exe"],
        }],
        "severity": 8,
        "tags": ["PRODUCTION", "shared"],
        "timestamp": now,
        "title": "Carbon Black shared — Ünïcode",
    });
    let mut answered = created.clone();
    answered["id"] = serde_json::json!("report-2");
    (created, answered)
}

/// #3619: a rule whose IOC is in a report shared before 1.4 (`Another
/// rule`'s) deploys as its own report, titled with its name and holding its
/// IOC alone, then takes its IOC out of the shared report, which keeps the
/// other rule's IOC and the rest of what it held. A second deploy finds the
/// rule's report and nothing else to clean.
#[test]
fn carbon_black_a_rule_leaves_the_report_it_shared_for_its_own() {
    let recorded = support::cassette("carbon_black/deploy");
    let inputs = fixture("carbon_black");
    let now = 1_793_088_000;
    let step = plan(&items(inputs.get("deploy").unwrap())[2], now);
    assert_eq!(step.name, "Carbon Black shared — Ünïcode");
    let held = shared_report(|_| ());
    let mut interactions = lookup_over(&held);
    // The rule's own report, created with its IOC alone, and watched.
    let (created, answered) = second_rules_report(now);
    interactions.push(exchanged(
        recorded.interactions[2].clone(),
        Some(&created),
        &answered.to_string(),
    ));
    let Body::Text(listed) = &recorded.interactions[8].response.body else {
        panic!("the watchlists' answer is text");
    };
    let listed: serde_json::Value = serde_json::from_str(listed).unwrap();
    let mut watchlist = listed["results"][0].clone();
    assert_eq!(
        watchlist["report_ids"],
        serde_json::json!(["report-other", "report-1"])
    );
    watchlist["report_ids"] = serde_json::json!(["report-other", "report-1", "report-2"]);
    interactions.push(exchanged(
        recorded.interactions[3].clone(),
        Some(&watchlist),
        &watchlist.to_string(),
    ));
    // The shared report without the rule's IOC: the other rule's alone.
    let mut kept = held.clone();
    kept["iocs_v2"] = serde_json::json!([held["iocs_v2"][0]]);
    assert_eq!(kept["iocs_v2"][0]["id"], "ioc-other");
    kept["timestamp"] = serde_json::json!(now);
    interactions.push(exchanged(
        recorded.interactions[15].clone(),
        Some(&kept),
        &kept.to_string(),
    ));
    // The next deploy: the rule's report as created, the shared one as kept.
    let mut after = lookup_over(&kept);
    let Body::Text(listed) = &after[0].response.body else {
        panic!("the watchlists' answer is text");
    };
    let mut listed: serde_json::Value = serde_json::from_str(listed).unwrap();
    listed["results"][0] = watchlist.clone();
    after[0].response.body = Body::Text(listed.to_string());
    let mut own = recorded.interactions[10].clone();
    own.request.url = own.request.url.replace("report-1", "report-2");
    after.push(exchanged(own, None, &answered.to_string()));
    interactions.extend(after);
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let (first, second) = block_on(async {
        let connector = CarbonBlack::default();
        let first = connector.deploy_report(tenant.cx(), &step).await;
        let second = connector.deploy_report(tenant.cx(), &step).await;
        (first, second)
    })
    .unwrap();
    assert_eq!(
        first.unwrap(),
        Deployed {
            change: ReportChange::Created,
            elsewhere: vec![Elsewhere {
                title: "Another rule".into(),
                deleted: false,
            }],
            left: Vec::new(),
        }
    );
    assert_eq!(
        second.unwrap(),
        Deployed {
            change: ReportChange::Unchanged,
            elsewhere: Vec::new(),
            left: Vec::new(),
        }
    );
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        sent(&tenant),
        [
            "GET /watchlists",
            "GET /reports/report-other",
            "GET /reports/report-1",
            "POST /reports",
            "PUT /watchlists/wl-1",
            "PUT /reports/report-other",
            "GET /watchlists",
            "GET /reports/report-other",
            "GET /reports/report-1",
            "GET /reports/report-2",
        ]
    );
}

/// #3619: a shared report whose last IOC was the rule's is deleted, whatever
/// the rule's status, and the Deployer says so (`report_auto_deleted`, naming
/// the report). A retired rule with no report of its own deletes nothing
/// else.
#[test]
fn carbon_black_a_shared_report_left_empty_is_deleted() {
    use opentide_connectors::connector::Deployer;
    let recorded = support::cassette("carbon_black/deploy");
    let inputs = fixture("carbon_black");
    let retired = plan(&items(inputs.get("deploy").unwrap())[3], 0);
    assert!(!retired.deployment);
    let held = shared_report(|held| {
        held["iocs_v2"] = serde_json::json!([held["iocs_v2"][1]]);
    });
    let mut interactions = lookup_over(&held);
    let mut delete = recorded.interactions[19].clone();
    assert_eq!(delete.request.method, "DELETE");
    delete.request.url = delete.request.url.replace("report-1", "report-other");
    interactions.push(delete);
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let now = jiff::Timestamp::from_second(1_793_088_000).unwrap();
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy(tenant.cx(), &request_of(&retired, now))
            .await
    })
    .unwrap()
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        sent(&tenant),
        [
            "GET /watchlists",
            "GET /reports/report-other",
            "GET /reports/report-1",
            "DELETE /reports/report-other",
        ]
    );
    let [deleted] = outcome.warnings.as_slice() else {
        panic!("{outcome:?}")
    };
    assert_eq!(
        (
            deleted.code.as_str(),
            deleted.message.as_str(),
            deleted.raised
        ),
        ("report_auto_deleted", "Another rule", false)
    );
    assert!(!outcome.unchanged(), "{outcome:?}");
    // It deleted a report: neither unchanged nor gone.
    assert!(outcome.events.is_empty(), "{outcome:?}");
    assert_eq!(outcome.remote_id, None);
}

/// #3619: through the Deployer, a rule whose own report is unchanged but whose
/// IOC was still in a shared report says what it took out
/// (`report_ioc_removed`, naming the report), and is not `rule_unchanged`.
#[test]
fn carbon_black_an_ioc_taken_out_of_a_shared_report_is_said() {
    use opentide_connectors::connector::Deployer;
    let recorded = support::cassette("carbon_black/deploy");
    let inputs = fixture("carbon_black");
    // The first rule: its report is `report-1`, unchanged; its IOC is also
    // in `Another rule`'s report, beside that rule's.
    let step = plan(&items(inputs.get("deploy").unwrap())[1], 0);
    let ours = serde_json::json!({
        "id": step.uuid, "match_type": "query", "values": ["process_name:cmd.exe"],
    });
    let held = shared_report(|held| {
        held["iocs_v2"] = serde_json::json!([held["iocs_v2"][0], ours]);
    });
    let mut interactions = lookup_over(&held);
    let mut kept = held.clone();
    kept["iocs_v2"] = serde_json::json!([held["iocs_v2"][0]]);
    kept["timestamp"] = serde_json::json!(1_793_088_000);
    interactions.push(exchanged(
        recorded.interactions[15].clone(),
        Some(&kept),
        &kept.to_string(),
    ));
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let now = jiff::Timestamp::from_second(1_793_088_000).unwrap();
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy(tenant.cx(), &request_of(&step, now))
            .await
    })
    .unwrap()
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    let [removed] = outcome.warnings.as_slice() else {
        panic!("{outcome:?}")
    };
    assert_eq!(
        (
            removed.code.as_str(),
            removed.message.as_str(),
            removed.raised
        ),
        ("report_ioc_removed", "Another rule", false)
    );
    assert!(!outcome.unchanged(), "{outcome:?}");
    assert!(outcome.events.is_empty(), "{outcome:?}");
    assert_eq!(outcome.remote_id.as_deref(), Some(step.uuid.as_str()));
}

/// The first rule's IOC, as a deploy writes it.
fn first_rules_ioc() -> serde_json::Value {
    serde_json::json!({
        "id": "00000000-0000-4000-8003-000000000005",
        "match_type": "query",
        "values": ["process_name:cmd.exe"],
    })
}

/// A report other than the first rule's own: `id`, titled `title`, holding
/// `iocs`.
fn other_report(id: &str, title: &str, iocs: serde_json::Value) -> serde_json::Value {
    shared_report(|held| {
        held["id"] = serde_json::json!(id);
        held["title"] = serde_json::json!(title);
        held["iocs_v2"] = iocs;
    })
}

/// The watchlists answer, the watchlist `opentide` listing `ids`, then the
/// `GET` of each report (`reports`, by id), in that order.
fn lookup_of(ids: &[&str], reports: &[&serde_json::Value]) -> Vec<Interaction> {
    let recorded = support::cassette("carbon_black/deploy");
    let mut listing = recorded.interactions[8].clone();
    let Body::Text(listed) = &listing.response.body else {
        panic!("the watchlists' answer is text");
    };
    let mut listed: serde_json::Value = serde_json::from_str(listed).unwrap();
    listed["results"][0]["report_ids"] = serde_json::json!(ids);
    listing.response.body = Body::Text(listed.to_string());
    let mut interactions = vec![listing];
    for report in reports {
        let mut read = recorded.interactions[13].clone();
        let id = report["id"].as_str().unwrap();
        read.request.url = read.request.url.replace("report-other", id);
        read.response.body = Body::Text(report.to_string());
        interactions.push(read);
    }
    interactions
}

/// The first rule's own report, unchanged (the update step's answer).
fn first_rules_report() -> serde_json::Value {
    let recorded = support::cassette("carbon_black/deploy");
    let Body::Text(held) = &recorded.interactions[10].response.body else {
        panic!("the report's answer is text");
    };
    serde_json::from_str(held).unwrap()
}

/// A `PUT` of `report` back without the first rule's IOC (`kept`), stamped
/// `now`, answered `status`.
fn put_back(report: &serde_json::Value, kept: serde_json::Value, status: u16) -> Interaction {
    let recorded = support::cassette("carbon_black/deploy");
    let mut sent = report.clone();
    sent["iocs_v2"] = kept;
    sent["timestamp"] = serde_json::json!(1_793_088_000);
    let mut put = exchanged(
        recorded.interactions[15].clone(),
        Some(&sent),
        &sent.to_string(),
    );
    let id = report["id"].as_str().unwrap();
    put.request.url = put.request.url.replace("report-other", id);
    put.response.status = status;
    put
}

/// A `DELETE` of the report `id`, answered `status`.
fn delete_of(id: &str, status: u16) -> Interaction {
    let recorded = support::cassette("carbon_black/deploy");
    let mut delete = recorded.interactions[19].clone();
    delete.request.url = delete.request.url.replace("report-1", id);
    delete.response.status = status;
    if status != 204 {
        delete.response.body = Body::Text(r#"{"message": "no"}"#.into());
    }
    delete
}

/// The update step of the first rule through the Deployer, over `interactions`.
fn first_rule_over(
    interactions: Vec<Interaction>,
) -> (
    Replayed,
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
) {
    step_over(1, interactions)
}

fn codes(warnings: &[opentide_connectors::connector::DeployWarning]) -> Vec<(&str, &str)> {
    warnings
        .iter()
        .map(|warning| (warning.code.as_str(), warning.message.as_str()))
        .collect()
}

/// #3619: every other report that holds the rule's IOC is cleaned, in the
/// watchlist's order, each said: one kept with another IOC, one deleted.
#[test]
fn carbon_black_every_report_that_held_the_ioc_is_cleaned_in_order() {
    let ours = first_rules_ioc();
    let other = serde_json::json!({"id": "ioc-other", "match_type": "query", "values": ["x"]});
    let kept = other_report(
        "report-other",
        "Another rule",
        serde_json::json!([other, ours]),
    );
    let emptied = other_report("report-x", "Third rule", serde_json::json!([ours]));
    let mut interactions = lookup_of(
        &["report-other", "report-x", "report-1"],
        &[&kept, &emptied, &first_rules_report()],
    );
    interactions.push(put_back(&kept, serde_json::json!([other]), 200));
    interactions.push(delete_of("report-x", 204));
    let (tenant, outcome) = first_rule_over(interactions);
    let outcome = outcome.unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        codes(&outcome.warnings),
        [
            ("report_ioc_removed", "Another rule"),
            ("report_auto_deleted", "Third rule"),
        ]
    );
}

/// #3619: a take-out the tenant refuses (a `PUT`, then a `DELETE`) does not
/// stop the next one; the rule fails with one error that names each report
/// left holding its IOC and says the rule's own report was written, and the
/// take-outs that worked are still said.
#[test]
fn carbon_black_a_refused_take_out_fails_the_rule_and_the_others_go_on() {
    let ours = first_rules_ioc();
    let other = serde_json::json!({"id": "ioc-other", "match_type": "query", "values": ["x"]});
    let refused_put = other_report(
        "report-other",
        "Another rule",
        serde_json::json!([other, ours]),
    );
    let refused_delete = other_report("report-x", "Third rule", serde_json::json!([ours]));
    let cleaned = other_report("report-y", "Fourth rule", serde_json::json!([ours]));
    let mut interactions = lookup_of(
        &["report-other", "report-x", "report-y", "report-1"],
        &[
            &refused_put,
            &refused_delete,
            &cleaned,
            &first_rules_report(),
        ],
    );
    let mut put = put_back(&refused_put, serde_json::json!([other]), 400);
    put.response.body = Body::Text(r#"{"message": "bad"}"#.into());
    interactions.push(put);
    interactions.push(delete_of("report-x", 400));
    interactions.push(delete_of("report-y", 204));
    let (tenant, outcome) = first_rule_over(interactions);
    let failed = outcome.unwrap_err();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        failed.scope,
        opentide_connectors::connector::DeployScope::Rule
    );
    assert_eq!(failed.failure.code, "tenant_refused");
    let reports = "https://cbc.invalid/threathunter/watchlistmgr/v3/orgs/ORGKEY01/reports";
    assert_eq!(
        failed.failure.message,
        format!(
            "Carbon Black left unchanged the rule's report \"Carbon Black Lucene Rule\", but could \
             not take the rule's IOC out of 2 other report(s), which still alert for it: \
             \"Another rule\" (id report-other): Carbon Black Cloud answered HTTP 400 Bad Request \
             to PUT {reports}/report-other: {{\"message\": \"bad\"}}; \"Third rule\" (id \
             report-x): Carbon Black Cloud answered HTTP 400 Bad Request to DELETE \
             {reports}/report-x: {{\"message\": \"no\"}}. Deploy again to retry"
        )
    );
    let partial = failed.partial.as_deref().unwrap();
    assert_eq!(
        codes(&partial.warnings),
        [("report_auto_deleted", "Fourth rule")]
    );
    assert!(partial.events.is_empty(), "{partial:?}");
}

/// The deploy of the fixture's step `index` through the Deployer, over
/// `interactions`.
fn step_over(
    index: usize,
    interactions: Vec<Interaction>,
) -> (
    Replayed,
    Result<
        opentide_connectors::connector::DeployOutcome,
        opentide_connectors::connector::DeployError,
    >,
) {
    use opentide_connectors::connector::Deployer;
    let recorded = support::cassette("carbon_black/deploy");
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let inputs = fixture("carbon_black");
    let step = plan(&items(inputs.get("deploy").unwrap())[index], 0);
    let now = jiff::Timestamp::from_second(1_793_088_000).unwrap();
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy(tenant.cx(), &request_of(&step, now))
            .await
    })
    .unwrap();
    (tenant, outcome)
}

/// The one other report that holds the first rule's IOC, with another IOC,
/// and the `PUT` that would take it out, which the tenant refuses.
fn refused_take_out() -> (serde_json::Value, Interaction) {
    let other = serde_json::json!({"id": "ioc-other", "match_type": "query", "values": ["x"]});
    let held = other_report(
        "report-other",
        "Another rule",
        serde_json::json!([other, first_rules_ioc()]),
    );
    let mut put = put_back(&held, serde_json::json!([other]), 400);
    put.response.body = Body::Text(r#"{"message": "bad"}"#.into());
    (held, put)
}

/// #3619, #3849: a delete whose own report the watchlist lacks, but whose
/// IOC another report still holds and the tenant refused to take out, is not
/// gone already: the rule fails, with no partial outcome, so no `rule_gone`
/// (nothing else was cleaned, so only the failed take-out tells it apart).
#[test]
fn carbon_black_a_delete_whose_take_out_is_refused_is_not_gone() {
    let (held, put) = refused_take_out();
    let mut interactions = lookup_of(&["report-other"], &[&held]);
    interactions.push(put);
    let inputs = fixture("carbon_black");
    assert!(!plan(&items(inputs.get("deploy").unwrap())[4], 0).deployment);
    let (tenant, outcome) = step_over(4, interactions);
    let failed = outcome.unwrap_err();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(failed.failure.code, "tenant_refused");
    let reports = "https://cbc.invalid/threathunter/watchlistmgr/v3/orgs/ORGKEY01/reports";
    assert_eq!(
        failed.failure.message,
        format!(
            "Carbon Black found absent the rule's report \"Carbon Black Lucene Rule\", but could \
             not take the rule's IOC out of 1 other report(s), which still alert for it: \
             \"Another rule\" (id report-other): Carbon Black Cloud answered HTTP 400 Bad Request \
             to PUT {reports}/report-other: {{\"message\": \"bad\"}}. Deploy again to retry"
        )
    );
    // Nothing was written or said: no partial outcome, so no `rule_gone`.
    assert!(failed.partial.is_none(), "{:?}", failed.partial);
}

/// #3619: a rule whose own report is as sent, but whose IOC another report
/// still holds and the tenant refused to take out, is not unchanged: the rule
/// fails, and its partial outcome has no `rule_unchanged` (nothing else was
/// cleaned, so only the failed take-out tells it apart).
#[test]
fn carbon_black_an_unchanged_report_whose_take_out_is_refused_is_not_unchanged() {
    let (held, put) = refused_take_out();
    let mut interactions = lookup_of(
        &["report-other", "report-1"],
        &[&held, &first_rules_report()],
    );
    interactions.push(put);
    let (tenant, outcome) = step_over(1, interactions);
    let failed = outcome.unwrap_err();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(failed.failure.code, "tenant_refused");
    let reports = "https://cbc.invalid/threathunter/watchlistmgr/v3/orgs/ORGKEY01/reports";
    assert_eq!(
        failed.failure.message,
        format!(
            "Carbon Black left unchanged the rule's report \"Carbon Black Lucene Rule\", but could \
             not take the rule's IOC out of 1 other report(s), which still alert for it: \
             \"Another rule\" (id report-other): Carbon Black Cloud answered HTTP 400 Bad Request \
             to PUT {reports}/report-other: {{\"message\": \"bad\"}}. Deploy again to retry"
        )
    );
    let partial = failed.partial.as_deref().unwrap();
    assert!(partial.events.is_empty(), "{partial:?}");
    assert!(!partial.unchanged());
    assert!(partial.warnings.is_empty(), "{partial:?}");
}

/// #3619: of two reports titled with the rule's name, the last is the rule's;
/// an earlier one that holds the rule's IOC is another report, and is
/// cleaned (deleted here, its IOC being its last).
#[test]
fn carbon_black_an_earlier_report_of_the_rules_title_is_cleaned_and_the_last_kept() {
    let own = first_rules_report();
    let mut earlier = own.clone();
    earlier["id"] = serde_json::json!("report-0");
    let mut interactions = lookup_of(&["report-0", "report-1"], &[&earlier, &own]);
    interactions.push(delete_of("report-0", 204));
    let (tenant, outcome) = first_rule_over(interactions);
    let outcome = outcome.unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        codes(&outcome.warnings),
        [("report_auto_deleted", "Carbon Black Lucene Rule")]
    );
}

/// #3619: a retirement deletes the rule's own report, then a shared report
/// whose last IOC was the rule's, each said in that order.
#[test]
fn carbon_black_a_retirement_deletes_its_report_then_the_one_it_shared() {
    use opentide_connectors::connector::Deployer;
    let shared = other_report(
        "report-other",
        "Another rule",
        serde_json::json!([first_rules_ioc()]),
    );
    let mut interactions = lookup_of(
        &["report-other", "report-1"],
        &[&shared, &first_rules_report()],
    );
    interactions.push(delete_of("report-1", 204));
    interactions.push(delete_of("report-other", 204));
    let recorded = support::cassette("carbon_black/deploy");
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let inputs = fixture("carbon_black");
    let retired = plan(&items(inputs.get("deploy").unwrap())[4], 0);
    assert!(!retired.deployment);
    let now = jiff::Timestamp::from_second(1_793_088_000).unwrap();
    let outcome = block_on(async {
        CarbonBlack::default()
            .deploy(tenant.cx(), &request_of(&retired, now))
            .await
    })
    .unwrap()
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        codes(&outcome.warnings),
        [
            ("report_deleted_with_rule", "Carbon Black Lucene Rule"),
            ("report_auto_deleted", "Another rule"),
        ]
    );
}

/// A report titled as the first rule and made by a person: `iocs` are not the
/// rule's.
fn persons_report(iocs: serde_json::Value) -> serde_json::Value {
    other_report("report-person", "Carbon Black Lucene Rule", iocs)
}

/// The create of the first rule over a watchlist that lists `ids`: the
/// recorded `POST`, then the watchlist's `PUT` with the new report after them.
fn created_beside(ids: &[&str]) -> Vec<Interaction> {
    let recorded = support::cassette("carbon_black/deploy");
    let post = recorded.interactions[2].clone();
    assert_eq!(post.request.method, "POST");
    let mut put = recorded.interactions[3].clone();
    let Body::Text(body) = &put.request.body else {
        panic!("the watchlist's PUT is text");
    };
    let mut sent: serde_json::Value = serde_json::from_str(body).unwrap();
    let mut listed = ids.to_vec();
    listed.push("report-1");
    sent["report_ids"] = serde_json::json!(listed);
    // The watchlist is sent back as `lookup_of` lists it.
    sent["last_update"] = serde_json::json!(1_790_000_100);
    let answer = sent.to_string();
    put = exchanged(put, Some(&sent), &answer);
    vec![post, put]
}

/// #4653: a report a person made under the rule's name, one with an IOC of
/// their own or none at all, is never written: the rule gets a report of its
/// own beside it, and the deploy says so.
#[test]
fn carbon_black_a_persons_report_of_the_rules_title_is_left_and_the_rules_created() {
    let theirs = serde_json::json!({"id": "ioc-person", "match_type": "query", "values": ["x"]});
    for iocs in [
        serde_json::json!([theirs]),
        serde_json::json!([]),
        serde_json::json!(null),
    ] {
        let mut interactions = lookup_of(&["report-person"], &[&persons_report(iocs.clone())]);
        interactions.extend(created_beside(&["report-person"]));
        let (tenant, outcome) = step_over(0, interactions);
        let outcome = outcome.unwrap();
        assert_eq!(tenant.verify(), Vec::new(), "{iocs}");
        assert_eq!(
            codes(&outcome.warnings),
            [(
                "carbon_black_report_name_shared",
                "watchlist \"opentide\" also holds a report titled \"Carbon Black Lucene Rule\" (id \
                 report-person) without the rule's IOC 00000000-0000-4000-8003-000000000005. It \
                 is a person's, another rule's, or this rule's under an earlier uuid: the deploy \
                 left it as it is and created the rule's own report, so both alert. Delete the \
                 other one in the console once nothing needs it."
            )],
            "{iocs}"
        );
        assert!(outcome.events.is_empty());
    }
}

/// #4653: up to 0.28 the IOC id was the uuid as the rule file spells it. The
/// report that holds it in upper case is the rule's: written once with the
/// lower-case id, never doubled.
#[test]
fn carbon_black_an_upper_case_ioc_id_is_still_the_rules() {
    let mut held = first_rules_report();
    let ioc = held["iocs_v2"][0]["id"].as_str().unwrap().to_owned();
    // The fixture's uuid has no letter: one that does, in both cases.
    let lower = ioc.replacen("00000000", "abcdef00", 1);
    held["iocs_v2"][0]["id"] = serde_json::json!(lower.to_uppercase());
    let inputs = fixture("carbon_black");
    let mut step = plan(&items(inputs.get("deploy").unwrap())[1], 1_793_088_000);
    step.uuid = lower.clone();
    let mut sent = held.clone();
    sent["timestamp"] = serde_json::json!(1_793_088_000);
    sent["iocs_v2"] = serde_json::json!([{
        "id": lower, "match_type": "query", "values": ["process_name:cmd.exe"],
    }]);
    let mut interactions = lookup_of(&["report-1"], &[&held]);
    let recorded = support::cassette("carbon_black/deploy");
    let mut put = recorded.interactions[7].clone();
    assert_eq!(put.request.method, "PUT");
    put.request.body = Body::Text(sent.to_string());
    interactions.push(put);
    let tenant = start(opentide_cassette::Cassette::new(
        &recorded.scenario,
        recorded.recorded_from.clone(),
        interactions,
    ));
    let done = block_on(async {
        CarbonBlack::default()
            .deploy_report(tenant.cx(), &step)
            .await
    })
    .unwrap()
    .unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(done.change, ReportChange::Updated);
}

/// #4653: with both reports on the tenant, in either order, a deploy reads the
/// rule's as unchanged, writes nothing and warns no more.
#[test]
fn carbon_black_the_rules_report_is_found_beside_a_persons() {
    let theirs = serde_json::json!({"id": "ioc-person", "match_type": "query", "values": ["x"]});
    let person = persons_report(serde_json::json!([theirs]));
    let own = first_rules_report();
    for (ids, reports) in [
        (["report-person", "report-1"], [&person, &own]),
        (["report-1", "report-person"], [&own, &person]),
    ] {
        let (tenant, outcome) = first_rule_over(lookup_of(&ids, &reports));
        let outcome = outcome.unwrap();
        assert_eq!(tenant.verify(), Vec::new(), "{ids:?}");
        assert_eq!(codes(&outcome.warnings), [], "{ids:?}");
        assert_eq!(outcome.events[0].name, "rule_unchanged", "{ids:?}");
    }
}

/// #4653: a retirement deletes the rule's own report and never a person's of
/// the same title; with the person's alone nothing is sent, and the rule is
/// gone already.
#[test]
fn carbon_black_a_retirement_leaves_a_persons_report_of_the_rules_title() {
    let theirs = serde_json::json!({"id": "ioc-person", "match_type": "query", "values": ["x"]});
    let person = persons_report(serde_json::json!([theirs]));
    let mut both = lookup_of(
        &["report-1", "report-person"],
        &[&first_rules_report(), &person],
    );
    both.push(delete_of("report-1", 204));
    let (tenant, outcome) = step_over(4, both);
    assert_eq!(tenant.verify(), Vec::new());
    assert_eq!(
        codes(&outcome.unwrap().warnings),
        [("report_deleted_with_rule", "Carbon Black Lucene Rule")]
    );

    let (tenant, outcome) = step_over(4, lookup_of(&["report-person"], &[&person]));
    let outcome = outcome.unwrap();
    assert_eq!(tenant.verify(), Vec::new());
    assert!(outcome.gone());
    assert_eq!(outcome.warnings.len(), 1);
    assert_eq!(outcome.warnings[0].code, "carbon_black_report_name_shared");
    assert!(
        outcome.warnings[0].message.contains(
            "the rule has no report of its own to delete, and the deploy left that one as it is"
        ),
        "{}",
        outcome.warnings[0].message
    );
}

/// The connector deploys: its `Platform` hands out its `Deployer`.
#[test]
fn carbon_black_is_a_platform_that_deploys() {
    use opentide_connectors::connector::Platform;
    assert!(CarbonBlack::default().deployer().is_some());
}

/// #2662: the organisation key is one segment of the path it is asked for
/// by: `a/b?c#d` asked for `/orgs/a/b`, with a query, another endpoint.
#[test]
fn carbon_black_the_org_key_is_one_segment_of_the_path_it_is_asked_for_by() {
    use opentide_connectors::connector::{Prober as _, TenantContext};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::method("GET"))
            .respond_with(
                wiremock::ResponseTemplate::new(200).set_body_string(r#"{"results": []}"#),
            )
            .mount(&server),
    );
    let env = opentide_connectors::Environment::from_pairs([("CBC_TOKEN", "cbc-test-token")]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\norg_key = \"a/b?c#d\"\ntoken = \"$CBC_TOKEN\"\n",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        carbon_black::PLATFORM,
        "prod",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &carbon_black::http_settings(Duration::from_secs(5)),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = tokio_util::sync::CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    block_on(async { CarbonBlack::default().probe(cx).await })
        .unwrap()
        .unwrap();
    let received = rt.block_on(server.received_requests()).unwrap();
    assert_eq!(received.len(), 1, "{received:?}");
    assert_eq!(
        received[0].url.path(),
        "/threathunter/watchlistmgr/v3/orgs/a%2Fb%3Fc%23d/watchlists"
    );
    assert_eq!(received[0].url.query(), None);
}

/// #4853: a create whose answer does not say what became of the report names
/// the report that may be left on no watchlist, which no later run finds: a
/// lost answer, a server's failure, a success that does not read. A refusal
/// says that nothing was made, and stays as it was.
#[test]
fn carbon_black_a_create_with_no_clear_answer_names_the_report_it_may_have_left() {
    use opentide_connectors::connector::{DeployError, DeployScope, TenantContext};
    use wiremock::matchers::method;
    let slow = Duration::from_secs(3);
    let answer = wiremock::ResponseTemplate::new;
    let cases = [
        ("slow", answer(200).set_delay(slow), true),
        ("failed", answer(500), true),
        ("gateway", answer(504), true),
        ("unread", answer(200).set_body_string("<html>"), true),
        ("refused", answer(400), false),
        ("limited", answer(429), false),
    ];
    let rt = tokio::runtime::Runtime::new().unwrap();
    for (case, created, may_remain) in cases {
        let server = rt.block_on(wiremock::MockServer::start());
        let watchlists = r#"{"results": [{"id": "wl-1", "name": "opentide", "report_ids": []}]}"#;
        rt.block_on(async {
            wiremock::Mock::given(method("GET"))
                .respond_with(answer(200).set_body_string(watchlists))
                .mount(&server)
                .await;
            wiremock::Mock::given(method("POST"))
                .respond_with(created)
                .mount(&server)
                .await;
        });
        let env = opentide_connectors::Environment::from_pairs([("CBC_TOKEN", "cbc-test-token")]);
        let setup: opentide_core::json::Object =
            toml::from_str(&SETUP.replace("https://cbc.invalid", &server.uri())).unwrap();
        let tenant = opentide_connectors::Tenant::from_setup(
            carbon_black::PLATFORM,
            "prod",
            &setup,
            &env,
            opentide_connectors::credentials::Mode::Required,
            &carbon_black::http_settings(Duration::from_secs(1)),
        )
        .unwrap();
        let http =
            opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = tokio_util::sync::CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let failed = block_on(async {
            CarbonBlack::default()
                .deploy_report(cx, &first_step())
                .await
        })
        .unwrap()
        .unwrap_err();
        let says = failed.text().starts_with(
            "the create of the report \"Carbon Black Lucene Rule\" was not confirmed, so Carbon \
             Black Cloud may hold the report on no watchlist",
        );
        assert_eq!(says, may_remain, "{case}: {}", failed.text());
        assert_eq!(DeployError::from(failed).scope, DeployScope::Rule, "{case}");
        // Nothing is sent after it: the create is never sent twice.
        let received = rt.block_on(server.received_requests()).unwrap();
        let methods: Vec<String> = received.iter().map(|r| r.method.to_string()).collect();
        assert_eq!(methods, ["GET", "POST"], "{case}");
    }
}

/// The first rule's report with a member of another type can't be told from
/// someone else's report: the rule fails and no second report is created.
#[test]
fn carbon_black_a_report_member_of_another_type_fails_the_rule_and_writes_nothing() {
    type Change = fn(&mut serde_json::Value);
    let changes: [Change; 4] = [
        |held| held["title"] = serde_json::json!({"text": "x"}),
        |held| held["iocs_v2"] = serde_json::json!({"items": []}),
        |held| held["iocs_v2"][0] = serde_json::json!("x"),
        |held| held["iocs_v2"][0]["id"] = serde_json::json!(7),
    ];
    for change in changes {
        let mut held = first_rules_report();
        change(&mut held);
        let (tenant, outcome) = first_rule_over(lookup_of(&["report-1"], &[&held]));
        assert_eq!(tenant.verify(), Vec::new());
        let failed = outcome.unwrap_err();
        assert!(
            failed.failure.message.contains("so nothing was written"),
            "{failed:?}"
        );
    }
}

/// A watchlist that lists an id that is no text is not written back: the id
/// would be dropped from it.
#[test]
fn carbon_black_a_report_id_that_is_not_text_fails_the_rule_and_writes_nothing() {
    let mut interactions = lookup_of(&["report-other"], &[]);
    let Body::Text(listed) = &interactions[0].response.body else {
        panic!("the watchlists' answer is text");
    };
    let mut listed: serde_json::Value = serde_json::from_str(listed).unwrap();
    listed["results"][0]["report_ids"] = serde_json::json!(["report-other", 7]);
    interactions[0].response.body = Body::Text(listed.to_string());
    let (tenant, outcome) = first_rule_over(interactions);
    assert_eq!(tenant.verify(), Vec::new());
    let failed = outcome.unwrap_err();
    assert!(
        failed
            .failure
            .message
            .contains("lists report ids that are not text"),
        "{failed:?}"
    );
}

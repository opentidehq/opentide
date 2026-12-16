//! Carbon Black Cloud against the cassettes recorded from the Python client
//! (cbc_sdk; `tests/cassettes/carbon_black/`, `cargo xtask cassettes record
//! carbon_black/<scenario>`): every request the connector sends must be the
//! Python client's, in order (a JSON body as the same data), and the answers must read as
//! Python read them (the outcomes `client.py` printed).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use opentide_cassette::cassette::Body;
use opentide_compile::json::Json;
use opentide_connectors::ConnectorError;
use opentide_connectors::carbon_black::{self, CarbonBlack, ReportChange, ReportDeploy};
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
/// the status and the block's own (the rules have no detection model).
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
        report: step
            .get("report")
            .and_then(Json::as_str)
            .map_or_else(|| name.clone(), str::to_owned),
        name,
        now,
    }
}

/// The index, in `carbon_black/deploy`, of the `PUT` that replaces the rule's
/// own report in the second step: its lookup (interaction 6) already answers
/// the report as that `PUT` sends it, so a deploy sends none.
const UPDATE_WRITE: usize = 7;

/// The recording as a deploy of an unchanged report sends it: without the
/// second step's `PUT` (the tenant's report is the body it would send).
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
        .filter(|(index, _)| *index != UPDATE_WRITE)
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
        for step in items(inputs.get("deploy").unwrap()) {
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
    let changes: Vec<Option<ReportChange>> = outcomes[..5]
        .iter()
        .map(|outcome| outcome.as_ref().ok().copied())
        .collect();
    assert_eq!(
        changes,
        [
            Some(ReportChange::Created),
            Some(ReportChange::Unchanged),
            Some(ReportChange::Updated),
            Some(ReportChange::IocRemoved),
            Some(ReportChange::Deleted),
        ]
    );
    match &outcomes[5] {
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
            "Carbon Black Cloud refused the query on replayed: Carbon Black Cloud answered HTTP \
             403 Forbidden to POST \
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
    use opentide_connectors::connector::{
        DeployRequest, DeployScope, DeployWarning, Deployer, Operation,
    };
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let now = jiff::Timestamp::from_second(*now).unwrap();
    let tenant = unchanged_second_step();
    let outcomes = block_on(async {
        let mut outcomes = Vec::new();
        for step in items(inputs.get("deploy").unwrap()) {
            let plan = plan(step, 0);
            let body = serde_json::json!({
                "uuid": plan.uuid,
                "name": plan.name,
                "description": plan.description,
                "query": plan.query,
                "tags": plan.tags,
                "severity": plan.severity,
                "watchlist": plan.watchlist,
                "report": plan.report,
            });
            let operation = if plan.deployment {
                Operation::Update
            } else {
                Operation::Delete
            };
            let request = DeployRequest::new(
                plan.uuid.clone(),
                operation,
                serde_json::to_vec(&body).unwrap(),
            )
            .at(now);
            outcomes.push(CarbonBlack::default().deploy(tenant.cx(), &request).await);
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
        Some(
            plan(&items(inputs.get("deploy").unwrap())[1], 0)
                .uuid
                .as_str()
        )
    );
    assert!(outcomes[0].as_ref().unwrap().events.is_empty());
    assert!(!outcomes[2].as_ref().unwrap().unchanged());
    let warnings: Vec<Vec<DeployWarning>> = outcomes[..5]
        .iter()
        .map(|outcome| outcome.as_ref().unwrap().warnings.clone())
        .collect();
    let deleted = warnings[4].first().unwrap();
    assert_eq!(deleted.code, "report_deleted_with_rule");
    // It names the report, as the command line logs it.
    let fifth = &items(inputs.get("deploy").unwrap())[4];
    assert_eq!(deleted.message, plan(fifth, 0).report);
    assert!(!deleted.raised);
    assert!(warnings[..4].iter().all(Vec::is_empty), "{warnings:?}");
    // The watchlist that does not exist fails the rule.
    let refused = outcomes[5].as_ref().unwrap_err();
    assert_eq!(refused.scope, DeployScope::Rule);
    assert_eq!(refused.failure.code, "tenant_refused");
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
        "report": step.report,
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

/// A retirement of a rule whose IOC a shared report no longer holds (the
/// fourth step, once its `PUT` took the IOC out: interactions 16 to 18) reads
/// the watchlist and its reports and writes nothing. A delete is gone already
/// (`RULE_GONE`, #3849), not `unchanged`; a disable is `unchanged`.
#[test]
fn carbon_black_a_delete_whose_ioc_a_shared_report_lacks_is_gone() {
    use opentide_connectors::connector::{DeployRequest, Deployer, Operation};
    let inputs = fixture("carbon_black");
    let step = plan(&items(inputs.get("deploy").unwrap())[3], 0);
    assert_ne!(step.report, step.name, "the step's report is a shared one");
    let body = serde_json::json!({
        "uuid": step.uuid,
        "name": step.name,
        "description": step.description,
        "query": step.query,
        "tags": step.tags,
        "severity": step.severity,
        "watchlist": step.watchlist,
        "report": step.report,
    });
    for (operation, event) in [
        (Operation::Delete, "rule_gone"),
        (Operation::Disable, "rule_unchanged"),
    ] {
        let recorded = support::cassette("carbon_black/deploy");
        let tenant = start(opentide_cassette::Cassette::new(
            &recorded.scenario,
            recorded.recorded_from.clone(),
            recorded.interactions[16..19].to_vec(),
        ));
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
            done.events,
            [opentide_connectors::connector::DeployEvent::new(event)
                .with_field("report", step.report.clone())],
            "{operation:?}"
        );
        assert_eq!(done.gone(), operation == Operation::Delete);
        assert_eq!(done.unchanged(), operation == Operation::Disable);
        assert!(done.warnings.is_empty());
    }
}

/// A rule renamed in the commit that retires it finds no report of its new
/// title, but its IOC is still in the report of its old one: the IOC is
/// retired from that report (#3912), not reported gone. A shared report
/// keeps its other IOCs (`PUT`, interactions 12 to 15); a report the IOC was
/// alone in is deleted (interactions 16 to 19).
#[test]
fn carbon_black_a_rule_renamed_as_it_is_retired_retires_its_ioc_from_its_old_report() {
    let inputs = fixture("carbon_black");
    let Json::Int(now) = inputs.get("now").unwrap() else {
        panic!("now is a number")
    };
    let steps = items(inputs.get("deploy").unwrap());
    for (step, interactions, change) in [
        (&steps[3], 12..16, ReportChange::IocRemoved),
        (&steps[4], 16..20, ReportChange::Deleted),
    ] {
        let mut renamed = plan(step, *now);
        assert!(!renamed.deployment);
        renamed.name = "Renamed — not yet a report".into();
        renamed.report = renamed.name.clone();
        let recorded = support::cassette("carbon_black/deploy");
        let tenant = start(opentide_cassette::Cassette::new(
            &recorded.scenario,
            recorded.recorded_from.clone(),
            recorded.interactions[interactions.clone()].to_vec(),
        ));
        let done = block_on(async {
            CarbonBlack::default()
                .deploy_report(tenant.cx(), &renamed)
                .await
        })
        .unwrap()
        .unwrap();
        assert_eq!(tenant.verify(), Vec::new(), "{interactions:?}");
        assert_eq!(done, change, "{interactions:?}");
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
    (tenant, change)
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
    assert_eq!(change2, ReportChange::Unchanged);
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
    assert_eq!(change.ok(), Some(ReportChange::Created));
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
    assert_eq!(second.unwrap(), ReportChange::Created);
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
                 could not add it to the watchlist opentide, nor delete it (Carbon Black Cloud \
                 answered HTTP 500 Internal Server Error to DELETE {REPORT_1}: \
                 {{\"message\": \"try later\"}}): delete the report report-1 in the console \
                 before retriggering deployment: Carbon Black Cloud answered HTTP 400 Bad \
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
            "Carbon Black created the report \"Carbon Black Lucene Rule\" (id report-1) but could \
             not add it to the watchlist opentide, nor delete it (Carbon Black Cloud answered \
             HTTP 401 Unauthorized to DELETE {REPORT_1} (check the API ID and key)): delete the \
             report report-1 in the console before retriggering deployment: Carbon Black Cloud \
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

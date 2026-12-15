//! The order Splunk's saved search is written in when a block stops setting
//! something (`opentide drift fix --to tenant`, `opentide deploy`).
//!
//! Splunk refuses to clear a switch's member while the switch is on:
//! `alert.suppress.period` set to the empty string answers HTTP 400 `Error
//! while validating alert.suppress.period: suppression relative time cannot
//! be the empty string`, unless the same request turns `alert.suppress` off
//! (recorded on Splunk Enterprise 10.6.1.1; `fixtures/splunk/README.md`).
//! The tenant holds the throttle the fixture records (the real answer, with
//! only the settings a deploy sends or reads kept), the block no longer
//! sets it, and the replay holds the connector to the order Splunk accepts:
//! the requests and their bodies are checked in order, so a connector that
//! sends the old order is a mismatch.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::path::Path;
use std::time::Duration;

use opentide_cassette::Cassette;
use opentide_cassette::cassette::{Body, Interaction, Request, Response};
use opentide_compile::json::{Json, Object};
use opentide_connectors::runtime::block_on;
use opentide_connectors::splunk::{self, Splunk};
use support::Replayed;

const SETUP: &str = r#"
ssl = true
url = "splunk.invalid"
port = 8089
app = "search"
token = "$SPLUNK_TOKEN"
"#;

const NAMESPACE: &str = "https://splunk.invalid:8089/servicesNS/nobody/search/saved/searches";
/// The search the tenant holds, as the recorded answer has it.
const SEARCH: &str = "index=main sourcetype=auth action=success | stats count by user";
const NAME: &str = "Sweep Rule - Rule";

/// The real answer for the saved search holding the throttle.
fn held() -> String {
    fixture_text("throttled_saved_search")
}

/// The real answer for the saved search holding every setting the compile
/// can emit (a schedule, a trigger condition, three actions and their
/// parameters, the correlation search's settings).
fn held_everything() -> String {
    fixture_text("emitted_settings_saved_search")
}

fn fixture_text(name: &str) -> String {
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/splunk")
            .join(format!("{name}.atom.xml")),
    )
    .unwrap()
}

fn authorized() -> Vec<(String, String)> {
    vec![("authorization".into(), "Splunk REDACTED".into())]
}

fn lookup() -> Interaction {
    lookup_answering(held())
}

fn lookup_answering(answer: String) -> Interaction {
    Interaction {
        request: Request {
            method: "GET".into(),
            url: format!("{NAMESPACE}/Sweep+Rule+-+Rule"),
            headers: authorized(),
            body: Body::Text(String::new()),
        },
        response: Response {
            status: 200,
            headers: vec![("content-type".into(), "text/xml".into())],
            body: Body::Text(answer),
        },
    }
}

/// An update, answered as Splunk answers one it takes.
fn update(form: &str) -> Interaction {
    Interaction {
        request: Request {
            method: "POST".into(),
            url: format!("{NAMESPACE}/Sweep%20Rule%20-%20Rule"),
            headers: vec![
                ("authorization".into(), "Splunk REDACTED".into()),
                (
                    "content-type".into(),
                    "application/x-www-form-urlencoded".into(),
                ),
            ],
            body: Body::Text(form.into()),
        },
        response: Response {
            status: 200,
            headers: vec![("content-type".into(), "text/xml".into())],
            body: Body::Text(held()),
        },
    }
}

fn tenant(interactions: Vec<Interaction>) -> Replayed {
    Replayed::start_with(
        Cassette::new("splunk/stage-order", vec!["test".into()], interactions),
        splunk::PLATFORM,
        SETUP,
        "SPLUNK_TOKEN",
        &splunk::http_settings(Duration::from_secs(120)),
    )
}

/// What a deploy of the rule sends: the dry run's writes after the create,
/// merged (`expected_settings`).
fn settings(pairs: &[(&str, Json)]) -> Object {
    pairs
        .iter()
        .map(|(key, value)| ((*key).to_owned(), value.clone()))
        .collect()
}

fn text(value: &str) -> Json {
    Json::Str(value.into())
}

/// The block no longer sets `trigger.throttling`: nothing sent names
/// `alert.suppress*`, and the tenant holds the throttle. The update turns
/// `alert.suppress` off in the first request, with the members it clears,
/// and only then writes the settings that wait for the others.
#[test]
fn a_block_that_stops_throttling_turns_suppression_off_in_the_first_update() {
    let tenant = tenant(vec![
        lookup(),
        update(
            "search=index%3Dmain+sourcetype%3Dauth+action%3Dsuccess+%7C+stats+count+by+user&cron_schedule=7+*+*+*+*&alert.severity=2\
             &alert.managedBy=&description=Sweep.\
             &action.correlationsearch.enabled=true&action.correlationsearch.label=Sweep+Rule+-+Rule\
             &alert.suppress=0\
             &alert.suppress.period=&alert.suppress.fields=",
        ),
        update(
            "search=index%3Dmain+sourcetype%3Dauth+action%3Dsuccess+%7C+stats+count+by+user&is_scheduled=1",
        ),
    ]);
    let body = settings(&[
        ("search", text(SEARCH)),
        ("cron_schedule", text("7 * * * *")),
        ("alert.severity", Json::Int(2)),
        ("alert.managedBy", text("")),
        ("description", text("Sweep.")),
        ("action.correlationsearch.enabled", text("true")),
        ("action.correlationsearch.label", text(NAME)),
        ("is_scheduled", Json::Int(1)),
    ]);
    let done = block_on(async {
        Splunk::new()
            .apply_saved_search(tenant.cx(), NAME, &body, false)
            .await
    })
    .unwrap();
    assert_eq!(done.unwrap(), Some(true));
    assert_eq!(tenant.verify(), Vec::new());
}

/// A block that still sets the throttle keeps the order: its members in the
/// first update, `alert.suppress` turned on in the second, after them.
#[test]
fn a_block_that_still_throttles_turns_suppression_on_in_the_second_update() {
    let tenant = tenant(vec![
        lookup(),
        update(
            "search=index%3Dmain+sourcetype%3Dauth+action%3Dsuccess+%7C+stats+count+by+user&cron_schedule=9+*+*+*+*&alert.severity=2\
             &action.correlationsearch.enabled=true&action.correlationsearch.label=Sweep+Rule+-+Rule\
             &alert.suppress.period=1h&alert.suppress.fields=host",
        ),
        update(
            "search=index%3Dmain+sourcetype%3Dauth+action%3Dsuccess+%7C+stats+count+by+user&alert.suppress=1&is_scheduled=1",
        ),
    ]);
    let body = settings(&[
        ("search", text(SEARCH)),
        ("cron_schedule", text("9 * * * *")),
        ("alert.severity", Json::Int(2)),
        ("action.correlationsearch.enabled", text("true")),
        ("action.correlationsearch.label", text(NAME)),
        ("alert.suppress.period", text("1h")),
        ("alert.suppress.fields", text("host")),
        ("alert.suppress", text("1")),
        ("is_scheduled", Json::Int(1)),
    ]);
    let done = block_on(async {
        Splunk::new()
            .apply_saved_search(tenant.cx(), NAME, &body, false)
            .await
    })
    .unwrap();
    assert_eq!(done.unwrap(), Some(true));
    assert_eq!(tenant.verify(), Vec::new());
}

/// The block stops setting everything the compile emits besides the search:
/// the schedule, the trigger condition, the actions and the correlation
/// search's settings. One update carries every clearing, `actions` among
/// them (an action leaves `actions` before its parameters are cleared, and
/// `is_scheduled` goes off with the cron), and only the search waits.
#[test]
fn a_block_that_stops_emitting_everything_clears_it_in_the_first_update() {
    let tenant = tenant(vec![
        lookup_answering(held_everything()),
        update(concat!(
            "search=index%3Dmain+%7C+head+1&alert.managedBy=&description=Sweep.&cron_schedule=&is_scheduled=0&ale",
            "rt_type=always&alert_comparator=&alert_threshold=&actions=&action.notable=0&action.risk=0&action.ema",
            "il=0&action.notable.param.rule_title=&action.notable.param.rule_description=&action.notable.param.se",
            "curity_domain=&action.notable.param.severity=&action.notable.param.drilldown_name=&action.notable.pa",
            "ram.drilldown_search=&action.risk.param._risk=&action.risk.param._risk_message=&action.risk.param._r",
            "isk_score=&action.email.to=&action.email.cc=&action.email.bcc=&action.email.priority=3&action.email.",
            "subject=Splunk+Alert%3A+%24name%24&action.email.message.alert=The+alert+condition+for+%27%24name%24%",
            "27+was+triggered.&action.email.content_type=html&action.email.sendcsv=0&action.email.sendpdf=0&actio",
            "n.email.inline=0&action.email.include.results_link=1&action.email.include.search=0&action.email.incl",
            "ude.trigger=0&action.email.include.trigger_time=0&action.correlationsearch.enabled=0&action.correlat",
            "ionsearch.label=&action.correlationsearch.annotations.mitre_attack=",
        )),
        update("search=index%3Dmain+sourcetype%3Dauth+action%3Dsuccess+%7C+stats+count+by+user"),
    ]);
    let body = settings(&[
        ("search", text(SEARCH)),
        ("alert.managedBy", text("")),
        ("description", text("Sweep.")),
    ]);
    let done = block_on(async {
        Splunk::new()
            .apply_saved_search(tenant.cx(), NAME, &body, false)
            .await
    })
    .unwrap();
    assert_eq!(done.unwrap(), Some(true));
    assert_eq!(tenant.verify(), Vec::new());
}

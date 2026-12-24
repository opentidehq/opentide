//! Carbon Black Cloud's staging retire (`Deployer::retire_staged`, #4228,
//! carbon-black-cloud-1.0 "Pull-request staging"): every watchlist of the org
//! is listed, each report a watchlist without a `classifier` lists is read
//! once, and each report that holds the rule's IOC alone is deleted. A
//! report that holds it among others is left, and a listing, a report or a `404` that does not read as its shape deletes
//! nothing. The console is a stateful stand-in (wiremock); every answer is
//! synthetic.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;

use opentide_connectors::carbon_black::{self, CarbonBlack};
use opentide_connectors::connector::{
    DeployError, DeployScope, Deployer, Retired, StagedDelete, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::any;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const TOKEN: &str = "cbc-token-never-in-a-message";
/// The retired rule's UUID: its IOC's id.
const UUID: &str = "7f3a9c1e-4b2d-4e8a-9c6f-2a5b8d1e3f70";
/// Another rule's UUID.
const OTHER_UUID: &str = "1d8e6b42-93af-4c17-b05e-c4f2a7d9e813";
/// The org's paths.
const ORG: &str = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01";
/// Report ids, none a substring of another.
const A: &str = "Rep0aaa1";
const B: &str = "Rep0bbb2";

/// What the stand-in console holds and has been asked.
#[derive(Default)]
struct State {
    /// The listing's `results`.
    watchlists: Vec<Value>,
    /// The whole listing is answered with this status and body instead.
    listing: Option<(u16, String)>,
    /// The reports held, by id.
    reports: BTreeMap<String, Value>,
    /// A status and body a report's read is answered with instead, by id.
    reads: BTreeMap<String, (u16, String)>,
    /// A status and body the delete is answered with instead; the report
    /// stays held.
    delete: Option<(u16, String)>,
    /// As [`Self::delete`], for the delete of one report, by id.
    delete_of: BTreeMap<String, (u16, String)>,
    /// Every request, as `LIST`, `READ <id>`, `DELETE <id>`, or
    /// `<verb> <path>` for any other, in order.
    calls: Vec<String>,
}

#[derive(Clone, Default)]
struct Console(Arc<Mutex<State>>);

impl Console {
    fn state(&self) -> MutexGuard<'_, State> {
        self.0.lock().unwrap()
    }
}

fn answer(status: u16, body: &str) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_string(body)
}

/// Carbon Black Cloud's own not-found for the report *id*.
fn not_found(id: &str) -> String {
    json!({"message": format!("Report {id} not found")}).to_string()
}

impl Respond for Console {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let mut state = self.state();
        let verb = request.method.to_string();
        let path = request.url.path().to_owned();
        let report = path
            .strip_prefix(ORG)
            .and_then(|rest| rest.strip_prefix("/reports/"))
            .map(str::to_owned);
        match (verb.as_str(), report) {
            ("GET", None) if path == format!("{ORG}/watchlists") => {
                state.calls.push("LIST".to_owned());
                if let Some((status, body)) = &state.listing {
                    return answer(*status, body);
                }
                answer(200, &json!({"results": state.watchlists}).to_string())
            }
            ("GET", Some(id)) => {
                state.calls.push(format!("READ {id}"));
                if let Some((status, body)) = state.reads.get(&id) {
                    return answer(*status, body);
                }
                match state.reports.get(&id) {
                    Some(held) => answer(200, &held.to_string()),
                    None => answer(404, &not_found(&id)),
                }
            }
            ("DELETE", Some(id)) => {
                state.calls.push(format!("DELETE {id}"));
                if let Some((status, body)) = state.delete_of.get(&id).or(state.delete.as_ref()) {
                    return answer(*status, body);
                }
                match state.reports.remove(&id) {
                    Some(_) => ResponseTemplate::new(204),
                    None => answer(404, &not_found(&id)),
                }
            }
            _ => {
                state.calls.push(format!("{verb} {path}"));
                answer(405, "unexpected")
            }
        }
    }
}

/// A stand-in console and its server.
struct Run {
    console: Console,
    api: MockServer,
}

impl Run {
    fn new() -> Self {
        let console = Console::default();
        let api = block_on(async {
            let api = MockServer::start().await;
            Mock::given(any())
                .respond_with(console.clone())
                .mount(&api)
                .await;
            api
        })
        .unwrap();
        Self { console, api }
    }

    /// A run whose one watchlist, `opentide`, lists *ids*.
    fn listing(ids: &[&str]) -> Self {
        let run = Self::new();
        run.watch("opentide", ids);
        run
    }

    /// Adds the watchlist *name* listing *ids*.
    fn watch(&self, name: &str, ids: &[&str]) {
        self.console
            .state()
            .watchlists
            .push(json!({"id": name, "name": name, "report_ids": ids}));
    }

    /// Holds the report *id* whose IOCs have the ids *iocs*.
    fn hold(&self, id: &str, iocs: &[&str]) {
        let iocs: Vec<Value> = iocs
            .iter()
            .map(|ioc| json!({"id": ioc, "match_type": "query", "values": ["x"]}))
            .collect();
        self.console
            .state()
            .reports
            .insert(id.to_owned(), json!({"id": id, "iocs_v2": iocs}));
    }

    /// Answers the read of report *id* with *status* and *body*.
    fn answer_read(&self, id: &str, status: u16, body: &str) {
        self.console
            .state()
            .reads
            .insert(id.to_owned(), (status, body.to_owned()));
    }

    fn holds(&self, id: &str) -> bool {
        self.console.state().reports.contains_key(id)
    }

    fn calls(&self) -> Vec<String> {
        self.console.state().calls.clone()
    }

    fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\nwatchlist = \
             \"opentide\"\n",
            self.api.uri()
        ))
        .unwrap();
        let env = Environment::from_pairs([("CBC_TOKEN", TOKEN)]);
        let settings = carbon_black::http_settings(Duration::from_secs(30));
        let tenant = Tenant::from_setup(
            carbon_black::PLATFORM,
            "cbc",
            &setup,
            &env,
            Mode::Required,
            &settings,
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
        let cancel = CancellationToken::new();
        block_on(CarbonBlack::default().retire_staged(
            TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            },
            request,
        ))
        .unwrap()
    }

    /// Retires the rule [`UUID`], bound by that id.
    fn retire_rule(&self) -> Result<Retired, DeployError> {
        self.retire(&StagedDelete::new(UUID, UUID))
    }
}

fn strings(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

fn read(id: &str) -> String {
    format!("READ {id}")
}

fn delete(id: &str) -> String {
    format!("DELETE {id}")
}

/// The message of the failure *run*'s retire ends in, after checking its
/// scope, that it names the IOC and never the token.
fn failure(run: &Run, scope: DeployScope) -> String {
    let error = run.retire_rule().unwrap_err();
    assert_eq!(error.scope, scope, "{}", error.failure.message);
    assert!(
        error.failure.message.contains(UUID),
        "{}",
        error.failure.message
    );
    assert!(!error.to_string().contains(TOKEN));
    error.failure.message
}

/// One watchlist lists two reports and one of them holds the rule's IOC
/// alone. Both are read, the holder is deleted, and the other stays.
#[test]
fn the_report_that_holds_the_ioc_alone_is_deleted() {
    for (holder, other) in [(A, B), (B, A)] {
        let run = Run::listing(&[A, B]);
        run.hold(holder, &[UUID]);
        run.hold(other, &[OTHER_UUID]);
        assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
        assert!(!run.holds(holder));
        assert!(run.holds(other));
        assert_eq!(
            run.calls(),
            strings(&["LIST", &read(A), &read(B), &delete(holder)])
        );
    }
}

/// A binding that is not the rule's uuid, byte for byte, names an IOC that
/// opentide did not write for the rule. It is left and nothing is sent.
#[test]
fn a_binding_that_is_not_the_uuid_is_left_with_nothing_sent() {
    let upper = UUID.to_ascii_uppercase();
    let padded = format!(" {UUID}");
    let trailing = format!("{UUID}\n");
    for id in [OTHER_UUID, &upper, &padded, &trailing, ""] {
        let run = Run::listing(&[A]);
        run.hold(A, &[id]);
        let Retired::Left(reason) = run.retire(&StagedDelete::new(id, UUID)).unwrap() else {
            panic!("{id:?} was not left");
        };
        assert!(reason.contains(&format!("{id:?}")), "{reason}");
        assert!(reason.contains(UUID), "{reason}");
        assert_eq!(run.calls(), Vec::<String>::new(), "{id:?}");
    }
}

/// An IOC counts only when its id is the recorded one exactly. Another case,
/// a suffix or a prefix is another IOC, so the copy is gone and nothing is
/// deleted once every report was read.
#[test]
fn no_report_holding_exactly_the_ioc_is_gone() {
    let upper = UUID.to_ascii_uppercase();
    let suffixed = format!("{UUID}-2");
    let cut = UUID.strip_suffix('0').unwrap();
    let run = Run::listing(&[A, B]);
    run.hold(A, &[&upper, cut]);
    run.hold(B, &[&suffixed]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Gone);
    assert!(run.holds(A) && run.holds(B));
    assert_eq!(run.calls(), strings(&["LIST", &read(A), &read(B)]));
}

/// Watchlists that list no report, or an org with no watchlist, hold no copy.
/// The listing is the only request.
#[test]
fn a_listing_with_no_report_is_gone() {
    for run in [Run::new(), Run::listing(&[])] {
        assert_eq!(run.retire_rule().unwrap(), Retired::Gone);
        assert_eq!(run.calls(), strings(&["LIST"]));
    }
}

/// A report that two watchlists list, or one lists twice, is one report. It
/// is read once, in the order of its first listing, and is one holder.
#[test]
fn a_report_listed_twice_is_read_once_and_is_one_holder() {
    let run = Run::listing(&[B, A, B]);
    run.watch("second", &[A, B]);
    run.hold(A, &[UUID]);
    run.hold(B, &[OTHER_UUID]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
    assert_eq!(
        run.calls(),
        strings(&["LIST", &read(B), &read(A), &delete(A)])
    );
}

/// A watchlist with a `classifier` is a feed's. Its reports are never read,
/// and it needs no `report_ids`. A report another watchlist lists too is
/// still read.
#[test]
fn a_classified_watchlist_is_skipped() {
    let run = Run::new();
    let classifier = json!({"key": "feed_id", "value": "x"});
    run.console.state().watchlists = vec![
        json!({"name": "feed", "classifier": classifier, "report_ids": [A, B]}),
        json!({"name": "feed without ids", "classifier": classifier}),
        json!({"name": "mine", "report_ids": [B]}),
    ];
    run.hold(A, &[UUID]);
    run.hold(B, &[OTHER_UUID]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Gone);
    assert!(run.holds(A));
    assert_eq!(run.calls(), strings(&["LIST", &read(B)]));
}

/// A `classifier` that is `null` is no classifier, so the watchlist's reports
/// are read.
#[test]
fn a_null_classifier_is_no_classifier() {
    let run = Run::new();
    run.console.state().watchlists =
        vec![json!({"name": "mine", "classifier": null, "report_ids": [A]})];
    run.hold(A, &[UUID]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
    assert_eq!(run.calls(), strings(&["LIST", &read(A), &delete(A)]));
}

/// A block can name its own watchlist, so every watchlist is searched and not
/// only the tenant's `setup.watchlist`.
#[test]
fn a_holder_in_another_watchlist_is_deleted() {
    let run = Run::listing(&[A]);
    run.watch("a-block's-own", &[B]);
    run.hold(A, &[OTHER_UUID]);
    run.hold(B, &[UUID]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
    assert!(!run.holds(B));
    assert_eq!(
        run.calls(),
        strings(&["LIST", &read(A), &read(B), &delete(B)])
    );
}

/// A report that holds the IOC among others is not proven opentide's. It is
/// left, neither deleted nor edited, and the reason names it and counts its
/// IOCs.
#[test]
fn a_report_holding_the_ioc_among_others_is_left() {
    for iocs in [
        vec![UUID, OTHER_UUID],
        vec![OTHER_UUID, UUID],
        vec![UUID, UUID],
    ] {
        let run = Run::listing(&[A]);
        run.hold(A, &iocs);
        let Retired::Left(reason) = run.retire_rule().unwrap() else {
            panic!("{iocs:?} was not left");
        };
        assert!(reason.contains(&format!("{A:?}")), "{reason}");
        assert!(reason.contains("among 2 IOCs"), "{reason}");
        assert!(run.holds(A));
        assert_eq!(run.calls(), strings(&["LIST", &read(A)]), "{iocs:?}");
    }
}

/// #4856: a rename cut off between its two writes leaves the rule in two
/// reports. Each that holds the IOC alone is deleted; one that holds it among
/// others is left, and named alone.
#[test]
fn every_report_that_holds_the_ioc_alone_is_deleted() {
    let run = Run::listing(&[A, B]);
    run.hold(A, &[UUID]);
    run.hold(B, &[UUID]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
    assert!(!run.holds(A) && !run.holds(B));
    assert_eq!(
        run.calls(),
        strings(&["LIST", &read(A), &read(B), &delete(A), &delete(B)])
    );

    let run = Run::listing(&[A, B]);
    run.hold(A, &[UUID, OTHER_UUID]);
    run.hold(B, &[UUID]);
    let Retired::Left(reason) = run.retire_rule().unwrap() else {
        panic!("{A} was not left");
    };
    // Both are told (#4944).
    let deleted = format!("report {B:?}, which held it alone, was deleted");
    assert!(reason.contains(A) && reason.ends_with(&deleted), "{reason}");
    assert!(run.holds(A) && !run.holds(B));
    assert_eq!(
        run.calls(),
        strings(&["LIST", &read(A), &read(B), &delete(B)])
    );
}

/// #4856: a delete refused for one of the rule's reports fails the rule after
/// the other was asked for, and the next run deletes what is left. A refused
/// token stops at once.
#[test]
fn a_refused_delete_of_one_report_does_not_spare_the_other() {
    for (status, scope, asked) in [
        (500, DeployScope::Rule, vec![delete(A), delete(B)]),
        (401, DeployScope::Tenant, vec![delete(A)]),
    ] {
        let run = Run::listing(&[A, B]);
        run.hold(A, &[UUID]);
        run.hold(B, &[UUID]);
        run.console
            .state()
            .delete_of
            .insert(A.to_owned(), (status, String::new()));
        let message = failure(&run, scope);
        assert!(message.contains(A), "{message}");
        assert!(run.holds(A));
        assert_eq!(run.holds(B), status == 401);
        assert_eq!(run.calls()[3..], asked);
        run.console.state().delete_of.clear();
        assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
        assert!(!run.holds(A) && !run.holds(B));
    }
}

/// A listing that is not `{"results": [...]}`, or a watchlist in it that does
/// not read, could hide the rule's report. The rule fails and no report is
/// read, even when an earlier watchlist read well.
#[test]
fn a_listing_of_another_shape_fails_the_rule() {
    let good = json!({"name": "good", "report_ids": [A]});
    let with = |watchlist: Value| json!({"results": [good, watchlist]}).to_string();
    let bodies = [
        "<html>not JSON</html>".to_owned(),
        String::new(),
        "{}".to_owned(),
        "[]".to_owned(),
        json!({"results": {}}).to_string(),
        json!({"results": null}).to_string(),
        with(json!("watchlist")),
        with(json!(["name"])),
        with(json!({"report_ids": [B]})),
        with(json!({"name": 7, "report_ids": [B]})),
        with(json!({"name": "w"})),
        with(json!({"name": "w", "classifier": null})),
        with(json!({"name": "w", "report_ids": null})),
        with(json!({"name": "w", "report_ids": B})),
        with(json!({"name": "w", "report_ids": [7]})),
        with(json!({"name": "w", "report_ids": [B, null]})),
        with(json!({"name": "w", "report_ids": [""]})),
    ];
    for body in bodies {
        let run = Run::new();
        run.hold(A, &[UUID]);
        run.console.state().listing = Some((200, body.clone()));
        let message = failure(&run, DeployScope::Rule);
        assert!(message.contains("watchlist listing"), "{body}: {message}");
        assert!(run.holds(A));
        assert_eq!(run.calls(), strings(&["LIST"]), "{body}");
    }
}

/// A listed report id of `.` or `..` would ask for another path. It is never
/// sent, and the rule fails.
#[test]
fn a_report_id_no_path_can_hold_fails_the_rule() {
    for id in [".", ".."] {
        let run = Run::listing(&[id]);
        let message = failure(&run, DeployScope::Rule);
        assert!(message.contains(&format!("{id:?}")), "{message}");
        assert_eq!(run.calls(), strings(&["LIST"]), "{id}");
    }
}

/// A report that does not read as the one asked for, with its IOCs and their
/// ids, could be the rule's. The rule fails and nothing is deleted, though
/// another report holds the IOC alone.
#[test]
fn a_report_of_another_shape_fails_the_rule() {
    let bodies = [
        "not JSON".to_owned(),
        String::new(),
        "[]".to_owned(),
        json!({"id": "Rep0zzz9", "iocs_v2": []}).to_string(),
        json!({"iocs_v2": []}).to_string(),
        json!({"id": 7, "iocs_v2": []}).to_string(),
        json!({"id": B}).to_string(),
        json!({"id": B, "iocs_v2": null}).to_string(),
        json!({"id": B, "iocs_v2": {}}).to_string(),
        json!({"id": B, "iocs_v2": [UUID]}).to_string(),
        json!({"id": B, "iocs_v2": [{"values": []}]}).to_string(),
        json!({"id": B, "iocs_v2": [{"id": 7}]}).to_string(),
        json!({"id": B, "iocs_v2": [{"id": UUID}, {}]}).to_string(),
    ];
    for body in bodies {
        let run = Run::listing(&[A, B]);
        run.hold(A, &[UUID]);
        run.answer_read(B, 200, &body);
        let message = failure(&run, DeployScope::Rule);
        assert!(message.contains(B), "{body}: {message}");
        assert!(run.holds(A));
        assert_eq!(
            run.calls(),
            strings(&["LIST", &read(A), &read(B)]),
            "{body}"
        );
    }
}

/// A `404` whose JSON names the report id, at any depth, is Carbon Black
/// Cloud's not-found for that report. It holds nothing, and the rest decide:
/// gone when they hold no IOC, deleted when one does.
#[test]
fn a_reports_own_not_found_holds_nothing() {
    let bodies = [
        not_found(A),
        json!({"error": {"detail": format!("no report {A}")}}).to_string(),
        json!({"errors": [1, null, {"report": A}]}).to_string(),
        json!(A).to_string(),
        // Quoted, or at a sentence's end: punctuation bounds the id.
        json!({"message": format!("Report '{A}' not found.")}).to_string(),
        json!({"message": format!("Report not found: {A}.")}).to_string(),
    ];
    for body in bodies {
        let run = Run::listing(&[A, B]);
        run.answer_read(A, 404, &body);
        run.hold(B, &[OTHER_UUID]);
        assert_eq!(run.retire_rule().unwrap(), Retired::Gone, "{body}");
        assert_eq!(run.calls(), strings(&["LIST", &read(A), &read(B)]));

        let run = Run::listing(&[A, B]);
        run.answer_read(A, 404, &body);
        run.hold(B, &[UUID]);
        assert_eq!(run.retire_rule().unwrap(), Retired::Deleted, "{body}");
        assert_eq!(
            run.calls(),
            strings(&["LIST", &read(A), &read(B), &delete(B)])
        );
    }
}

/// Any other `404` is a failed read: a route's, one that names another id or
/// the id only in a path, or another status that names the id. The report
/// could still exist, so nothing is deleted.
#[test]
fn a_404_that_is_not_the_reports_own_fails_the_rule() {
    let route = format!("{ORG}/reports/{A}");
    let answers = [
        (404, format!("<html>Report {A} not found</html>")),
        (404, format!("Report {A} not found")),
        (404, not_found("Rep0zzz9")),
        (
            404,
            json!({"message": "no route", "path": route}).to_string(),
        ),
        (
            404,
            json!({"message": format!("No route for GET {route}")}).to_string(),
        ),
        (404, json!({A: "not found"}).to_string()),
        // Another id that begins or ends with this one's.
        (
            404,
            json!({"message": format!("Report {A}0 not found")}).to_string(),
        ),
        (
            404,
            json!({"message": format!("Report x{A} not found")}).to_string(),
        ),
        (
            404,
            json!({"message": format!("Report {A}-1 not found")}).to_string(),
        ),
        (
            404,
            json!({"message": format!("Report _{A} not found")}).to_string(),
        ),
        (404, String::new()),
        (404, "{}".to_owned()),
        (400, not_found(A)),
        (403, not_found(A)),
        (410, not_found(A)),
        (500, not_found(A)),
    ];
    for (status, body) in answers {
        let run = Run::listing(&[A, B]);
        run.hold(B, &[UUID]);
        run.answer_read(A, status, &body);
        let error = run.retire_rule().unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status} {body}");
        assert!(
            error.failure.message.contains(&format!("HTTP {status} ")),
            "{body}: {}",
            error.failure.message
        );
        assert!(error.failure.message.contains(UUID));
        assert!(error.failure.message.contains(A));
        assert!(run.holds(B));
        assert_eq!(run.calls(), strings(&["LIST", &read(A)]), "{status} {body}");
    }
}

/// When every listed report answers its own `404`, a misrouted base URL is
/// more likely than reports that all vanished. The rule fails.
#[test]
fn every_listed_report_answering_404_fails_the_rule() {
    for ids in [vec![A], vec![A, B]] {
        let run = Run::listing(&ids);
        let message = failure(&run, DeployScope::Rule);
        assert!(
            message.contains(&format!("every one of the {} reports", ids.len())),
            "{message}"
        );
        let mut calls = vec!["LIST".to_owned()];
        calls.extend(ids.iter().map(|id| read(id)));
        assert_eq!(run.calls(), calls);
    }
}

/// A read that fails proves no absence, whether the report that holds nothing
/// is read before it or listed after it.
#[test]
fn a_failed_read_leaves_absence_unproven() {
    for (ids, calls) in [
        ([A, B], vec!["LIST".to_owned(), read(A), read(B)]),
        ([B, A], vec!["LIST".to_owned(), read(B)]),
    ] {
        let run = Run::listing(&ids);
        run.hold(A, &[OTHER_UUID]);
        run.answer_read(B, 500, "boom");
        let message = failure(&run, DeployScope::Rule);
        assert!(message.contains("HTTP 500"), "{message}");
        assert!(message.contains("boom"), "{message}");
        assert_eq!(run.calls(), calls);
    }
}

/// A `2xx` to the delete is deleted, also one whose body names the report.
/// Only a `404` reads as not found.
#[test]
fn a_2xx_delete_is_deleted() {
    for (status, body) in [
        (200, String::new()),
        (200, not_found(A)),
        (204, String::new()),
    ] {
        let run = Run::listing(&[A]);
        run.hold(A, &[UUID]);
        run.console.state().delete = Some((status, body.clone()));
        assert_eq!(
            run.retire_rule().unwrap(),
            Retired::Deleted,
            "{status} {body}"
        );
        assert_eq!(run.calls(), strings(&["LIST", &read(A), &delete(A)]));
    }
}

/// The report's own not-found to the delete counts as gone.
#[test]
fn a_delete_answered_the_reports_own_not_found_is_gone() {
    let run = Run::listing(&[A]);
    run.hold(A, &[UUID]);
    run.console.state().delete = Some((404, not_found(A)));
    assert_eq!(run.retire_rule().unwrap(), Retired::Gone);
    assert_eq!(run.calls(), strings(&["LIST", &read(A), &delete(A)]));
}

/// Any other answer to the delete fails the rule: a route's `404`, or a
/// refusal that names the report.
#[test]
fn a_refused_delete_fails_the_rule() {
    let route = json!({"message": format!("No route for DELETE {ORG}/reports/{A}")});
    for (status, body) in [
        (404, format!("Report {A} not found")),
        (404, route.to_string()),
        (404, not_found("Rep0zzz9")),
        (404, String::new()),
        (403, not_found(A)),
        (500, not_found(A)),
    ] {
        let run = Run::listing(&[A]);
        run.hold(A, &[UUID]);
        run.console.state().delete = Some((status, body.clone()));
        let error = run.retire_rule().unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status} {body}");
        assert!(
            error.failure.message.contains(&format!("HTTP {status} ")),
            "{body}: {}",
            error.failure.message
        );
        assert!(error.failure.message.contains(UUID));
        assert!(
            error
                .failure
                .message
                .contains(&format!("DELETE {}", run.api.uri()))
        );
        assert!(run.holds(A));
        assert_eq!(run.calls(), strings(&["LIST", &read(A), &delete(A)]));
    }
}

/// A `401` to the listing, a read or the delete refuses the token. It is the
/// tenant's failure, so no further request is sent.
#[test]
fn refused_credentials_stop_the_tenant() {
    let listing = Run::listing(&[A]);
    listing.console.state().listing = Some((401, "no".to_owned()));
    let reading = Run::listing(&[A, B]);
    reading.answer_read(A, 401, &not_found(A));
    let deleting = Run::listing(&[A]);
    deleting.console.state().delete = Some((401, not_found(A)));
    for (run, calls) in [
        (listing, vec!["LIST".to_owned()]),
        (reading, vec!["LIST".to_owned(), read(A)]),
        (deleting, vec!["LIST".to_owned(), read(A), delete(A)]),
    ] {
        run.hold(A, &[UUID]);
        let error = run.retire_rule().unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{calls:?}");
        assert!(error.failure.message.contains("HTTP 401 "), "{calls:?}");
        assert!(error.failure.message.contains(UUID));
        assert!(!error.to_string().contains(TOKEN));
        assert!(run.holds(A));
        assert_eq!(run.calls(), calls);
    }
}

/// A listing refused with another status, a `404` included, fails the rule
/// and reads nothing, whatever its body.
#[test]
fn a_refused_listing_fails_the_rule() {
    for status in [403, 404, 500] {
        let run = Run::new();
        run.console.state().listing = Some((status, json!({"results": []}).to_string()));
        let error = run.retire_rule().unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status}");
        assert!(error.failure.message.contains(&format!("HTTP {status} ")));
        assert!(error.failure.message.contains(UUID));
        assert_eq!(run.calls(), strings(&["LIST"]), "{status}");
    }
}

/// Each request carries the tenant's token in `X-Auth-Token` and is made
/// under the org key's paths.
#[test]
fn every_request_carries_the_token_to_the_orgs_paths() {
    let run = Run::listing(&[A]);
    run.hold(A, &[UUID]);
    assert_eq!(run.retire_rule().unwrap(), Retired::Deleted);
    let sent: Vec<(String, String, Option<String>)> = block_on(run.api.received_requests())
        .unwrap()
        .unwrap()
        .iter()
        .map(|request| {
            (
                request.method.to_string(),
                request.url.path().to_owned(),
                request
                    .headers
                    .get("X-Auth-Token")
                    .map(|value| value.to_str().unwrap().to_owned()),
            )
        })
        .collect();
    let to = |verb: &str, path: String| (verb.to_owned(), path, Some(TOKEN.to_owned()));
    assert_eq!(
        sent,
        vec![
            to("GET", format!("{ORG}/watchlists")),
            to("GET", format!("{ORG}/reports/{A}")),
            to("DELETE", format!("{ORG}/reports/{A}")),
        ]
    );
}

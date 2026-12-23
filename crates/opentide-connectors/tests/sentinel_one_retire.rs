//! SentinelOne's staging retire (`Deployer::retire_staged`, #4228, #4233,
//! sentinel-one-1.0 "Pull-request staging"): the copy is read by its id and
//! deleted only when its description's last non-empty line is the rule's
//! marker, exactly; a copy the read does not find is gone; a `displaced` copy
//! is deleted without the read; a malformed id is left with nothing sent; a
//! failed read deletes nothing; refused credentials stop the tenant; and a
//! retired copy leaves the run's listing. The console is a stateful stand-in
//! (wiremock); every answer is synthetic.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, MutexGuard};

use opentide_connectors::connector::{
    DeployError, DeployOutcome, DeployRequest, DeployScope, Deployer, Operation, Retired,
    StagedDelete, TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sentinel_one::{self, RULES_PATH, SentinelOne};
use opentide_connectors::{Environment, HttpClient, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::any;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

const TOKEN: &str = "s1-token-never-in-a-message";
/// The retired rule's UUID, which its description's last line carries.
const UUID: &str = "00000000-0000-4000-8005-000000000a01";
/// Another rule's UUID.
const OTHER_UUID: &str = "00000000-0000-4000-8005-000000000a02";
/// The id of the staging copy.
const HELD: &str = "1900000000000000101";
/// The id the console gives a rule it creates.
const CREATED: &str = "1900000000000000900";
/// The scope of the tenant (`site_id`).
const SITE: &str = "77";

/// What the stand-in console holds and has been asked.
#[derive(Default)]
struct State {
    /// The rules held, by id: their listing items.
    rules: BTreeMap<String, Value>,
    /// Every request, as `<verb> <target>` (`LIST`, `READ <id>`, `POST`,
    /// `PUT <id>`, `DELETE <id>`), in order.
    calls: Vec<String>,
    /// A status and body the read by id is answered with instead.
    read: Option<(u16, Value)>,
    /// A status the delete is answered with instead; the rule stays held
    /// unless `delete_drops` is set.
    delete_status: Option<u16>,
    /// The refused delete drops the rule all the same (the console lost it).
    delete_drops: bool,
}

#[derive(Clone, Default)]
struct Console(Arc<Mutex<State>>);

impl Console {
    fn state(&self) -> MutexGuard<'_, State> {
        self.0.lock().unwrap()
    }

    fn calls(&self) -> Vec<String> {
        self.state().calls.clone()
    }

    /// A rule of the tenant's scope under *id* whose description is *text*.
    fn hold_text(&self, id: &str, text: &str) {
        self.state().rules.insert(
            id.to_owned(),
            json!({"id": id, "siteId": SITE, "accountId": "4242", "description": text}),
        );
    }

    /// A rule under *id* whose description ends with the marker line of *uuid*.
    fn hold(&self, id: &str, uuid: &str) {
        self.hold_text(id, &format!("Finds X.\nopentide: {uuid}\n"));
    }

    fn holds(&self, id: &str) -> bool {
        self.state().rules.contains_key(id)
    }
}

fn ok(body: &Value) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(body)
}

fn refused(status: u16) -> ResponseTemplate {
    ResponseTemplate::new(status).set_body_json(json!({"errors": [{"detail": "refused"}]}))
}

impl Respond for Console {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let mut state = self.state();
        let query = request.url.query().unwrap_or_default().to_owned();
        let verb = request.method.to_string();
        let target = request
            .url
            .path()
            .strip_prefix(RULES_PATH)
            .unwrap()
            .trim_matches('/');
        let body: Value = serde_json::from_slice(&request.body).unwrap_or(Value::Null);
        match (verb.as_str(), target) {
            ("GET", "") if query.starts_with("ids=") => {
                let id = query.strip_prefix("ids=").unwrap().to_owned();
                state.calls.push(format!("READ {id}"));
                // Only the first read (the ownership check's) is replaced:
                // the delete's read-back sees the console as it is.
                if let Some((status, body)) = state.read.take() {
                    return ResponseTemplate::new(status).set_body_json(body);
                }
                let held: Vec<Value> = state.rules.get(&id).cloned().into_iter().collect();
                ok(&json!({"data": held, "pagination": {"nextCursor": null}}))
            }
            ("GET", "") => {
                state.calls.push("LIST".to_owned());
                let items: Vec<Value> = state.rules.values().cloned().collect();
                ok(&json!({"data": items, "errors": [], "pagination": {"nextCursor": null}}))
            }
            ("POST", "") => {
                state.calls.push("POST".to_owned());
                let text = body["data"]["description"].clone();
                state.rules.insert(
                    CREATED.to_owned(),
                    json!({"id": CREATED, "siteId": SITE, "description": text}),
                );
                ok(&json!({"data": {"id": CREATED}}))
            }
            ("PUT", id) => {
                state.calls.push(format!("PUT {id}"));
                if !state.rules.contains_key(id) {
                    return refused(404);
                }
                ok(&json!({"data": {"id": id}}))
            }
            ("DELETE", "") => {
                let id = body["filter"]["ids"][0].as_i64().unwrap().to_string();
                state.calls.push(format!("DELETE {id}"));
                if let Some(status) = state.delete_status {
                    if state.delete_drops {
                        state.rules.remove(&id);
                    }
                    return refused(status);
                }
                let affected = i32::from(state.rules.remove(&id).is_some());
                ok(&json!({"data": {"affected": affected}}))
            }
            other => panic!("unexpected request {other:?}"),
        }
    }
}

/// A stand-in console, its server, and the platform whose listings last the
/// test's run.
struct Run {
    console: Console,
    api: MockServer,
    platform: SentinelOne,
    /// The tenant's scope lines: a site's (the default) or the account's.
    scope: String,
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
        Self {
            console,
            api,
            platform: SentinelOne::default(),
            scope: format!("account_id = 4242\nsite_id = {SITE}\n"),
        }
    }

    /// A run whose tenant is scoped to the account (no `site_id`).
    fn account_scoped() -> Self {
        Self {
            scope: "account_id = 4242\n".to_owned(),
            ..Self::new()
        }
    }

    fn with_tenant<T>(&self, body: impl FnOnce(TenantContext<'_>) -> T) -> T {
        let setup: opentide_core::json::Object = toml::from_str(&format!(
            "url = \"{}\"\napi_token = \"$S1_TOKEN\"\n{}",
            self.api.uri(),
            self.scope
        ))
        .unwrap();
        let env = Environment::from_pairs([("S1_TOKEN", TOKEN)]);
        let settings = sentinel_one::http_settings();
        let tenant = Tenant::from_setup(
            sentinel_one::PLATFORM,
            "s1",
            &setup,
            &env,
            Mode::Required,
            &settings,
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &settings, &env, None).unwrap();
        let cancel = CancellationToken::new();
        body(TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        })
    }

    fn retire(&self, request: &StagedDelete) -> Result<Retired, DeployError> {
        self.with_tenant(|cx| block_on(self.platform.retire_staged(cx, request)).unwrap())
    }

    fn send(&self, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
        self.with_tenant(|cx| block_on(self.platform.deploy(cx, request)).unwrap())
    }

    fn calls(&self) -> Vec<String> {
        self.console.calls()
    }
}

fn strings(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

/// An adoption that creates the rule *uuid* when no rule carries its marker.
fn adopting(uuid: &str) -> DeployRequest {
    let body = serde_json::to_vec(&json!({
        "data": {"name": "r", "description": format!("Finds X.\nopentide: {uuid}")},
        "filter": {"siteIds": [SITE]},
    }))
    .unwrap();
    DeployRequest::new(uuid, Operation::Create, body).adopting()
}

fn read(id: &str) -> String {
    format!("READ {id}")
}

fn delete(id: &str) -> String {
    format!("DELETE {id}")
}

#[test]
fn a_copy_that_carries_the_marker_is_read_then_deleted() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).unwrap(),
        Retired::Deleted
    );
    assert!(!run.console.holds(HELD));
    // The read, the delete, and the delete's read-back.
    assert_eq!(
        run.calls(),
        strings(&[&read(HELD), &delete(HELD), &read(HELD)])
    );
}

#[test]
fn a_padded_or_zero_led_id_is_left_with_nothing_sent() {
    // The caller compared the id as recorded; normalising it would delete
    // another rule (a displaced "0123" is not the shard's "123").
    let run = Run::new();
    run.console.hold(HELD, UUID);
    for id in [
        format!(" {HELD}"),
        format!("{HELD}\n"),
        format!("0{HELD}"),
        format!("+{HELD}"),
    ] {
        for request in [
            StagedDelete::new(id.as_str(), UUID),
            StagedDelete::displaced(id.as_str(), UUID),
        ] {
            assert!(
                matches!(run.retire(&request).unwrap(), Retired::Left(_)),
                "{id:?}"
            );
        }
    }
    assert!(run.console.holds(HELD));
    assert_eq!(run.calls(), Vec::<String>::new());
}

#[test]
fn a_read_whose_404_names_the_id_is_gone_and_nothing_is_deleted() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.state().read = Some((
        404,
        json!({"errors": [{"detail": format!("Could not find rule with id {HELD}")}]}),
    ));
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).unwrap(),
        Retired::Gone
    );
    assert!(run.console.holds(HELD));
    assert_eq!(run.calls(), strings(&[&read(HELD)]));
}

#[test]
fn a_copy_outside_the_tenants_scope_is_left_and_nothing_is_deleted() {
    let marker = format!("Finds X.\nopentide: {UUID}");
    let items = [
        // Another site.
        json!({"id": HELD, "siteId": "78", "accountId": "4242", "description": marker}),
        // The account's, not the site's.
        json!({"id": HELD, "siteId": null, "accountId": "4242", "description": marker}),
        // A group's of the tenant's site (#4375).
        json!({"id": HELD, "groupId": "5", "siteId": SITE, "accountId": "4242",
               "description": marker}),
        // No scope at all.
        json!({"id": HELD, "description": marker}),
    ];
    for item in items {
        let run = Run::new();
        run.console
            .state()
            .rules
            .insert(HELD.to_owned(), item.clone());
        let Retired::Left(reason) = run.retire(&StagedDelete::new(HELD, UUID)).unwrap() else {
            panic!("{item} was not left");
        };
        assert_eq!(
            reason,
            format!("SentinelOne rule {HELD} is not in the tenant's scope {SITE}")
        );
        assert!(run.console.holds(HELD));
        assert_eq!(run.calls(), strings(&[&read(HELD)]), "{item}");
    }
}

#[test]
fn a_copy_the_read_does_not_find_is_gone_and_nothing_is_deleted() {
    let run = Run::new();
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).unwrap(),
        Retired::Gone
    );
    assert_eq!(run.calls(), strings(&[&read(HELD)]));
}

#[test]
fn a_copy_without_the_exact_marker_is_left_and_nothing_is_deleted() {
    let upper = UUID.to_ascii_uppercase();
    let texts = [
        // Another rule's marker.
        format!("Finds X.\nopentide: {OTHER_UUID}"),
        // The marker in another case: no case folding.
        format!("Finds X.\nopentide: {upper}"),
        // The marker on an earlier line is not the marker.
        format!("opentide: {UUID}\nFinds X."),
        // The marker with other text on its line.
        format!("Finds X.\nopentide: {UUID} (copy)"),
        // No marker at all.
        "Finds X.".to_owned(),
    ];
    for text in texts {
        let run = Run::new();
        run.console.hold_text(HELD, &text);
        let Retired::Left(reason) = run.retire(&StagedDelete::new(HELD, UUID)).unwrap() else {
            panic!("{text:?} was not left");
        };
        assert_eq!(
            reason,
            format!("SentinelOne rule {HELD} does not carry the marker \"opentide: {UUID}\"")
        );
        assert!(run.console.holds(HELD), "{text:?}");
        assert_eq!(run.calls(), strings(&[&read(HELD)]), "{text:?}");
    }
}

#[test]
fn a_copy_with_no_description_is_left() {
    let run = Run::new();
    run.console
        .state()
        .rules
        .insert(HELD.to_owned(), json!({"id": HELD, "siteId": SITE}));
    assert!(matches!(
        run.retire(&StagedDelete::new(HELD, UUID)).unwrap(),
        Retired::Left(_)
    ));
    assert_eq!(run.calls(), strings(&[&read(HELD)]));
}

#[test]
fn a_displaced_copy_is_deleted_without_the_read() {
    let run = Run::new();
    run.console.hold(HELD, OTHER_UUID);
    assert_eq!(
        run.retire(&StagedDelete::displaced(HELD, UUID)).unwrap(),
        Retired::Deleted
    );
    assert_eq!(run.calls(), strings(&[&delete(HELD), &read(HELD)]));
}

#[test]
fn a_malformed_id_is_left_with_nothing_sent() {
    for id in [
        "",
        "  ",
        "abc",
        "-1900000000000000101",
        "+1900000000000000101",
        "1.9e18",
        "19000000000000001 01",
        // Not an i64.
        "99999999999999999999",
        "0",
        "0123",
        " 123",
        "123 ",
    ] {
        let run = Run::new();
        for request in [
            StagedDelete::new(id, UUID),
            StagedDelete::displaced(id, UUID),
        ] {
            let Retired::Left(reason) = run.retire(&request).unwrap() else {
                panic!("{id:?} was not left");
            };
            assert_eq!(
                reason,
                format!("{id:?} is not a SentinelOne rule id (a whole number, as recorded)")
            );
        }
        assert_eq!(run.calls(), Vec::<String>::new(), "{id:?}");
    }
}

#[test]
fn a_read_with_refused_credentials_stops_the_tenant_and_deletes_nothing() {
    for status in [401, 403] {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        run.console.state().read = Some((status, json!({"errors": [{"detail": "no"}]})));
        let error = run.retire(&StagedDelete::new(HELD, UUID)).unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{status}");
        assert_eq!(error.failure.code, "sentinel_one_unauthorized", "{status}");
        assert!(!error.to_string().contains(TOKEN));
        assert!(run.console.holds(HELD));
        assert_eq!(run.calls(), strings(&[&read(HELD)]));
    }
}

#[test]
fn a_read_that_fails_or_cannot_be_read_deletes_nothing() {
    let answers = [
        (400, json!({"errors": [{"detail": "bad request"}]})),
        (200, json!({"not": "a list"})),
        // Two rules for one id.
        (
            200,
            json!({"data": [{"id": HELD}, {"id": HELD}], "pagination": {"nextCursor": null}}),
        ),
    ];
    for (status, body) in answers {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        run.console.state().read = Some((status, body.clone()));
        let error = run.retire(&StagedDelete::new(HELD, UUID)).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{body}");
        assert_eq!(
            error.failure.code,
            sentinel_one::RULE_LOOKUP_FAILED,
            "{body}"
        );
        assert!(
            error.failure.message.starts_with(&format!(
                "SentinelOne rule {HELD} of tenant \"s1\" could not be read ("
            )),
            "{}",
            error.failure.message
        );
        assert!(run.console.holds(HELD));
        assert_eq!(run.calls(), strings(&[&read(HELD)]), "{body}");
    }
}

#[test]
fn a_read_whose_404_is_the_routes_stops_the_tenant() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.state().read = Some((404, json!({"errors": [{"detail": "no such route"}]})));
    let error = run.retire(&StagedDelete::new(HELD, UUID)).unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert!(run.console.holds(HELD));
}

#[test]
fn a_delete_with_refused_credentials_stops_the_tenant() {
    for status in [401, 403] {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        run.console.state().delete_status = Some(status);
        let error = run.retire(&StagedDelete::new(HELD, UUID)).unwrap_err();
        assert_eq!(error.scope, DeployScope::Tenant, "{status}");
        assert_eq!(error.failure.code, "sentinel_one_unauthorized", "{status}");
        assert!(run.console.holds(HELD));
        // Never read back as gone.
        assert_eq!(run.calls(), strings(&[&read(HELD), &delete(HELD)]));
    }
}

#[test]
fn a_refused_delete_the_read_back_shows_gone_is_gone() {
    for status in [400, 404] {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        {
            let mut state = run.console.state();
            state.delete_status = Some(status);
            state.delete_drops = true;
        }
        assert_eq!(
            run.retire(&StagedDelete::new(HELD, UUID)).unwrap(),
            Retired::Gone,
            "{status}"
        );
        assert_eq!(
            run.calls(),
            strings(&[&read(HELD), &delete(HELD), &read(HELD)])
        );
    }
}

#[test]
fn a_refused_delete_the_read_back_still_lists_fails_the_rule() {
    for status in [400, 404] {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        run.console.state().delete_status = Some(status);
        let error = run.retire(&StagedDelete::new(HELD, UUID)).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule, "{status}");
        assert!(run.console.holds(HELD));
    }
}

/// The run lists the tenant (an adoption of another rule), then retires the
/// staging copy *request*; the copy, still in the run's listing unless the
/// retire took it out, must never be adopted by a later deploy in the run.
fn a_retired_copy_is_never_adopted_later(request: &StagedDelete, retired: &Retired, drop: bool) {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.send(&adopting(OTHER_UUID)).unwrap();
    if drop {
        // The console lost the copy after the run listed it.
        run.console.state().rules.remove(HELD);
    }
    assert_eq!(&run.retire(request).unwrap(), retired);
    let adopted = run.send(&adopting(UUID)).unwrap();
    assert_eq!(adopted.remote_id.as_deref(), Some(CREATED));
    assert!(
        !run.calls().contains(&format!("PUT {HELD}")),
        "{:?}",
        run.calls()
    );
}

#[test]
fn a_deleted_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&StagedDelete::new(HELD, UUID), &Retired::Deleted, false);
}

#[test]
fn a_deleted_displaced_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(
        &StagedDelete::displaced(HELD, UUID),
        &Retired::Deleted,
        false,
    );
}

#[test]
fn a_gone_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(&StagedDelete::new(HELD, UUID), &Retired::Gone, true);
}

#[test]
fn a_gone_displaced_copy_leaves_the_runs_listing() {
    a_retired_copy_is_never_adopted_later(
        &StagedDelete::displaced(HELD, UUID),
        &Retired::Gone,
        true,
    );
}

/// An account-scoped tenant: a copy of the account (`siteId` null) that
/// carries the marker is deleted; one a site of the account holds is outside
/// the scope, and left with nothing deleted.
#[test]
fn an_account_scoped_tenant_retires_only_the_accounts_copy() {
    let marker = format!("Finds X.\nopentide: {UUID}");
    let run = Run::account_scoped();
    run.console.state().rules.insert(
        HELD.to_owned(),
        json!({"id": HELD, "siteId": null, "accountId": "4242", "description": marker}),
    );
    assert_eq!(
        run.retire(&StagedDelete::new(HELD, UUID)).unwrap(),
        Retired::Deleted
    );
    assert!(!run.console.holds(HELD));

    let run = Run::account_scoped();
    run.console.state().rules.insert(
        HELD.to_owned(),
        json!({"id": HELD, "siteId": SITE, "accountId": "4242", "description": marker}),
    );
    let Retired::Left(reason) = run.retire(&StagedDelete::new(HELD, UUID)).unwrap() else {
        panic!("a site's copy was not left");
    };
    assert_eq!(
        reason,
        format!("SentinelOne rule {HELD} is not in the tenant's scope 4242")
    );
    assert!(run.console.holds(HELD));
    assert_eq!(run.calls(), strings(&[&read(HELD)]));
}

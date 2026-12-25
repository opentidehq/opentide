//! SentinelOne's deploy finds a rule by its opentide marker before it creates
//! it (#4228, #4233, RFC 0041): a rule with no recorded id is looked up in the
//! tenant's scope over one listing per tenant per run, a recorded rule the
//! console lost (row 3b) is returned gone by the connector and looked up by
//! the adoption seam, never created again by the connector, and each outcome
//! of the lookup is exact. The console is a stateful stand-in (wiremock); every answer
//! is synthetic.
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, MutexGuard};

use opentide_connectors::connector::{
    DeployError, DeployEvent, DeployFailure, DeployOutcome, DeployRequest, DeployScope,
    DeployWarning, Deployer, Operation, TenantContext,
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
/// The fixture rule's UUID, which its description's last line carries.
const UUID: &str = "00000000-0000-4000-8005-000000000a01";
/// Another rule's UUID.
const OTHER_UUID: &str = "00000000-0000-4000-8005-000000000a02";
/// The id of a rule on the tenant that carries the fixture's marker.
const HELD: &str = "1900000000000000101";
/// The id of a second rule that carries it.
const TWIN: &str = "1900000000000000102";
/// The id a deployment state recorded, which the console no longer holds.
const STALE: &str = "1900000000000000555";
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
    /// The bodies of the `PUT`s, by id.
    puts: Vec<(String, Value)>,
    /// A status the console answers a `PUT` of this id with, instead of
    /// holding it.
    put_status: BTreeMap<String, u16>,
    /// A status the listing is answered with, with a body that is no list.
    list_status: Option<u16>,
    /// A listing answered 200 with a body that is not a list of rules.
    list_garbage: bool,
    /// The `pagination.totalItems` the listing gives, when it gives one.
    list_total: Option<u64>,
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

    /// A rule held in scope *site* under *id*, whose description is *text*.
    fn hold_in(&self, site: &str, id: &str, text: &str) {
        self.state().rules.insert(
            id.to_owned(),
            json!({"id": id, "siteId": site, "accountId": "4242", "description": text}),
        );
    }

    /// A rule of the tenant's scope under *id* whose description ends with the
    /// marker line of *uuid*.
    fn hold(&self, id: &str, uuid: &str) {
        self.hold_in(SITE, id, &format!("Finds X.\nopentide: {uuid}\n"));
    }
}

fn ok(body: &Value) -> ResponseTemplate {
    ResponseTemplate::new(200).set_body_json(body)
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
                let held: Vec<Value> = state.rules.get(&id).cloned().into_iter().collect();
                ok(&json!({"data": held, "pagination": {"nextCursor": null}}))
            }
            ("GET", "") => {
                state.calls.push("LIST".to_owned());
                if let Some(status) = state.list_status {
                    return ResponseTemplate::new(status)
                        .set_body_json(json!({"errors": [{"detail": "listing refused"}]}));
                }
                if state.list_garbage {
                    return ok(&json!({"not": "a list"}));
                }
                assert_eq!(query, format!("siteIds={SITE}&isLegacy=false&limit=100"));
                let items: Vec<Value> = state.rules.values().cloned().collect();
                let mut pagination = json!({"nextCursor": null});
                if let Some(total) = state.list_total {
                    pagination["totalItems"] = json!(total);
                }
                ok(&json!({"data": items, "errors": [], "pagination": pagination}))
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
                state.puts.push((id.to_owned(), body.clone()));
                if let Some(status) = state.put_status.get(id) {
                    return ResponseTemplate::new(*status)
                        .set_body_json(json!({"errors": [{"detail": "refused"}]}));
                }
                let Some(rule) = state.rules.get_mut(id) else {
                    return ResponseTemplate::new(404)
                        .set_body_json(json!({"errors": [{"detail": "no such rule"}]}));
                };
                rule["description"] = body["data"]["description"].clone();
                ok(&json!({"data": {"id": id}}))
            }
            ("DELETE", "") => {
                let id = body["filter"]["ids"][0].as_i64().unwrap().to_string();
                state.calls.push(format!("DELETE {id}"));
                let affected = i32::from(state.rules.remove(&id).is_some());
                ok(&json!({"data": {"affected": affected}}))
            }
            other => panic!("unexpected request {other:?}"),
        }
    }
}

/// A started console.
fn start(console: &Console) -> MockServer {
    block_on(async {
        let api = MockServer::start().await;
        Mock::given(any())
            .respond_with(console.clone())
            .mount(&api)
            .await;
        api
    })
    .unwrap()
}

/// A tenant named *name* on *api*, scoped to site 77.
fn with_tenant<T>(api: &MockServer, name: &str, body: impl FnOnce(TenantContext<'_>) -> T) -> T {
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$S1_TOKEN\"\naccount_id = 4242\nsite_id = {SITE}\n",
        api.uri()
    ))
    .unwrap();
    let env = Environment::from_pairs([("S1_TOKEN", TOKEN)]);
    let settings = sentinel_one::http_settings();
    let tenant = Tenant::from_setup(
        sentinel_one::PLATFORM,
        name,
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

/// A stand-in console, its server, and the platform whose listings last the
/// test's run.
struct Run {
    console: Console,
    api: MockServer,
    platform: SentinelOne,
}

impl Run {
    fn new() -> Self {
        let console = Console::default();
        let api = start(&console);
        Self {
            console,
            api,
            platform: SentinelOne::default(),
        }
    }

    /// *request* deployed to tenant `s1` by the run's platform.
    fn send(&self, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
        self.send_to("s1", request)
    }

    /// *request* deployed to the tenant *name* by the run's platform.
    fn send_to(&self, name: &str, request: &DeployRequest) -> Result<DeployOutcome, DeployError> {
        send_with(&self.platform, &self.api, name, request)
    }
}

fn send_with(
    platform: &SentinelOne,
    api: &MockServer,
    name: &str,
    request: &DeployRequest,
) -> Result<DeployOutcome, DeployError> {
    with_tenant(api, name, |cx| {
        block_on(platform.deploy(cx, request)).unwrap()
    })
}

/// The compiled create body of the rule *uuid*, as `opentide deploy` sends
/// it: its description ends with the marker line.
fn body(uuid: &str, status: &str) -> Vec<u8> {
    serde_json::to_vec(&json!({
        "data": {
            "name": "r",
            "description": format!("Finds X.\nopentide: {uuid}"),
            "status": status,
        },
        "filter": {"siteIds": [SITE]},
    }))
    .unwrap()
}

/// An adoption of the fixture rule under *operation*.
fn adoption(operation: Operation) -> DeployRequest {
    adopting(UUID, operation)
}

fn adopting(uuid: &str, operation: Operation) -> DeployRequest {
    if operation == Operation::Delete {
        DeployRequest::delete(uuid).adopting()
    } else {
        let status = if operation == Operation::Disable {
            "Disabled"
        } else {
            "Active"
        };
        DeployRequest::new(uuid, operation, body(uuid, status)).adopting()
    }
}

/// An update or a disable of the rule recorded under *id*.
fn recorded(id: &str, operation: Operation) -> DeployRequest {
    let status = if operation == Operation::Disable {
        "Disabled"
    } else {
        "Active"
    };
    DeployRequest::new(id, operation, body(UUID, status)).marked(UUID, Vec::new())
}

fn adopted(id: &str) -> DeployEvent {
    DeployEvent::new(sentinel_one::RULE_ADOPTED).with_field("rule_id", id)
}

fn calls(run: &Run) -> Vec<String> {
    run.console.calls()
}

fn strings(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

const OPERATIONS: [Operation; 3] = [Operation::Create, Operation::Disable, Operation::Delete];

#[test]
fn an_adoption_that_finds_no_marked_rule_creates_it() {
    let run = Run::new();
    // Not the fixture's: another rule's marker, a marker that is not the last
    // line, a look-alike, and the fixture's marker in another scope.
    run.console.hold(TWIN, OTHER_UUID);
    run.console.hold_in(
        SITE,
        "1900000000000000103",
        &format!("opentide: {UUID}\nmore"),
    );
    run.console
        .hold_in(SITE, "1900000000000000104", &format!("opentide:{UUID}"));
    run.console
        .hold_in("78", "1900000000000000105", &format!("opentide: {UUID}"));
    let outcome = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(calls(&run), strings(&["LIST", "POST"]));
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.operation, Operation::Create);
    assert_eq!(outcome.events, []);
    assert_eq!(outcome.warnings, []);
}

/// #4375: SentinelOne lists a group's rule with its site's id, and it is not
/// the site's: the site's own is created, or adopted beside it.
#[test]
fn a_marked_rule_in_a_group_of_the_site_is_never_adopted() {
    let in_group = |run: &Run| {
        run.console.hold(TWIN, UUID);
        run.console.state().rules.get_mut(TWIN).unwrap()["groupId"] = json!("5");
    };
    let run = Run::new();
    in_group(&run);
    let outcome = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(calls(&run), strings(&["LIST", "POST"]));
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.events, []);

    let run = Run::new();
    in_group(&run);
    run.console.hold(HELD, UUID);
    let outcome = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(calls(&run), strings(&["LIST", &format!("PUT {HELD}")]));
    assert_eq!(outcome.events, [adopted(HELD)]);
}

#[test]
fn an_adoption_updates_or_disables_the_one_marked_rule_and_records_its_id() {
    for (operation, status) in [
        (Operation::Create, "Active"),
        (Operation::Update, "Active"),
        (Operation::Disable, "Disabled"),
    ] {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        run.console.hold(TWIN, OTHER_UUID);
        let outcome = run.send(&adoption(operation)).unwrap();
        assert_eq!(
            calls(&run),
            strings(&["LIST", &format!("PUT {HELD}")]),
            "{operation:?}"
        );
        let sent = run.console.state().puts[0].1.clone();
        assert_eq!(sent["data"]["status"], status, "{operation:?}");
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD), "{operation:?}");
        // A rule that was found was not created (#4838).
        let applied = match operation {
            Operation::Create => Operation::Update,
            other => other,
        };
        assert_eq!(outcome.operation, applied);
        assert_eq!(outcome.events, [adopted(HELD)], "{operation:?}");
        assert_eq!(outcome.warnings, []);
    }
}

#[test]
fn an_adoption_deletes_the_one_marked_rule() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.hold(TWIN, OTHER_UUID);
    let outcome = run.send(&adoption(Operation::Delete)).unwrap();
    assert_eq!(
        calls(&run),
        strings(&["LIST", &format!("DELETE {HELD}"), &format!("READ {HELD}")])
    );
    assert_eq!(outcome.remote_id, None);
    assert_eq!(outcome.operation, Operation::Delete);
    assert_eq!(outcome.events, [adopted(HELD)]);
    assert_eq!(run.console.state().rules.keys().collect::<Vec<_>>(), [TWIN]);
}

#[test]
fn several_marked_rules_fail_the_rule_and_nothing_is_written() {
    for operation in OPERATIONS {
        let run = Run::new();
        run.console.hold(TWIN, UUID);
        run.console.hold(HELD, UUID);
        let error = run.send(&adoption(operation)).unwrap_err();
        assert_eq!(calls(&run), strings(&["LIST"]), "{operation:?}");
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, sentinel_one::RULE_DUPLICATED);
        // In the order the console listed them.
        assert_eq!(
            error.failure.field("ids"),
            Some(format!("{HELD},{TWIN}").as_str())
        );
        assert_eq!(
            error.failure.message,
            format!(
                "2 SentinelOne rules on this tenant carry the opentide marker of rule {UUID}: \
                 {HELD}, {TWIN}. Nothing was written. Delete all but one of them, or all of \
                 them, and deploy again."
            )
        );
        assert!(error.partial.is_none());
    }
}

#[test]
fn a_disable_or_delete_that_finds_none_is_the_missing_id() {
    for (operation, verb) in [
        (Operation::Disable, "disable"),
        (Operation::Delete, "delete"),
    ] {
        let run = Run::new();
        run.console.hold(TWIN, OTHER_UUID);
        let error = run.send(&adoption(operation)).unwrap_err();
        assert_eq!(calls(&run), strings(&["LIST"]), "{operation:?}");
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, "external_id_missing");
        assert_eq!(
            error.failure.message,
            format!(
                "rule {UUID}: it has no SentinelOne id recorded for this tenant, and no rule there \
                 carries its opentide marker, so there is nothing to {verb}. If a remote copy \
                 exists without the marker, it must be removed by hand."
            )
        );
    }
}

/// An adoption whose rule id is not a UUID names no marker: it fails the
/// lookup and writes nothing, never a create.
#[test]
fn an_adoption_that_is_not_a_uuid_fails_the_lookup() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    for operation in [Operation::Create, Operation::Delete] {
        let error = run.send(&adopting("not-a-uuid", operation)).unwrap_err();
        assert_eq!(error.scope, DeployScope::Rule);
        assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
        assert_eq!(
            error.failure.message,
            "the lookup of rule not-a-uuid by its opentide marker failed, so nothing was \
             written: \"not-a-uuid\" is not a UUID, so no marker can name it"
        );
    }
    assert_eq!(calls(&run), Vec::<String>::new());
}

#[test]
fn a_listing_that_fails_fails_the_rule_and_the_next_rule_lists_again() {
    let run = Run::new();
    run.console.state().list_status = Some(500);
    let first = run.send(&adoption(Operation::Create)).unwrap_err();
    assert_eq!(first.scope, DeployScope::Rule);
    assert_eq!(first.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert_eq!(first.failure.field("platform"), Some("sentinel_one"));
    assert_eq!(first.failure.field("tenant"), Some("s1"));
    assert_eq!(
        first.failure.message,
        format!(
            "the lookup of rule {UUID} by its opentide marker failed, so nothing was written: \
             the SentinelOne STAR rules of tenant \"s1\" could not be listed (SentinelOne \
             refused the listing of the STAR rules on s1 (HTTP 500))"
        )
    );
    // A failed listing is not kept: another rule of the run lists again, and
    // here meets the same failure.
    let second = run
        .send(&adopting(OTHER_UUID, Operation::Delete))
        .unwrap_err();
    assert_eq!(second.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert_eq!(
        second.failure.message,
        first.failure.message.replace(UUID, OTHER_UUID)
    );
    assert_eq!(calls(&run), strings(&["LIST", "LIST"]));
}

/// A rule this run created is in the run's listing from then on: a second
/// adoption of it updates it rather than creating it twice, without listing
/// again. A new run (`Deployer::begin`) lists the tenant afresh.
#[test]
fn a_rule_created_in_the_run_is_found_by_its_marker_until_the_next_run() {
    use opentide_connectors::connector::Deployer;
    let run = Run::new();
    let created = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(CREATED));
    let again = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(CREATED));
    assert_eq!(again.events, [adopted(CREATED)]);
    let put = format!("PUT {CREATED}");
    assert_eq!(calls(&run), strings(&["LIST", "POST", &put]));
    with_tenant(&run.api, "s1", |cx| block_on(run.platform.begin(cx)))
        .unwrap()
        .unwrap();
    run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(calls(&run), strings(&["LIST", "POST", &put, "LIST", &put]));
}

/// A rule the run deleted leaves the run's listing: create X, delete it by
/// its id (as the SDK does, no UUID named), then adopt X again. The adoption
/// creates it again; it never addresses the deleted id.
#[test]
fn a_rule_deleted_in_the_run_is_not_found_by_its_marker_after() {
    let run = Run::new();
    run.send(&adoption(Operation::Create)).unwrap();
    run.send(&DeployRequest::delete(CREATED)).unwrap();
    let again = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(CREATED));
    assert_eq!(again.events, []);
    let (delete, read) = (format!("DELETE {CREATED}"), format!("READ {CREATED}"));
    assert_eq!(
        calls(&run),
        strings(&["LIST", "POST", &delete, &read, "POST"])
    );
}

/// A rule the run finds gone has the console listed again (#4724): create X,
/// the console loses it, a delete of it by its id finds it gone, then adopt X
/// again. The adoption creates it again; it never addresses the gone id.
#[test]
fn a_rule_found_gone_in_the_run_is_not_found_by_its_marker_after() {
    let run = Run::new();
    run.send(&adoption(Operation::Create)).unwrap();
    run.console.state().rules.remove(CREATED);
    let gone = run.send(&DeployRequest::delete(CREATED)).unwrap();
    assert!(gone.gone());
    run.send(&adoption(Operation::Create)).unwrap();
    let (delete, read) = (format!("DELETE {CREATED}"), format!("READ {CREATED}"));
    assert_eq!(
        calls(&run),
        strings(&["LIST", "POST", &delete, &read, "LIST", "POST"])
    );
}

/// A listing that ends short of the `totalItems` SentinelOne counts is not
/// the whole scope: the lookup fails and nothing is written.
#[test]
fn a_listing_short_of_its_total_fails_the_lookup() {
    let run = Run::new();
    run.console.hold(TWIN, OTHER_UUID);
    run.console.state().list_total = Some(5);
    let error = run.send(&adoption(Operation::Create)).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert!(
        error.failure.message.ends_with(
            "(the listing of the STAR rules on s1 ended after 1 rules of the 5 SentinelOne \
             counts)"
        ),
        "{}",
        error.failure.message
    );
    assert_eq!(calls(&run), strings(&["LIST"]));
    // A total the listing reaches is whole.
    run.console.state().list_total = Some(1);
    let created = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(CREATED));
}

#[test]
fn a_listing_that_is_not_a_list_fails_the_rule() {
    let run = Run::new();
    run.console.state().list_garbage = true;
    let error = run.send(&adoption(Operation::Create)).unwrap_err();
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert!(
        error.failure.message.starts_with(&format!(
            "the lookup of rule {UUID} by its opentide marker failed, so nothing was written: "
        )),
        "{}",
        error.failure.message
    );
    assert!(
        error
            .failure
            .message
            .contains("did not answer the listing of the STAR rules on s1 with a data list"),
        "{}",
        error.failure.message
    );
    assert_eq!(calls(&run), strings(&["LIST"]));
}

#[test]
fn a_listing_the_token_is_refused_for_stops_the_tenant_and_is_not_kept() {
    let run = Run::new();
    run.console.state().list_status = Some(401);
    let error = run.send(&adoption(Operation::Create)).unwrap_err();
    // A write's 401 and the listing's report the same code, with the
    // console's answer (#4233).
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "sentinel_one_unauthorized");
    assert_eq!(error.failure.status, Some(401));
    assert!(error.refused_credential());
    assert!(!error.to_string().contains(TOKEN));
    assert_eq!(calls(&run), strings(&["LIST"]));
    // Nothing was kept: once the token is accepted the tenant is listed again.
    run.console.state().list_status = None;
    let created = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(created.remote_id.as_deref(), Some(CREATED));
    assert_eq!(calls(&run), strings(&["LIST", "LIST", "POST"]));
}

#[test]
fn a_run_lists_each_tenant_once_for_its_adoptions() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let first = run.send(&adoption(Operation::Create)).unwrap();
    assert_eq!(first.remote_id.as_deref(), Some(HELD));
    let second = run.send(&adopting(OTHER_UUID, Operation::Create)).unwrap();
    assert_eq!(second.remote_id.as_deref(), Some(CREATED));
    // The listing is the first's: the rule the second created is not looked
    // up again, and nothing is listed twice.
    assert_eq!(
        calls(&run),
        strings(&["LIST", &format!("PUT {HELD}"), "POST"])
    );
    // Another tenant of the run lists its own.
    let other = run
        .send_to("s2", &adopting(UUID, Operation::Create))
        .unwrap();
    assert_eq!(other.remote_id.as_deref(), Some(HELD));
    assert_eq!(calls(&run)[3..], strings(&["LIST", &format!("PUT {HELD}")]));
    // And so does another platform, as another run has.
    run.send_to("s1", &adoption(Operation::Create)).unwrap();
    let again = send_with(
        &SentinelOne::default(),
        &run.api,
        "s1",
        &adoption(Operation::Create),
    )
    .unwrap();
    assert_eq!(again.remote_id.as_deref(), Some(HELD));
    assert_eq!(
        calls(&run)[5..],
        strings(&[&format!("PUT {HELD}"), "LIST", &format!("PUT {HELD}")])
    );
}

#[test]
fn rules_deployed_at_once_on_one_tenant_share_one_listing() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let first = adoption(Operation::Create);
    let second = adopting(OTHER_UUID, Operation::Create);
    // Both lookups start before either listing ends: the second waits on the
    // first's listing rather than making its own.
    let (first, second) = with_tenant(&run.api, "s1", |cx| {
        block_on(async {
            tokio::join!(
                run.platform.deploy(cx, &first),
                run.platform.deploy(cx, &second)
            )
        })
        .unwrap()
    });
    assert_eq!(first.unwrap().remote_id.as_deref(), Some(HELD));
    assert_eq!(second.unwrap().remote_id.as_deref(), Some(CREATED));
    let calls = calls(&run);
    assert_eq!(
        calls.iter().filter(|call| *call == "LIST").count(),
        1,
        "{calls:?}"
    );
}

// --- a recorded rule the console lost (row 3b) -----------------------------------------------

/// The failure of a rule listed with the marker that the console then
/// answered not found.
fn adopted_gone(id: &str) -> String {
    format!(
        "the SentinelOne rule {id} carries the opentide marker of rule {UUID}, but the tenant \
         answered not found when it was sent there. Nothing was written; deploy again."
    )
}

#[test]
fn a_recorded_rule_the_console_lost_is_replaced_by_the_one_that_carries_its_marker() {
    for (operation, status) in [
        (Operation::Update, "Active"),
        (Operation::Disable, "Disabled"),
    ] {
        let run = Run::new();
        run.console.hold(HELD, UUID);
        let outcome = run.send(&recorded(STALE, operation)).unwrap();
        // The recorded rule first, written nothing; then the lookup; then the
        // rule found.
        assert_eq!(
            calls(&run),
            strings(&[&format!("PUT {STALE}"), "LIST", &format!("PUT {HELD}")]),
            "{operation:?}"
        );
        let sent = run.console.state().puts[1].1.clone();
        assert_eq!(sent["data"]["status"], status);
        assert_eq!(outcome.remote_id.as_deref(), Some(HELD));
        assert_eq!(outcome.operation, operation);
        assert_eq!(outcome.events, [adopted(HELD)]);
        assert_eq!(outcome.warnings, []);
    }
}

#[test]
fn a_lost_recorded_rule_with_no_other_marked_rule_is_created_again_by_the_seam_on_an_update() {
    let run = Run::new();
    // Another rule's marker is nobody's.
    run.console.state().put_status.insert(STALE.to_owned(), 404);
    run.console.hold(TWIN, OTHER_UUID);
    let outcome = run.send(&recorded(STALE, Operation::Update)).unwrap();
    assert_eq!(
        calls(&run),
        strings(&[&format!("PUT {STALE}"), "LIST", "POST"])
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.operation, Operation::Update);
    assert_eq!(outcome.events, []);
    assert_eq!(outcome.warnings, []);
}

/// #4507: the console answers the recorded rule's update with a 404 and still
/// lists it, marked or not: it is not known to be gone, so nothing is written
/// beside it, whatever other rule carries the marker, and its id is kept.
#[test]
fn a_recorded_rule_answered_404_that_is_still_listed_fails_the_lookup() {
    for marker in [UUID, OTHER_UUID] {
        for operation in [Operation::Update, Operation::Disable] {
            let run = Run::new();
            run.console.hold(STALE, marker);
            run.console.state().put_status.insert(STALE.to_owned(), 404);
            run.console.hold(HELD, UUID);
            let error = run.send(&recorded(STALE, operation)).unwrap_err();
            assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}"), "LIST"]));
            assert_eq!(error.scope, DeployScope::Rule);
            assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
            assert_eq!(error.failure.field("rule_id"), Some(STALE));
            assert!(error.partial.is_none(), "{operation:?}");
        }
    }
}

#[test]
fn a_lost_recorded_rule_with_no_other_marked_rule_fails_a_disable_as_missing() {
    let run = Run::new();
    run.console.state().put_status.insert(STALE.to_owned(), 404);
    run.console.hold(TWIN, OTHER_UUID);
    let error = run.send(&recorded(STALE, Operation::Disable)).unwrap_err();
    assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}"), "LIST"]));
    assert_eq!(error.failure.code, "external_id_missing");
    let message = format!(
        "rule {UUID}: its recorded SentinelOne rule {STALE} is gone from this tenant, and no \
         rule there carries its opentide marker, so there is nothing to disable. If a remote \
         copy exists without the marker, it must be removed by hand."
    );
    assert_eq!(error.failure.message, message);
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id, None);
    assert_eq!(partial.operation, Operation::Disable);
    assert_eq!(
        partial.warnings,
        [DeployWarning::new("external_id_missing", message)]
    );
}

#[test]
fn a_lost_recorded_rule_that_state_cannot_replace_fails_with_the_refusal_unlooked() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let refusal = DeployFailure::new("deployment_state_unpersisted", "state is read-only");
    let error = run
        .send(&recorded(STALE, Operation::Update).refusing_recreate(refusal.clone()))
        .unwrap_err();
    assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}")]));
    assert_eq!(error.failure, refusal);
}

#[test]
fn several_replacements_for_a_lost_recorded_rule_fail_the_rule() {
    let run = Run::new();
    run.console.state().put_status.insert(STALE.to_owned(), 404);
    run.console.hold(TWIN, UUID);
    run.console.hold(HELD, UUID);
    let error = run.send(&recorded(STALE, Operation::Disable)).unwrap_err();
    assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}"), "LIST"]));
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, sentinel_one::RULE_DUPLICATED);
    assert_eq!(
        error.failure.field("ids"),
        Some(format!("{HELD},{TWIN}").as_str())
    );
    assert_eq!(
        error.failure.message,
        format!(
            "2 SentinelOne rules on this tenant carry the opentide marker of rule {UUID}: \
             {HELD}, {TWIN}. Nothing was written. Delete all but one of them, or all of them, \
             and deploy again."
        )
    );
}

#[test]
fn a_lost_recorded_rule_whose_listing_fails_fails_the_rule() {
    let run = Run::new();
    run.console.state().list_status = Some(500);
    let error = run.send(&recorded(STALE, Operation::Update)).unwrap_err();
    assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}"), "LIST"]));
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert!(
        error.failure.message.starts_with(&format!(
            "the lookup of rule {UUID} by its opentide marker failed, so nothing was written: \
             the SentinelOne STAR rules of tenant \"s1\" could not be listed ("
        )),
        "{}",
        error.failure.message
    );
    assert!(error.failure.message.ends_with(')'));
    // A refused token stops the tenant.
    let refused = Run::new();
    refused.console.state().list_status = Some(401);
    let error = refused
        .send(&recorded(STALE, Operation::Update))
        .unwrap_err();
    assert_eq!(error.scope, DeployScope::Tenant);
    assert_eq!(error.failure.code, "sentinel_one_unauthorized");
}

#[test]
fn a_replacement_the_console_then_refuses_keeps_its_id_for_the_next_run() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.state().put_status.insert(HELD.to_owned(), 400);
    let error = run.send(&recorded(STALE, Operation::Update)).unwrap_err();
    assert_eq!(
        calls(&run),
        strings(&[&format!("PUT {STALE}"), "LIST", &format!("PUT {HELD}")])
    );
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "sentinel_one_rule_invalid");
    let partial = error.partial.as_deref().unwrap();
    assert_eq!(partial.remote_id.as_deref(), Some(HELD));
    assert_eq!(partial.events, [adopted(HELD)]);
}

#[test]
fn a_recorded_rule_that_is_updated_is_never_looked_up() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.hold(STALE, UUID);
    run.console.hold(TWIN, UUID);
    let outcome = run.send(&recorded(STALE, Operation::Update)).unwrap();
    assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}")]));
    assert_eq!(outcome.remote_id.as_deref(), Some(STALE));
    assert_eq!(outcome.events, []);
    assert_eq!(outcome.warnings, []);
}

/// A recorded id that only reads as a rule's names none: written another way
/// it would pass the checks of whose rule it is, which compare text, and act
/// on another rule.
#[test]
fn a_recorded_id_that_is_not_exactly_a_rules_is_refused_and_nothing_is_sent() {
    let run = Run::new();
    run.console.hold("7", UUID);
    for id in [
        "007",
        "+7",
        " 7",
        "7 ",
        "-7",
        "0",
        "7.0",
        "",
        "9223372036854775808",
    ] {
        for operation in [Operation::Update, Operation::Disable, Operation::Delete] {
            let error = run.send(&recorded(id, operation)).unwrap_err();
            assert_eq!(error.failure.code, "deployment_id_invalid", "{id:?}");
        }
    }
    assert_eq!(calls(&run), strings(&[]));
}

#[test]
fn a_lost_rule_of_a_request_that_names_no_marker_fails_without_a_lookup() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    // No `metadata.uuid` (the SDK's request): the console's refusal stands,
    // and nothing is looked up or created.
    let update = DeployRequest::new(STALE, Operation::Update, body(UUID, "Active"));
    let error = run.send(&update).unwrap_err();
    assert_eq!(error.failure.code, "sentinel_one_rule_not_found");
    let disable = DeployRequest::new(STALE, Operation::Disable, body(UUID, "Disabled"));
    let error = run.send(&disable).unwrap_err();
    assert_eq!(error.failure.code, "sentinel_one_rule_not_found");
    // A body that is not JSON is the connector's setup failure, as before.
    let request = DeployRequest::new(STALE, Operation::Update, b"not json".to_vec());
    let error = run.send(&request).unwrap_err();
    assert_eq!(error.failure.code, "tenant_setup_invalid");
    assert_eq!(
        calls(&run),
        strings(&[&format!("PUT {STALE}"), &format!("PUT {STALE}")])
    );
}

#[test]
fn a_marker_that_is_not_a_uuid_finds_no_rule_after_a_404() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let request = DeployRequest::new(STALE, Operation::Update, body(UUID, "Active"))
        .marked("not-a-uuid", Vec::new());
    let outcome = run.send(&request).unwrap();
    assert_eq!(
        calls(&run),
        strings(&[&format!("PUT {STALE}"), "LIST", "POST"])
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
}

/// deployment-state, "A not-found answer is not proof that the rule is gone":
/// the listing is read for the id whatever the marker.
#[test]
fn a_rule_whose_marker_is_not_a_uuid_is_gone_only_when_the_listing_lacks_it() {
    for operation in [Operation::Update, Operation::Disable] {
        let run = Run::new();
        run.console.hold(STALE, OTHER_UUID);
        run.console.state().put_status.insert(STALE.to_owned(), 404);
        let request = recorded(STALE, operation).marked("not-a-uuid", Vec::new());
        let error = run.send(&request).unwrap_err();
        assert_eq!(calls(&run), strings(&[&format!("PUT {STALE}"), "LIST"]));
        assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
        assert!(error.partial.is_none(), "{operation:?}");
    }
}

#[test]
fn a_rule_adopted_and_then_found_gone_fails_the_lookup_and_writes_nothing_more() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.hold(TWIN, OTHER_UUID);
    run.console.state().put_status.insert(HELD.to_owned(), 404);
    let error = run.send(&adoption(Operation::Create)).unwrap_err();
    assert_eq!(calls(&run), strings(&["LIST", &format!("PUT {HELD}")]));
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    assert_eq!(error.failure.field("rule_id"), Some(HELD));
    assert_eq!(error.failure.message, adopted_gone(HELD));
    assert!(error.partial.is_none());
}

#[test]
fn an_adopted_rule_answered_404_and_still_listed_is_never_created_beside() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.state().put_status.insert(HELD.to_owned(), 404);
    run.send(&adoption(Operation::Create)).unwrap_err();
    // The console still lists it: the same request again must not create.
    let second = run.send(&adoption(Operation::Create));
    assert!(
        !calls(&run).contains(&"POST".to_owned()),
        "{second:?} {:?}",
        calls(&run)
    );
}

#[test]
fn a_marked_id_bound_to_another_rule_is_not_adopted() {
    // The rule found is another rule's: the adoption creates its own.
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let request = adoption(Operation::Create).marked(UUID, vec![HELD.to_owned()]);
    let outcome = run.send(&request).unwrap();
    assert_eq!(calls(&run), strings(&["LIST", "POST"]));
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
    assert_eq!(outcome.events, []);
    // With two, the one not bound is the rule's.
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.hold(TWIN, UUID);
    let request = adoption(Operation::Update).marked(UUID, vec![HELD.to_owned()]);
    let outcome = run.send(&request).unwrap();
    assert_eq!(calls(&run), strings(&["LIST", &format!("PUT {TWIN}")]));
    assert_eq!(outcome.remote_id.as_deref(), Some(TWIN));
    assert_eq!(outcome.events, [adopted(TWIN)]);
    // A disable that finds only a bound rule has nothing to disable.
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let request = adoption(Operation::Disable).marked(UUID, vec![HELD.to_owned()]);
    let error = run.send(&request).unwrap_err();
    assert_eq!(calls(&run), strings(&["LIST"]));
    assert_eq!(error.failure.code, "external_id_missing");
    // After a 404 too: the replacement is not a bound rule.
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let request = recorded(STALE, Operation::Update).marked(UUID, vec![HELD.to_owned()]);
    let outcome = run.send(&request).unwrap();
    assert_eq!(
        calls(&run),
        strings(&[&format!("PUT {STALE}"), "LIST", "POST"])
    );
    assert_eq!(outcome.remote_id.as_deref(), Some(CREATED));
}

fn gone_event(id: &str) -> DeployEvent {
    DeployEvent::new(opentide_connectors::connector::RULE_GONE).with_field("rule_id", id)
}

#[test]
fn the_delete_of_a_recorded_rule_the_console_lost_is_gone_without_a_lookup() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    let outcome = run.send(&DeployRequest::delete(STALE)).unwrap();
    assert_eq!(
        calls(&run),
        strings(&[&format!("DELETE {STALE}"), &format!("READ {STALE}")])
    );
    assert_eq!(outcome.remote_id, None);
    assert_eq!(outcome.events, [gone_event(STALE)]);
    assert!(outcome.gone());
}

#[test]
fn the_delete_of_a_recorded_rule_the_console_lost_looks_it_up_when_it_names_its_marker() {
    // None carries it: the rule is gone.
    let run = Run::new();
    run.console.hold(TWIN, OTHER_UUID);
    let request = DeployRequest::delete(STALE).marked(UUID, Vec::new());
    let outcome = run.send(&request).unwrap();
    assert_eq!(
        calls(&run),
        strings(&[&format!("DELETE {STALE}"), &format!("READ {STALE}"), "LIST"])
    );
    assert_eq!(outcome.events, [gone_event(STALE)]);
    assert!(outcome.gone());
    // One carries it: it is deleted, so no `rule_gone` (#4345).
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.console.hold(TWIN, OTHER_UUID);
    let outcome = run.send(&request).unwrap();
    assert_eq!(
        calls(&run),
        strings(&[
            &format!("DELETE {STALE}"),
            &format!("READ {STALE}"),
            "LIST",
            &format!("DELETE {HELD}"),
            &format!("READ {HELD}"),
        ])
    );
    assert_eq!(outcome.remote_id, None);
    assert_eq!(outcome.events, [adopted(HELD)]);
    assert_eq!(run.console.state().rules.keys().collect::<Vec<_>>(), [TWIN]);
}

/// A rule an adoption deleted leaves the run's listing: a second adopted
/// delete of the same rule finds none to delete (as a fresh run would) and
/// fails `external_id_missing`, never sending the delete again.
#[test]
fn a_second_adopted_delete_of_a_deleted_rule_finds_none() {
    let run = Run::new();
    run.console.hold(HELD, UUID);
    run.send(&adoption(Operation::Delete)).unwrap();
    let error = run.send(&adoption(Operation::Delete)).unwrap_err();
    assert_eq!(
        calls(&run),
        strings(&["LIST", &format!("DELETE {HELD}"), &format!("READ {HELD}")])
    );
    assert_eq!(error.scope, DeployScope::Rule);
    assert_eq!(error.failure.code, "external_id_missing");
}

/// A listed rule whose description or scope is there in another shape can't be
/// told from the rule's own copy: the lookup fails and nothing is created.
#[test]
fn a_listed_member_of_another_type_fails_the_lookup_and_creates_nothing() {
    let marked = format!("opentide: {UUID}");
    let odd = [
        json!({"id": HELD, "siteId": SITE, "accountId": "4242", "description": [marked]}),
        json!({"id": HELD, "siteId": [SITE], "accountId": "4242", "description": marked}),
    ];
    for item in odd {
        let run = Run::new();
        run.console
            .state()
            .rules
            .insert(HELD.to_owned(), item.clone());
        let sent = run.send(&adoption(Operation::Create));
        assert_eq!(calls(&run), strings(&["LIST"]), "{item}");
        let failed = sent.unwrap_err();
        assert_eq!(failed.failure.code, sentinel_one::RULE_LOOKUP_FAILED);
    }
}

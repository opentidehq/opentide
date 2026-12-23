//! Splunk's search macros, deployed from the `[[macros]]` of
//! `platforms/splunk.toml` (splunk-macros-1.0, RFC 0033, #3554), against a
//! stand-in tenant installed as the run's transport. The stand-in does what
//! Splunk's documentation says `configs/conf-macros` does (the wire was not
//! probed on a tenant): a create in an app's namespace, `409` for a stanza
//! the app holds, Splunk's not-found for one it does not, a read that can
//! answer another app's global stanza, an `/acl` sub-endpoint. Each rule of
//! the spec is shown by the requests sent, checked against the spec's
//! request goldens (`tests/fixtures/splunk/macros/`), and by the outcome's
//! action, state change, warnings and failure. A test binary of its own:
//! the transport is the process's while installed.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_connectors::connector::{BoxFuture, TenantContext};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::retry::RetryPolicy;
use opentide_connectors::runtime::block_on;
use opentide_connectors::splunk::macros::{
    self, Identity, Macro, MacroAction, MacroDeploy, MacroFinish, MacroOutcome, Retire, Sharing,
    StateChange, StateEntry,
};
use opentide_connectors::splunk::{self, Splunk};
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/splunk/macros");

fn fixture(name: &str) -> Value {
    let text = std::fs::read_to_string(format!("{FIXTURES}/{name}")).unwrap();
    serde_json::from_str(&text).unwrap()
}

/// One request as the stand-in saw it.
#[derive(Clone, Debug)]
struct Seen {
    method: String,
    path: String,
    query: BTreeMap<String, String>,
    content_type: Option<String>,
    body: Option<BTreeMap<String, String>>,
}

impl Seen {
    /// `METHOD path`, the path as sent (percent-encoded).
    fn line(&self) -> String {
        format!("{} {}", self.method, self.path)
    }
}

/// How the stand-in answers one call instead of doing it.
#[derive(Clone, Debug)]
struct Fault {
    method: &'static str,
    path: String,
    /// The status, or `None` for no answer at all (a read timeout).
    status: Option<u16>,
    body: String,
    /// The call is done first, then the fault answered.
    land: bool,
    /// The connection is refused: the request never left.
    refused: bool,
}

impl Fault {
    fn answer(&self) -> Result<(u16, Value), TransportFailure> {
        match self.status {
            Some(status) => Ok((status, serde_json::from_str(&self.body).unwrap())),
            None if self.refused => Err(TransportFailure::Connect {
                reason: "refused by the stand-in".to_owned(),
            }),
            None => Err(TransportFailure::Timeout),
        }
    }
}

#[derive(Debug, Default)]
struct Held {
    /// Stanzas by (app, stanza), as a read's `entry[0]`.
    stanzas: BTreeMap<(String, String), Value>,
    /// Saved searches: (name, app, search).
    saved: Vec<(String, String, String)>,
    seen: Vec<Seen>,
    faults: Vec<Fault>,
    /// The next update of this stanza is followed by someone else's write.
    race_after_update: Option<String>,
    /// The create of this stanza is followed by someone else's write.
    race_after_create: Option<String>,
    /// The owner a create leaves, when not `nobody`: Splunk leaves the
    /// token's user through `servicesNS/nobody` (probed).
    create_owner: Option<String>,
    clock: u32,
}

impl Held {
    fn tick(&mut self) -> String {
        self.clock += 1;
        format!("2026-12-17T10:00:{:02}+00:00", self.clock)
    }
}

#[derive(Clone, Debug, Default)]
struct Stand(Arc<Mutex<Held>>);

fn not_found(stanza: &str) -> (u16, Value) {
    (
        404,
        json!({"messages": [{"type": "ERROR", "text": format!("Could not find object id={stanza}")}]}),
    )
}

fn decoded(segment: &str) -> String {
    percent_encoding::percent_decode_str(segment)
        .decode_utf8_lossy()
        .into_owned()
}

impl Stand {
    fn new() -> Self {
        Self::default()
    }

    /// Holds a stanza of *app*, as `entry[0]` of a read; `updated` and the
    /// ACL's defaults filled in when missing.
    fn hold(&self, mut entry: Value) -> &Self {
        let app = entry["acl"]["app"].as_str().unwrap().to_owned();
        let stanza = entry["name"].as_str().unwrap().to_owned();
        let acl = entry["acl"].as_object_mut().unwrap();
        acl.entry("owner").or_insert(json!("nobody"));
        acl.entry("sharing").or_insert(json!("app"));
        acl.entry("removable").or_insert(json!(true));
        acl.entry("perms")
            .or_insert(json!({"read": ["*"], "write": ["admin", "power"]}));
        if entry.get("updated").is_none() {
            entry["updated"] = json!("2026-12-16T09:00:00+00:00");
        }
        self.0.lock().unwrap().stanzas.insert((app, stanza), entry);
        self
    }

    fn save_search(&self, name: &str, app: &str, search: &str) -> &Self {
        self.0
            .lock()
            .unwrap()
            .saved
            .push((name.to_owned(), app.to_owned(), search.to_owned()));
        self
    }

    fn fail(&self, method: &'static str, path: &str, status: Option<u16>, land: bool) -> &Self {
        self.0.lock().unwrap().faults.push(Fault {
            method,
            path: path.to_owned(),
            status,
            body: json!({"messages": [{"type": "ERROR", "text": "refused by the stand-in"}]})
                .to_string(),
            land,
            refused: false,
        });
        self
    }

    /// The next call of `method` on `path` finds no connection.
    fn refuse(&self, method: &'static str, path: &str) -> &Self {
        self.fail(method, path, None, false);
        if let Some(fault) = self.0.lock().unwrap().faults.last_mut() {
            fault.refused = true;
        }
        self
    }

    /// Creates leave *owner* as the stanza's owner, as Splunk does with the
    /// token's user.
    fn create_as(&self, owner: &str) -> &Self {
        self.0.lock().unwrap().create_owner = Some(owner.to_owned());
        self
    }

    fn race_after_update(&self, stanza: &str) {
        self.0.lock().unwrap().race_after_update = Some(stanza.to_owned());
    }

    fn race_after_create(&self, stanza: &str) {
        self.0.lock().unwrap().race_after_create = Some(stanza.to_owned());
    }

    fn stanza(&self, app: &str, stanza: &str) -> Option<Value> {
        self.0
            .lock()
            .unwrap()
            .stanzas
            .get(&(app.to_owned(), stanza.to_owned()))
            .cloned()
    }

    fn seen(&self) -> Vec<Seen> {
        self.0.lock().unwrap().seen.clone()
    }

    fn lines(&self) -> Vec<String> {
        self.seen().iter().map(Seen::line).collect()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the stand-in tenant's routes, one match"
    )]
    fn answer(&self, request: &Request) -> Result<(u16, Value), TransportFailure> {
        let mut held = self.0.lock().unwrap();
        let url = request.url();
        let method = request.method().as_str().to_owned();
        let path = url.path().to_owned();
        let form: Option<BTreeMap<String, String>> = request
            .body()
            .map(|body| url::form_urlencoded::parse(body).into_owned().collect());
        held.seen.push(Seen {
            method: method.clone(),
            path: path.clone(),
            query: url.query_pairs().into_owned().collect(),
            content_type: request
                .headers()
                .get("content-type")
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned),
            body: form.clone(),
        });
        let fault = held
            .faults
            .iter()
            .position(|fault| fault.method == method && fault.path == path)
            .map(|at| held.faults.remove(at));
        if let Some(fault) = &fault
            && !fault.land
        {
            return fault.answer();
        }
        let parts: Vec<String> = path.split('/').skip(1).map(decoded).collect();
        let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
        let done = match (method.as_str(), parts.as_slice()) {
            ("GET", ["servicesNS", "-", "-", "saved", "searches"]) => {
                let entries: Vec<Value> = held
                    .saved
                    .iter()
                    .map(|(name, app, search)| {
                        json!({"name": name, "acl": {"app": app, "sharing": "app"},
                               "content": {"search": search}})
                    })
                    .collect();
                (200, json!({"entry": entries}))
            }
            ("GET", ["servicesNS", "-", "-", "configs", "conf-macros"]) => {
                let entries: Vec<Value> = held.stanzas.values().cloned().collect();
                (200, json!({"entry": entries}))
            }
            (
                "GET",
                [
                    "servicesNS",
                    "nobody",
                    app,
                    "configs",
                    "conf-macros",
                    stanza,
                ],
            ) => {
                let own = held
                    .stanzas
                    .get(&((*app).to_owned(), (*stanza).to_owned()))
                    .cloned();
                // A read in an app's namespace sees another app's global
                // stanza.
                let global = held
                    .stanzas
                    .iter()
                    .find(|((_, name), entry)| {
                        name == stanza && entry["acl"]["sharing"] == "global"
                    })
                    .map(|(_, entry)| entry.clone());
                match own.or(global) {
                    Some(entry) => (200, json!({"entry": [entry]})),
                    None => not_found(stanza),
                }
            }
            ("POST", ["servicesNS", "nobody", app, "configs", "conf-macros"]) => {
                let form = form.unwrap_or_default();
                let stanza = form["name"].clone();
                let key = ((*app).to_owned(), stanza.clone());
                if held.stanzas.contains_key(&key) {
                    (
                        409,
                        json!({"messages": [{"type": "ERROR", "text": "An object with name already exists"}]}),
                    )
                } else {
                    let updated = held.tick();
                    let mut content = json!({"disabled": false, "args": "", "iseval": "0",
                        "validation": "", "errormsg": "", "description": ""});
                    for (field, value) in &form {
                        if field != "name" {
                            content[field] = json!(value);
                        }
                    }
                    let owner = held.create_owner.clone().unwrap_or_else(|| "nobody".into());
                    let entry = json!({
                        "name": stanza, "updated": updated, "content": content,
                        "acl": {"app": app, "owner": owner, "sharing": "app", "removable": true,
                                "perms": {"read": ["*"], "write": ["admin", "power"]}},
                    });
                    let mut written = entry.clone();
                    if held.race_after_create.as_deref() == Some(stanza.as_str()) {
                        held.race_after_create = None;
                        written["content"]["definition"] = json!("index=console");
                    }
                    held.stanzas.insert(key, written);
                    (201, json!({"entry": [entry]}))
                }
            }
            (
                "POST",
                [
                    "servicesNS",
                    "nobody",
                    app,
                    "configs",
                    "conf-macros",
                    stanza,
                ],
            ) => {
                let key = ((*app).to_owned(), (*stanza).to_owned());
                let updated = held.tick();
                let race = held.race_after_update.as_deref() == Some(*stanza);
                match held.stanzas.get_mut(&key) {
                    None => not_found(stanza),
                    Some(entry) => {
                        for (field, value) in form.unwrap_or_default() {
                            entry["content"][field] = if field == "disabled" {
                                json!(value != "0")
                            } else {
                                json!(value)
                            };
                        }
                        entry["updated"] = json!(updated);
                        let answer = json!({"entry": [entry.clone()]});
                        if race {
                            entry["content"]["definition"] = json!("index=console");
                            entry["updated"] = json!("2026-12-17T11:00:00+00:00");
                        }
                        (200, answer)
                    }
                }
            }
            (
                "POST",
                [
                    "servicesNS",
                    "nobody",
                    app,
                    "configs",
                    "conf-macros",
                    stanza,
                    "acl",
                ],
            ) => {
                let key = ((*app).to_owned(), (*stanza).to_owned());
                let updated = held.tick();
                match held.stanzas.get_mut(&key) {
                    None => not_found(stanza),
                    Some(entry) => {
                        let form = form.unwrap_or_default();
                        entry["acl"]["owner"] = json!(form["owner"]);
                        entry["acl"]["sharing"] = json!(form["sharing"]);
                        entry["updated"] = json!(updated);
                        (200, json!({"entry": [entry.clone()]}))
                    }
                }
            }
            (
                "DELETE",
                [
                    "servicesNS",
                    "nobody",
                    app,
                    "configs",
                    "conf-macros",
                    stanza,
                ],
            ) => {
                let key = ((*app).to_owned(), (*stanza).to_owned());
                match held.stanzas.remove(&key) {
                    None => not_found(stanza),
                    Some(_) => (200, json!({"entry": []})),
                }
            }
            _ => (
                404,
                json!({"messages": [{"type": "ERROR", "text": "Not Found"}]}),
            ),
        };
        if race_landed(&held) {
            held.race_after_update = None;
        }
        match fault {
            Some(fault) => fault.answer(),
            None => Ok(done),
        }
    }
}

/// The race is one write: cleared once an update saw it.
fn race_landed(held: &Held) -> bool {
    held.race_after_update.as_ref().is_some_and(|stanza| {
        held.seen
            .last()
            .is_some_and(|seen| seen.method == "POST" && seen.path.ends_with(&encode(stanza)))
    })
}

fn encode(stanza: &str) -> String {
    url::form_urlencoded::byte_serialize(stanza.as_bytes()).collect()
}

impl Transport for Stand {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let answered = self.answer(&request);
        let url = request.url().clone();
        Box::pin(async move {
            let (status, body) = answered?;
            let mut headers = HeaderMap::new();
            headers.insert("retry-after", "0".parse().unwrap());
            headers.insert("content-type", "application/json".parse().unwrap());
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                headers,
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body.to_string().into_bytes()),
            ))
        })
    }
}

impl TransportFactory for Stand {
    fn make(&self, _spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, transport::SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

/// One installed stand-in at a time: the transport is the process's.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

/// *run* on the tenant `prod` (app `search`) served by *stand*.
fn on_tenant<T>(stand: &Stand, run: impl AsyncFnOnce(&Splunk, TenantContext<'_>) -> T) -> T {
    on_tenant_with(stand, &splunk::http_settings(Duration::from_secs(5)), run)
}

fn on_tenant_with<T>(
    stand: &Stand,
    http: &HttpSettings,
    run: impl AsyncFnOnce(&Splunk, TenantContext<'_>) -> T,
) -> T {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let _installed = transport::install(Arc::new(stand.clone()));
    let env = Environment::from_pairs([("SPLUNK_TOKEN", "t-prod")]);
    let setup: opentide_core::json::Object =
        toml::from_str("url = \"splunk.invalid\"\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n")
            .unwrap();
    let tenant = Tenant::from_setup(
        splunk::PLATFORM,
        "prod",
        &setup,
        &env,
        Resolve::Required,
        http,
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let connector = Splunk::new();
    block_on(run(&connector, cx)).unwrap()
}

fn apply(stand: &Stand, deploy: &MacroDeploy) -> MacroOutcome {
    on_tenant(stand, async |splunk, cx| {
        splunk.apply_macro(cx, deploy).await
    })
    .unwrap()
}

fn finish(stand: &Stand, finish: &MacroFinish) -> MacroOutcome {
    on_tenant(stand, async |splunk, cx| {
        splunk.finish_macro(cx, finish).await
    })
    .unwrap()
}

/// The spec's macro with arguments (`splunk-macro-args.*`).
fn args_macro() -> Macro {
    Macro::new(
        "search",
        "corp_process_by_user",
        "`corp_windows_process` user=\"$user$\" process_name=\"$process$\"",
    )
    .with_args(["user", "process"])
    .with_validation("len(\"$process$\") > 0", "process must not be empty")
    .with_description("Process creations by one user on the corporate Windows hosts.")
}

/// The spec's global macro (`splunk-macro-global.*`).
fn global_macro() -> Macro {
    Macro::new(
        "search",
        "corp_windows_process",
        "index=wineventlog sourcetype=\"XmlWinEventLog:Security\" EventCode=4688",
    )
    .with_description("Windows process creation events. Owner: detection engineering.")
    .with_sharing(Sharing::Global)
}

/// The read answer the spec gives for the macro with arguments.
fn args_entry() -> Value {
    fixture("splunk-macro-args.get.json")["entry"][0].clone()
}

fn recorded(identity: &Identity, sharing: Sharing, updated: Option<&str>) -> StateEntry {
    StateEntry::new(identity, sharing, updated.map(str::to_owned))
}

/// *seen* is the request of the golden *name*: method, path, query, content
/// type and form body as the same fields.
fn assert_golden(seen: &Seen, name: &str) {
    let golden = fixture(name);
    assert_eq!(seen.method, golden["method"], "{name}");
    assert_eq!(seen.path, golden["path"], "{name}");
    let query: BTreeMap<String, String> = serde_json::from_value(golden["query"].clone()).unwrap();
    assert_eq!(seen.query, query, "{name}");
    assert_eq!(
        seen.content_type.as_deref(),
        golden["content_type"].as_str(),
        "{name}"
    );
    let body: Option<BTreeMap<String, String>> =
        serde_json::from_value(golden["body"].clone()).unwrap();
    assert_eq!(seen.body, body, "{name}");
}

fn failure_code(outcome: &MacroOutcome) -> &'static str {
    outcome
        .failure
        .as_ref()
        .map(|failure| failure.code)
        .unwrap()
}

fn warning_codes(outcome: &MacroOutcome) -> Vec<&'static str> {
    outcome
        .warnings
        .iter()
        .map(|warning| warning.code)
        .collect()
}

const ARGS_PATH: &str = "/servicesNS/nobody/search/configs/conf-macros/corp_process_by_user%282%29";
const GLOBAL_PATH: &str = "/servicesNS/nobody/search/configs/conf-macros/corp_windows_process";
const COLLECTION: &str = "/servicesNS/nobody/search/configs/conf-macros";

fn get(path: &str) -> String {
    format!("GET {path}")
}

fn post(path: &str) -> String {
    format!("POST {path}")
}

// ---- create ----------------------------------------------------------------

#[test]
fn a_macro_with_arguments_is_created_after_a_preflight_and_recorded_from_its_read_back() {
    let stand = Stand::new();
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(
        stand.lines(),
        [get(ARGS_PATH), post(COLLECTION), get(ARGS_PATH)]
    );
    assert_golden(&stand.seen()[1], "splunk-macro-args.create.api.json");
    assert_eq!(stand.seen()[0].query["output_mode"], "json");
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(MacroAction::Create));
    let held = stand.stanza("search", "corp_process_by_user(2)").unwrap();
    assert_eq!(
        outcome.state,
        StateChange::Record(recorded(
            &args_macro().identity(),
            Sharing::App,
            held["updated"].as_str()
        ))
    );
    assert!(outcome.warnings.is_empty());
}

#[test]
fn a_global_macro_is_shared_after_its_create_with_the_perms_the_read_back_held() {
    let stand = Stand::new();
    let outcome = apply(&stand, &MacroDeploy::new(global_macro()));
    assert_eq!(
        stand.lines(),
        [
            get(GLOBAL_PATH),
            post(COLLECTION),
            get(GLOBAL_PATH),
            post(&format!("{GLOBAL_PATH}/acl")),
            get(GLOBAL_PATH),
        ]
    );
    let seen = stand.seen();
    assert_golden(&seen[1], "splunk-macro-global.create.api.json");
    assert_golden(&seen[3], "splunk-macro-global.acl.api.json");
    assert_eq!(outcome.action, Some(MacroAction::Create));
    // The ACL call moved `updated`: the last read's is the one recorded.
    let held = stand.stanza("search", "corp_windows_process").unwrap();
    assert_eq!(held["acl"]["sharing"], "global");
    assert_eq!(
        outcome.state,
        StateChange::Record(recorded(
            &global_macro().identity(),
            Sharing::Global,
            held["updated"].as_str()
        ))
    );
    assert_eq!(outcome.landed.len(), 2);
}

#[test]
fn another_apps_global_stanza_of_the_name_does_not_take_the_identity() {
    let stand = Stand::new();
    stand.hold(json!({
        "name": "corp_windows_process",
        "acl": {"app": "Splunk_SA_CIM", "sharing": "global"},
        "content": {"definition": "index=cim"},
    }));
    let outcome = apply(&stand, &MacroDeploy::new(global_macro()));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(MacroAction::Create));
    assert!(stand.stanza("search", "corp_windows_process").is_some());
}

#[test]
fn an_unrecorded_stanza_of_the_app_is_name_taken_and_nothing_is_written() {
    let stand = Stand::new();
    stand.hold(args_entry());
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::NAME_TAKEN);
    assert_eq!(stand.lines(), [get(ARGS_PATH)]);
    assert_eq!(outcome.state, StateChange::Keep);
    assert_eq!(outcome.action, None);
}

#[test]
fn a_409_to_the_create_is_name_taken() {
    let stand = Stand::new();
    stand.fail("POST", COLLECTION, Some(409), false);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::NAME_TAKEN);
    assert_eq!(outcome.failure.as_ref().unwrap().status, Some(409));
    assert_eq!(outcome.state, StateChange::Keep);
}

#[test]
fn a_400_to_the_create_fails_the_macro_with_splunks_message() {
    let stand = Stand::new();
    stand.fail("POST", COLLECTION, Some(400), false);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::FAILED);
    let message = &outcome.failure.as_ref().unwrap().message;
    assert!(message.contains("refused by the stand-in"), "{message}");
    assert!(message.contains("HTTP 400"), "{message}");
    assert_eq!(outcome.state, StateChange::Keep);
    assert!(outcome.landed.is_empty());
}

#[test]
fn a_create_refusal_sends_nothing() {
    let stand = Stand::new();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_create_refusal(Some((
            "deployment_state_ignored",
            "the state file is ignored".to_owned(),
        ))),
    );
    assert_eq!(failure_code(&outcome), "deployment_state_ignored");
    // The preflight read only.
    assert_eq!(stand.lines(), [get(ARGS_PATH)]);
}

#[test]
fn a_create_with_no_answer_that_landed_is_recorded_after_a_read() {
    let stand = Stand::new();
    stand.fail("POST", COLLECTION, None, true);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(MacroAction::Create));
    assert!(matches!(outcome.state, StateChange::Record(_)));
    // Sent once, never again.
    let posts = stand
        .lines()
        .iter()
        .filter(|line| line.starts_with("POST"))
        .count();
    assert_eq!(posts, 1);
}

#[test]
fn a_create_with_no_answer_that_landed_owned_by_the_tokens_user_is_the_create_then_shared() {
    // Splunk leaves the token's user as the owner of a create through
    // `servicesNS/nobody` (probed): the read after no answer takes the
    // content alone, and the sharing call then gives it to `nobody`.
    let stand = Stand::new();
    stand.create_as("admin");
    stand.fail("POST", COLLECTION, None, true);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(MacroAction::Create));
    assert_eq!(
        stand.lines(),
        [
            get(ARGS_PATH),
            post(COLLECTION),
            get(ARGS_PATH),
            get(ARGS_PATH),
            post(&format!("{ARGS_PATH}/acl")),
            get(ARGS_PATH),
        ]
    );
    let held = stand.stanza("search", "corp_process_by_user(2)").unwrap();
    assert_eq!(held["acl"]["owner"], "nobody");
    assert!(matches!(outcome.state, StateChange::Record(_)));
}

#[test]
fn a_create_with_no_answer_that_did_not_land_is_unconfirmed_and_not_resent() {
    let stand = Stand::new();
    stand.fail("POST", COLLECTION, None, false);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::UNCONFIRMED);
    assert_eq!(
        stand.lines(),
        [get(ARGS_PATH), post(COLLECTION), get(ARGS_PATH)]
    );
    assert_eq!(outcome.state, StateChange::Keep);
}

/// A create with no answer, then a read that shows the stanza with other
/// content (someone else's write): not taken for the create, and not resent.
#[test]
fn a_create_with_no_answer_whose_read_shows_other_content_is_unconfirmed() {
    let stand = Stand::new();
    stand.race_after_create("corp_process_by_user(2)");
    stand.fail("POST", COLLECTION, None, true);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::UNCONFIRMED);
    let message = &outcome.failure.as_ref().unwrap().message;
    assert!(
        message.contains("the tenant holds the stanza with other content"),
        "{message}"
    );
    assert_eq!(
        stand.lines(),
        [get(ARGS_PATH), post(COLLECTION), get(ARGS_PATH)]
    );
    assert_eq!(outcome.state, StateChange::Keep);
}

#[test]
fn a_server_error_to_the_create_is_read_once_then_unconfirmed() {
    let stand = Stand::new();
    stand.fail("POST", COLLECTION, Some(500), false);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::UNCONFIRMED);
    let posts = stand
        .lines()
        .iter()
        .filter(|line| line.starts_with("POST"))
        .count();
    assert_eq!(posts, 1);
}

#[test]
fn a_server_error_to_a_create_that_landed_is_the_create() {
    let stand = Stand::new();
    stand.fail("POST", COLLECTION, Some(503), true);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(MacroAction::Create));
}

// ---- update ----------------------------------------------------------------

#[test]
fn a_recorded_macro_the_tenant_holds_as_sent_is_unchanged_and_nothing_is_written() {
    let stand = Stand::new();
    stand.hold(args_entry());
    let identity = args_macro().identity();
    let bound = recorded(&identity, Sharing::App, Some("2026-12-16T14:02:11+00:00"));
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(bound)),
    );
    assert_eq!(stand.lines(), [get(ARGS_PATH)]);
    assert_eq!(outcome.action, Some(MacroAction::Unchanged));
    assert_eq!(outcome.state, StateChange::Keep);
    assert!(outcome.warnings.is_empty());
}

#[test]
fn an_unchanged_macro_written_since_records_its_updated() {
    let stand = Stand::new();
    stand.hold(args_entry());
    let identity = args_macro().identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            None,
        ))),
    );
    assert_eq!(outcome.action, Some(MacroAction::Unchanged));
    assert_eq!(
        outcome.state,
        StateChange::Record(recorded(
            &identity,
            Sharing::App,
            Some("2026-12-16T14:02:11+00:00")
        ))
    );
}

/// The tenant's copy of the args macro before the file's change.
fn older_args_entry() -> Value {
    let mut entry = args_entry();
    entry["content"]["definition"] = json!("`corp_windows_process` user=\"$user$\"");
    entry
}

#[test]
fn a_changed_entry_is_updated_with_every_field_and_read_back() {
    let stand = Stand::new();
    stand.hold(older_args_entry());
    let identity = args_macro().identity();
    let bound = recorded(&identity, Sharing::App, Some("2026-12-16T14:02:11+00:00"));
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(bound)),
    );
    assert_eq!(
        stand.lines(),
        [get(ARGS_PATH), post(ARGS_PATH), get(ARGS_PATH)]
    );
    assert_golden(&stand.seen()[1], "splunk-macro-args.update.api.json");
    assert_eq!(outcome.failure, None);
    assert!(outcome.warnings.is_empty(), "{:?}", outcome.warnings);
    assert_eq!(outcome.action, Some(MacroAction::Update));
    let held = stand.stanza("search", "corp_process_by_user(2)").unwrap();
    assert_eq!(
        outcome.state,
        StateChange::Record(recorded(&identity, Sharing::App, held["updated"].as_str()))
    );
}

#[test]
fn a_stanza_written_since_the_last_deploy_is_changed_and_overwritten() {
    let stand = Stand::new();
    stand.hold(older_args_entry());
    let identity = args_macro().identity();
    let bound = recorded(&identity, Sharing::App, Some("2026-12-01T00:00:00+00:00"));
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(bound)),
    );
    assert_eq!(warning_codes(&outcome), [macros::CHANGED]);
    assert!(outcome.warnings[0].message.contains("definition"));
    assert_eq!(outcome.action, Some(MacroAction::Update));
    assert_eq!(outcome.failure, None);
}

#[test]
fn an_adopted_macro_with_no_updated_is_updated_without_a_warning() {
    let stand = Stand::new();
    stand.hold(older_args_entry());
    let identity = args_macro().identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            None,
        ))),
    );
    assert!(outcome.warnings.is_empty());
    assert_eq!(outcome.action, Some(MacroAction::Update));
}

#[test]
fn a_disabled_stanza_is_enabled_by_its_update() {
    let stand = Stand::new();
    let mut entry = args_entry();
    entry["content"]["disabled"] = json!("1");
    stand.hold(entry);
    let identity = args_macro().identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            Some("2026-12-16T14:02:11+00:00"),
        ))),
    );
    let update = &stand.seen()[1];
    assert_eq!(update.body.as_ref().unwrap()["disabled"], "0");
    assert_eq!(outcome.action, Some(MacroAction::Update));
    assert_eq!(outcome.failure, None);
}

#[test]
fn a_sharing_change_is_the_update_then_the_acl_call() {
    let stand = Stand::new();
    let mut entry = args_entry();
    entry["acl"]["perms"] = json!({"read": ["*"], "write": ["admin"]});
    stand.hold(entry);
    let wanted = args_macro().with_sharing(Sharing::Global);
    let identity = wanted.identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(wanted).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            Some("2026-12-16T14:02:11+00:00"),
        ))),
    );
    assert_eq!(
        stand.lines(),
        [
            get(ARGS_PATH),
            post(ARGS_PATH),
            post(&format!("{ARGS_PATH}/acl")),
            get(ARGS_PATH),
        ]
    );
    let acl = stand.seen()[2].body.clone().unwrap();
    assert_eq!(acl["sharing"], "global");
    assert_eq!(acl["owner"], "nobody");
    assert_eq!(acl["perms.write"], "admin");
    assert_eq!(outcome.failure, None);
    match outcome.state {
        StateChange::Record(entry) => assert_eq!(entry.sharing, "global"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_write_right_after_the_update_is_overwritten_and_the_state_kept() {
    let stand = Stand::new();
    stand.hold(older_args_entry());
    stand.race_after_update("corp_process_by_user(2)");
    let identity = args_macro().identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            Some("2026-12-16T14:02:11+00:00"),
        ))),
    );
    assert_eq!(failure_code(&outcome), macros::OVERWRITTEN);
    assert!(
        outcome
            .failure
            .as_ref()
            .unwrap()
            .message
            .contains("definition")
    );
    assert_eq!(outcome.state, StateChange::Keep);
    assert_eq!(outcome.action, None);
    assert_eq!(outcome.landed.len(), 1);
}

#[test]
fn a_refused_update_fails_the_macro() {
    let stand = Stand::new();
    stand.hold(older_args_entry());
    stand.fail("POST", ARGS_PATH, Some(400), false);
    let identity = args_macro().identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            Some("2026-12-16T14:02:11+00:00"),
        ))),
    );
    assert_eq!(failure_code(&outcome), macros::FAILED);
    assert_eq!(outcome.state, StateChange::Keep);
}

#[test]
fn a_recorded_macro_the_tenant_lost_is_recreated() {
    let stand = Stand::new();
    let identity = args_macro().identity();
    let outcome = apply(
        &stand,
        &MacroDeploy::new(args_macro()).with_recorded(Some(recorded(
            &identity,
            Sharing::App,
            Some("2026-12-16T14:02:11+00:00"),
        ))),
    );
    assert_eq!(warning_codes(&outcome), [macros::RECREATED]);
    assert_eq!(outcome.action, Some(MacroAction::Create));
    assert_eq!(
        stand.lines(),
        [get(ARGS_PATH), post(COLLECTION), get(ARGS_PATH)]
    );
}

/// A create that never left has nothing to read back: it is the tenant's
/// failure, not an unconfirmed write. Sent once, so no resend is waited for.
#[test]
fn a_create_that_never_left_is_the_tenants_failure() {
    let stand = Stand::new();
    stand.refuse("POST", COLLECTION);
    let once = HttpSettings {
        retry: RetryPolicy::none(),
        ..splunk::http_settings(Duration::from_secs(5))
    };
    let result = on_tenant_with(&stand, &once, async |splunk, cx| {
        splunk
            .apply_macro(cx, &MacroDeploy::new(args_macro()))
            .await
    });
    assert!(
        matches!(result, Err(ConnectorError::Unreachable { .. })),
        "{result:?}"
    );
    assert_eq!(stand.lines(), [get(ARGS_PATH), post(COLLECTION)]);
}

#[test]
fn a_refused_token_is_the_tenants_failure() {
    let stand = Stand::new();
    stand.fail("GET", ARGS_PATH, Some(401), false);
    let result = on_tenant(&stand, async |splunk, cx| {
        splunk
            .apply_macro(cx, &MacroDeploy::new(args_macro()))
            .await
    });
    assert!(
        matches!(result, Err(ConnectorError::Authentication { .. })),
        "{result:?}"
    );
}

#[test]
fn a_route_404_is_no_missing_stanza() {
    let stand = Stand::new();
    stand.fail("GET", ARGS_PATH, Some(404), false);
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert_eq!(failure_code(&outcome), macros::FAILED);
    assert_eq!(stand.lines(), [get(ARGS_PATH)]);
}

// ---- finish: retirable and retire -----------------------------------------

fn global_recorded() -> StateEntry {
    recorded(
        &global_macro().identity(),
        Sharing::Global,
        Some("2026-12-16T14:02:09+00:00"),
    )
}

fn hold_global(stand: &Stand, removable: bool) {
    stand.hold(json!({
        "name": "corp_windows_process",
        "acl": {"app": "search", "sharing": "global", "removable": removable},
        "content": {"definition": "index=wineventlog"},
    }));
}

#[test]
fn a_macro_that_left_the_file_is_retirable_and_nothing_is_sent() {
    let stand = Stand::new();
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_callers(vec!["rule 'Lateral' ".into()]),
    );
    assert_eq!(warning_codes(&outcome), [macros::RETIRABLE]);
    assert!(outcome.warnings[0].message.contains("rule 'Lateral'"));
    assert_eq!(outcome.action, Some(MacroAction::Retirable));
    assert_eq!(outcome.state, StateChange::Keep);
    assert!(stand.lines().is_empty());
}

#[test]
fn a_retire_after_a_failed_saved_search_is_skipped() {
    let stand = Stand::new();
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded())
            .with_retire(Some(Retire::new(true).with_run_failed(true))),
    );
    assert_eq!(warning_codes(&outcome), [macros::RETIRE_SKIPPED]);
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, StateChange::Keep);
    assert!(stand.lines().is_empty());
}

#[test]
fn a_retire_without_a_snapshot_is_unverified() {
    let stand = Stand::new();
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(false))),
    );
    assert_eq!(failure_code(&outcome), macros::UNVERIFIED);
    assert!(stand.lines().is_empty());
}

#[test]
fn a_shipped_stanza_is_managed_and_not_deleted() {
    let stand = Stand::new();
    hold_global(&stand, false);
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::MANAGED);
    // Splunk refuses the delete (probed on 10.6 with ESCU: `400` `cannot be
    // deleted in config=macros`); it does not revert to the app's default.
    let message = &outcome.failure.as_ref().unwrap().message;
    assert!(message.contains("Splunk refuses to delete it"), "{message}");
    assert!(!message.contains("revert"), "{message}");
    assert_eq!(stand.lines(), [get(GLOBAL_PATH)]);
    assert!(stand.stanza("search", "corp_windows_process").is_some());
}

#[test]
fn a_macro_the_run_knows_a_caller_of_is_in_use() {
    let stand = Stand::new();
    hold_global(&stand, true);
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded())
            .with_callers(vec!["rule 'Lateral'".into()])
            .with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::IN_USE);
    assert!(
        outcome
            .failure
            .as_ref()
            .unwrap()
            .message
            .contains("Lateral")
    );
    assert!(stand.stanza("search", "corp_windows_process").is_some());
    assert!(!stand.lines().iter().any(|line| line.starts_with("DELETE")));
}

#[test]
fn a_saved_search_that_calls_the_macro_live_keeps_it() {
    let stand = Stand::new();
    hold_global(&stand, true);
    stand.save_search(
        "Analyst search",
        "SplunkEnterpriseSecuritySuite",
        "`corp_windows_process` | stats count",
    );
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::IN_USE);
    let message = &outcome.failure.as_ref().unwrap().message;
    assert!(
        message.contains("saved search 'Analyst search'"),
        "{message}"
    );
    let listing = &stand.seen()[1];
    assert_eq!(listing.path, "/servicesNS/-/-/saved/searches");
    assert_eq!(listing.query["search"], "corp_windows_process");
    assert_eq!(listing.query["count"], "0");
}

#[test]
fn another_macro_that_calls_it_keeps_it() {
    let stand = Stand::new();
    hold_global(&stand, true);
    stand.hold(json!({
        "name": "corp_wrapper(1)",
        "acl": {"app": "corp_soc", "sharing": "app"},
        "content": {"definition": "`corp_windows_process` host=$h$", "args": "h"},
    }));
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::IN_USE);
    assert!(
        outcome
            .failure
            .as_ref()
            .unwrap()
            .message
            .contains("macro 'corp_wrapper(1)' (app corp_soc)")
    );
}

/// A macro the file, the snapshot and the tenant all hold calls it: the
/// message lists it once, as the first source names it (#4032).
#[test]
fn a_caller_found_by_the_file_the_snapshot_and_the_tenant_is_listed_once() {
    let stand = Stand::new();
    hold_global(&stand, true);
    stand.hold(json!({
        "name": "corp_hosts(1)",
        "acl": {"app": "search", "sharing": "global"},
        "content": {"definition": "`corp_windows_process` site=$site$", "args": "site"},
    }));
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded())
            .with_callers(vec![
                "macro 'corp_hosts(1)' (app search) of splunk.toml".into(),
                "macro 'corp_hosts(1)' (app search, snapshot)".into(),
                "rule 0001 (Probe)".into(),
            ])
            .with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::IN_USE);
    let message = &outcome.failure.as_ref().unwrap().message;
    assert_eq!(message.matches("corp_hosts(1)").count(), 1, "{message}");
    assert!(
        message.ends_with(
            "is still called by macro 'corp_hosts(1)' (app search) of splunk.toml, rule 0001 (Probe); it is not deleted"
        ),
        "{message}"
    );
}

#[test]
fn a_caller_that_cannot_see_the_macro_or_calls_another_arity_does_not_keep_it() {
    let stand = Stand::new();
    stand.hold(json!({
        "name": "corp_local",
        "acl": {"app": "search", "sharing": "app"},
        "content": {"definition": "index=x"},
    }));
    // Another app cannot see an app-shared macro; a quoted call is no call;
    // `corp_local(1)` is another macro.
    stand.save_search("Elsewhere", "other_app", "`corp_local` | stats count");
    stand.save_search("Quoted", "search", "index=x msg=\"`corp_local`\"");
    stand.save_search("Arity", "search", "`corp_local(1)`");
    let identity = Identity::new("search", "corp_local", 0);
    let outcome = finish(
        &stand,
        &MacroFinish::new(recorded(&identity, Sharing::App, None))
            .with_retire(Some(Retire::new(true))),
    );
    assert_eq!(outcome.failure, None, "{:?}", outcome.failure);
    assert_eq!(outcome.action, Some(MacroAction::Retire));
    assert!(stand.stanza("search", "corp_local").is_none());
}

#[test]
fn a_retire_reads_the_callers_live_then_deletes_and_forgets() {
    let stand = Stand::new();
    hold_global(&stand, true);
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(outcome.failure, None);
    let lines = stand.lines();
    assert_eq!(
        lines,
        [
            get(GLOBAL_PATH),
            get("/servicesNS/-/-/saved/searches"),
            get("/servicesNS/-/-/configs/conf-macros"),
            format!("DELETE {GLOBAL_PATH}"),
        ]
    );
    assert_golden(&stand.seen()[3], "splunk-macro-global.delete.api.json");
    assert_eq!(outcome.action, Some(MacroAction::Retire));
    assert_eq!(outcome.state, StateChange::Forget);
    assert!(stand.stanza("search", "corp_windows_process").is_none());
}

#[test]
fn a_macro_already_gone_is_retired_without_a_delete() {
    let stand = Stand::new();
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, StateChange::Forget);
    assert_eq!(stand.lines(), [get(GLOBAL_PATH)]);
}

#[test]
fn a_read_without_the_stanza_that_is_not_splunks_not_found_keeps_the_macro() {
    let stand = Stand::new();
    hold_global(&stand, true);
    stand.0.lock().unwrap().faults.push(Fault {
        method: "GET",
        path: GLOBAL_PATH.to_owned(),
        status: Some(200),
        body: json!({"entry": []}).to_string(),
        land: false,
        refused: false,
    });
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::FAILED);
    assert_eq!(outcome.state, StateChange::Keep);
    assert_eq!(stand.lines(), [get(GLOBAL_PATH)]);
    assert!(stand.stanza("search", "corp_windows_process").is_some());
}

#[test]
fn a_delete_answered_with_splunks_not_found_succeeds() {
    let stand = Stand::new();
    hold_global(&stand, true);
    stand.0.lock().unwrap().faults.push(Fault {
        method: "DELETE",
        path: GLOBAL_PATH.to_owned(),
        status: Some(404),
        body: json!({"messages": [{"type": "ERROR", "text": "Could not find object id=corp_windows_process"}]})
            .to_string(),
        land: false,
        refused: false,
    });
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.state, StateChange::Forget);
}

#[test]
fn a_refused_delete_fails_the_macro_and_keeps_its_state() {
    let stand = Stand::new();
    hold_global(&stand, true);
    stand.fail("DELETE", GLOBAL_PATH, Some(403), false);
    let outcome = finish(
        &stand,
        &MacroFinish::new(global_recorded()).with_retire(Some(Retire::new(true))),
    );
    assert_eq!(failure_code(&outcome), macros::FAILED);
    assert_eq!(outcome.state, StateChange::Keep);
}

// ---- reads ----------------------------------------------------------------

#[test]
fn the_listing_reads_every_apps_stanza_with_its_acl() {
    let stand = Stand::new();
    stand.hold(args_entry());
    hold_global(&stand, false);
    let listed = on_tenant(&stand, async |splunk, cx| splunk.list_macros(cx).await).unwrap();
    assert_eq!(listed.len(), 2);
    let args = listed
        .iter()
        .find(|held| held.stanza == "corp_process_by_user(2)")
        .unwrap();
    assert_eq!(
        (args.name.as_str(), args.arity),
        ("corp_process_by_user", 2)
    );
    assert_eq!(args.args, ["user", "process"]);
    assert_eq!(
        args.perms_write.as_deref(),
        Some(&["admin".to_owned(), "power".to_owned()][..])
    );
    assert!(macros::unchanged(&args_macro(), args));
    let shipped = listed
        .iter()
        .find(|held| held.stanza == "corp_windows_process")
        .unwrap();
    assert!(!shipped.removable);
    let seen = &stand.seen()[0];
    assert_eq!(seen.path, "/servicesNS/-/-/configs/conf-macros");
    assert_eq!(seen.query["count"], "0");
    assert_eq!(seen.query["output_mode"], "json");
}

#[test]
fn a_read_answers_the_identity_or_nothing() {
    let stand = Stand::new();
    stand.hold(args_entry());
    let (found, absent) = on_tenant(&stand, async |splunk, cx| {
        let found = splunk.read_macro(cx, &args_macro().identity()).await?;
        let absent = splunk
            .read_macro(cx, &Identity::new("search", "corp_process_by_user", 1))
            .await?;
        Ok::<_, ConnectorError>((found, absent))
    })
    .unwrap();
    assert_eq!(
        found.unwrap().updated.as_deref(),
        Some("2026-12-16T14:02:11+00:00")
    );
    assert!(absent.is_none());
}

/// The kind `splunk_search_macro` of drift reads one stanza by `GET` and
/// answers one finding, keyed by the macro's identity.
#[test]
fn the_macro_kind_audits_one_finding_by_a_read_only_get() {
    use opentide_connectors::connector::{AuditFailure, AuditState, KindAuditor};
    use opentide_connectors::splunk::kinds::{self, SEARCH_MACRO};
    let audit = |stand: &Stand, wanted: &Macro| {
        let request = kinds::macro_request(wanted);
        on_tenant(stand, async |splunk, cx| {
            KindAuditor::audit_kind(splunk, cx, &request).await
        })
        .unwrap()
    };
    let stand = Stand::new();
    stand.hold(args_entry());
    let found = audit(&stand, &args_macro());
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].audit.state, AuditState::InSync);
    assert_eq!(found[0].key, kinds::macro_key(&args_macro().identity()));
    assert_eq!(
        stand.lines(),
        ["GET /servicesNS/nobody/search/configs/conf-macros/corp_process_by_user%282%29"]
    );
    // A definition edited on the tenant is drift, with the field named.
    let edited = Macro::new("search", "corp_process_by_user", "index=other")
        .with_args(["user", "process"])
        .with_validation("len(\"$process$\") > 0", "process must not be empty")
        .with_description("Process creations by one user on the corporate Windows hosts.");
    let found = audit(&stand, &edited);
    assert_eq!(found[0].audit.state, AuditState::Drifted);
    assert_eq!(found[0].audit.differences[0].path, "definition");
    // A stanza the tenant does not hold is missing.
    let found = audit(&Stand::new(), &args_macro());
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].audit.state, AuditState::Missing);
    // Another kind is no macro.
    let mut other = kinds::macro_request(&args_macro());
    other.kind = "splunk_other";
    assert_ne!(other.kind, SEARCH_MACRO);
    let refused = on_tenant(&stand, async |splunk, cx| {
        KindAuditor::audit_kind(splunk, cx, &other).await
    })
    .unwrap_err();
    assert_eq!(refused.class, AuditFailure::Unreadable);
}

#[test]
fn the_live_callers_are_named() {
    let stand = Stand::new();
    stand.save_search("One", "search", "`corp_local` | head 1");
    let callers = on_tenant(&stand, async |splunk, cx| {
        splunk
            .macro_callers(cx, &Identity::new("search", "corp_local", 0), "app")
            .await
    })
    .unwrap();
    assert_eq!(callers, ["saved search 'One' (app search)"]);
}

#[test]
fn the_macro_itself_is_not_its_own_caller_but_another_that_calls_it_is() {
    let stand = Stand::new();
    // A definition that names itself: still not a caller of itself.
    stand.hold(json!({
        "name": "corp_local",
        "acl": {"app": "search", "sharing": "app"},
        "content": {"definition": "`corp_local` | head 1"},
    }));
    stand.hold(json!({
        "name": "corp_other",
        "acl": {"app": "search", "sharing": "app"},
        "content": {"definition": "`corp_local` | head 2"},
    }));
    let callers = on_tenant(&stand, async |splunk, cx| {
        splunk
            .macro_callers(cx, &Identity::new("search", "corp_local", 0), "app")
            .await
    })
    .unwrap();
    assert_eq!(callers, ["macro 'corp_other' (app search)"]);
}

/// A macro of another app cannot see an app-shared macro, and a macro of
/// its own app that does not call it is no caller: neither is named.
#[test]
fn a_macro_that_cannot_see_it_or_does_not_call_it_is_no_caller() {
    let stand = Stand::new();
    stand.hold(json!({
        "name": "corp_elsewhere",
        "acl": {"app": "other_app", "sharing": "app"},
        "content": {"definition": "`corp_local` | head 1"},
    }));
    stand.hold(json!({
        "name": "corp_unrelated",
        "acl": {"app": "search", "sharing": "app"},
        "content": {"definition": "index=x | head 2"},
    }));
    let callers = on_tenant(&stand, async |splunk, cx| {
        splunk
            .macro_callers(cx, &Identity::new("search", "corp_local", 0), "app")
            .await
    })
    .unwrap();
    assert!(callers.is_empty(), "{callers:?}");
}

#[test]
fn a_macro_error_displays_its_message() {
    let error = macros::MacroError {
        code: "x",
        status: Some(409),
        message: "the macro is held elsewhere".to_owned(),
    };
    assert_eq!(error.to_string(), "the macro is held elsewhere");
}

// ---- the state file --------------------------------------------------------

#[test]
fn the_specs_valid_state_files_read_and_write_back_byte_for_byte() {
    for tenant in ["splunk-prod", "splunk-es"] {
        let path = format!("{FIXTURES}/state/valid/{tenant}.json");
        let bytes = std::fs::read(&path).unwrap();
        let state = macros::parse_state(&bytes, tenant, Path::new(&path)).unwrap();
        assert_eq!(state.tenant, tenant);
        assert_eq!(
            macros::state_text(&state).unwrap().as_bytes(),
            bytes.as_slice(),
            "{tenant}"
        );
    }
}

#[test]
fn the_specs_invalid_state_files_are_refused() {
    for (file, says) in [
        ("duplicate-key", "twice"),
        ("empty", "no entries"),
        ("name-with-arity", "no macro name"),
        ("owner-admin", "owner"),
        ("sharing-user", "sharing"),
        ("tenant-mismatch", "file name"),
        ("unsorted", "not sorted"),
    ] {
        let path = format!("{FIXTURES}/state/invalid/{file}.json");
        let bytes = std::fs::read(&path).unwrap();
        let error = macros::parse_state(&bytes, file, Path::new(&path)).unwrap_err();
        assert_eq!(error.code, "deployment_state_shape", "{file}");
        assert!(error.message.contains(says), "{file}: {}", error.message);
    }
}

#[test]
fn a_recorded_outcome_puts_a_sorted_state() {
    let stand = Stand::new();
    let outcome = apply(&stand, &MacroDeploy::new(global_macro()));
    let mut state = macros::MacroState::empty("prod");
    state.put(recorded(&args_macro().identity(), Sharing::App, None));
    let StateChange::Record(entry) = outcome.state else {
        panic!("{:?}", outcome.state)
    };
    state.put(entry);
    let names: Vec<_> = state
        .entries
        .iter()
        .map(|entry| entry.name.as_str())
        .collect();
    assert_eq!(names, ["corp_process_by_user", "corp_windows_process"]);
    let text = macros::state_text(&state).unwrap();
    assert!(text.ends_with("}\n"));
    assert!(text.contains("\"schema\": \"splunk.macros.state::1.0\""));
}

/// splunk-macros 1.2, "Outcomes": a staging run's read of an unrecorded
/// identity that fails writes nothing, as `splunk_macro_lookup_failed`; any
/// other run keeps the read's own code.
#[test]
fn a_staging_read_that_fails_is_lookup_failed_and_never_a_create() {
    for staging in [true, false] {
        let stand = Stand::new();
        stand.fail("GET", ARGS_PATH, Some(400), false);
        let deploy = MacroDeploy::new(args_macro()).with_staging(staging);
        let outcome = apply(&stand, &deploy);
        assert_eq!(
            failure_code(&outcome) == macros::LOOKUP_FAILED,
            staging,
            "{outcome:?}"
        );
        assert_eq!(stand.lines(), [get(ARGS_PATH)], "{staging}");
        assert_eq!(outcome.state, StateChange::Keep);
        assert!(stand.stanza("search", "corp_process_by_user(2)").is_none());
    }
}

/// A staging run's `splunk_macro_name_taken` names the tenant and says what
/// to do (splunk-macros 1.2, "A fork, or a run that cannot publish the
/// record"); another run's does not.
#[test]
fn a_staging_name_taken_names_the_tenant_and_says_what_to_do() {
    let stand = Stand::new();
    stand.hold(args_entry());
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()).with_staging(true));
    assert_eq!(failure_code(&outcome), macros::NAME_TAKEN);
    let message = &outcome.failure.as_ref().unwrap().message;
    for words in [
        "tenant 'prod'",
        "the macro 'corp_process_by_user(2)' in app search",
        "earlier run of this change",
        "Rerun from a branch of the repository",
        "delete the macro 'corp_process_by_user(2)' in app search on the staging tenant",
    ] {
        assert!(message.contains(words), "{words:?} not in {message}");
    }
    let outcome = apply(&stand, &MacroDeploy::new(args_macro()));
    assert!(!outcome.failure.unwrap().message.contains("Rerun"));
}

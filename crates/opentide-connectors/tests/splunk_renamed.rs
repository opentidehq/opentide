//! A renamed Splunk rule's old saved search (#1657): once the rule is
//! written under its name now, the saved searches of the tenant's app whose
//! description names the rule (its last line, `opentide rule <uuid>`) under
//! another name are deleted. Served
//! by an in-memory Splunk installed as the run's transport, so each test
//! scripts the saved searches the tenant holds and the calls it refuses. A
//! test binary of its own: the transport is the process's while installed.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_compile::json::{Json, Object};
use opentide_compile::splunk as splunk_rule;
use opentide_connectors::connector::{
    Audit, AuditRequest, AuditState, Auditor, BoxFuture, DeployRequest, Deployer, Expect,
    Operation, RenameCleanup, TenantContext,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::runtime::block_on;
use opentide_connectors::splunk::{
    self, RENAMED_CLEANUP_FAILED, RENAMED_DELETED, SAVED_SEARCH_KEPT, Splunk,
};
use opentide_connectors::transport::{
    self, HeaderMap, Method, Request, Response, StatusCode, Transport, TransportFactory,
    TransportFailure, TransportSpec,
};
use opentide_connectors::{Environment, HttpClient, Tenant};
use tokio_util::sync::CancellationToken;

const SAVED: &str = "/servicesNS/nobody/search/saved/searches";

/// The tenant's saved searches (name, description), the app and owner of
/// those not the `search` app's `nobody` (name, (app, owner)), the calls it
/// saw, and the (method, name) it refuses with a 500.
#[derive(Debug, Default)]
struct State {
    saved: BTreeMap<String, String>,
    /// The settings an update wrote to a saved search, besides its
    /// description, as the lookup answers them (#1711).
    settings: BTreeMap<String, BTreeMap<String, String>>,
    acl: BTreeMap<String, (String, String)>,
    seen: Vec<String>,
    refuse: Vec<(Method, String)>,
    /// A create is accepted with a body that does not read, and every read of
    /// the saved search after it is refused (#4646).
    blind_create: bool,
    /// The (method, name) it answers with a status of its own (`403`, ...).
    answers: Vec<(Method, String, u16)>,
    /// A route that is not found (a wrong app): every call answers `404
    /// Action forbidden.`, as Splunk does for an app it does not have.
    route_404: bool,
    /// How `authentication/current-context` answers (#1727).
    context: Context,
    /// The answers for the tokens named here, in place of `context`.
    by_token: BTreeMap<String, Context>,
}

impl State {
    /// The answer a test scripted for this call, if it did: a route that is
    /// not found, or a status of its own.
    fn scripted(&self, method: &Method, name: &str) -> Option<(u16, Vec<u8>)> {
        if self.route_404 {
            return Some((404, message("Action forbidden.")));
        }
        self.answers
            .iter()
            .find(|(answered, answered_name, _)| answered == method && answered_name == name)
            .map(|(_, _, status)| (*status, message("refused")))
    }
}

/// How `authentication/current-context` answers a request.
#[derive(Debug, Clone, Default)]
enum Context {
    /// A 500 (the default).
    #[default]
    Refused,
    /// The user the token signs in as.
    User(String),
    /// A 200 whose `entry` is empty.
    NoEntry,
    /// A 200 whose `username` is empty.
    EmptyUsername,
    /// An HTML page, as a gateway answers.
    Html,
    /// No answer at all: the connection fails.
    Unreachable,
}

impl Context {
    /// The status and body of the answer.
    fn answer(&self) -> (u16, Vec<u8>) {
        let user = |user: &str| {
            format!(
                "{{\"entry\":[{{\"name\":\"current-context\",\"content\":\
                 {{\"username\":\"{user}\",\"roles\":[\"admin\"]}}}}]}}"
            )
            .into_bytes()
        };
        match self {
            Context::User(name) => (200, user(name)),
            Context::EmptyUsername => (200, user("")),
            Context::NoEntry => (200, b"{\"entry\":[]}".to_vec()),
            Context::Html => (200, b"<html><title>Sign in</title></html>".to_vec()),
            Context::Refused | Context::Unreachable => (500, b"{\"messages\":[]}".to_vec()),
        }
    }
}

#[derive(Debug, Clone, Default)]
struct FakeSplunk(Arc<Mutex<State>>);

/// A saved search as the feed shows it: name, description, (app, owner)
/// and the other settings written to it.
type Shown<'a> = (
    &'a String,
    &'a String,
    (&'a str, &'a str),
    &'a BTreeMap<String, String>,
);

/// No settings written.
static NO_SETTINGS: BTreeMap<String, String> = BTreeMap::new();

/// An error body as Splunk answers it.
fn message(text: &str) -> Vec<u8> {
    format!("<response><messages><msg type=\"ERROR\">{text}</msg></messages></response>")
        .into_bytes()
}

/// What Splunk answers for a saved search it does not hold (recorded on
/// Splunk Enterprise 10.6.1.1).
fn not_found(name: &str) -> Vec<u8> {
    message(&format!("Could not find object id={}", escaped(name)))
}

fn escaped(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;")
}

/// An Atom feed of *entries*, each with its ACL as Splunk answers it.
fn feed(entries: &[Shown<'_>]) -> Vec<u8> {
    let mut text = String::new();
    for (name, description, (app, owner), settings) in entries {
        let path = format!("{SAVED}/{}", urlencoding(name));
        let mut others = String::new();
        for (key, value) in *settings {
            others.push_str(&format!("<s:key name=\"{key}\">{}</s:key>", escaped(value)));
        }
        text.push_str(&format!(
            "<entry><title>{name}</title><link href=\"{path}\" rel=\"alternate\"/>\
             <content type=\"text/xml\"><s:dict><s:key name=\"description\">{}</s:key>{others}\
             <s:key name=\"eai:acl\"><s:dict><s:key name=\"app\">{app}</s:key>\
             <s:key name=\"owner\">{owner}</s:key>\
             </s:dict></s:key></s:dict></content></entry>",
            escaped(description)
        ));
    }
    let entries = text;
    format!(
        "<feed xmlns=\"http://www.w3.org/2005/Atom\" \
         xmlns:s=\"http://dev.splunk.com/ns/rest\">{entries}</feed>"
    )
    .into_bytes()
}

fn urlencoding(name: &str) -> String {
    url::form_urlencoded::byte_serialize(name.as_bytes())
        .collect::<String>()
        .replace('+', "%20")
}

impl State {
    /// The saved search *name*'s feed entry: its description and ACL.
    fn entry<'a>(&'a self, name: &'a String) -> Option<Shown<'a>> {
        let description = self.saved.get(name)?;
        let acl = self
            .acl
            .get(name)
            .map_or(("search", "nobody"), |(app, owner)| {
                (app.as_str(), owner.as_str())
            });
        let settings = self.settings.get(name).unwrap_or(&NO_SETTINGS);
        Some((name, description, acl, settings))
    }
}

impl FakeSplunk {
    /// How the lookup of the user answers *request*, when it is that
    /// request: by the request's token, else the default.
    fn lookup(&self, request: &Request) -> Option<Context> {
        if request.url().path() != "/services/authentication/current-context" {
            return None;
        }
        let state = self.0.lock().unwrap();
        let token = request
            .headers()
            .get("authorization")
            .and_then(|value| value.to_str().ok())
            .and_then(|value| value.strip_prefix("Splunk "))
            .unwrap_or_default();
        Some(state.by_token.get(token).unwrap_or(&state.context).clone())
    }

    fn answer(&self, request: &Request) -> (u16, Vec<u8>) {
        let context = self.lookup(request);
        let mut state = self.0.lock().unwrap();
        let url = request.url();
        let path = url.path().to_owned();
        let form: BTreeMap<String, String> = request
            .body()
            .map(|body| url::form_urlencoded::parse(body).into_owned().collect())
            .unwrap_or_default();
        let query: BTreeMap<String, String> = url.query_pairs().into_owned().collect();
        let name = path
            .strip_prefix(SAVED)
            .map(|rest| rest.trim_start_matches('/'))
            .map(|rest| {
                percent_encoding::percent_decode_str(&rest.replace('+', " "))
                    .decode_utf8_lossy()
                    .into_owned()
            })
            .unwrap_or_default();
        let method = request.method().clone();
        if let Some(context) = context {
            state.seen.push("GET current-context".to_owned());
            assert_eq!(url.query(), Some("output_mode=json"));
            return context.answer();
        }
        state.seen.push(format!("{method} {name}"));
        if state
            .refuse
            .iter()
            .any(|(refused, refused_name)| *refused == method && *refused_name == name)
        {
            return (
                500,
                b"<response><messages><msg type=\"ERROR\">refused</msg></messages></response>"
                    .to_vec(),
            );
        }
        if let Some(scripted) = state.scripted(&method, &name) {
            return scripted;
        }
        match (method, name.as_str()) {
            (Method::GET, "") => {
                let needle = query.get("search").cloned().unwrap_or_default();
                let found: Vec<_> = state
                    .saved
                    .iter()
                    .filter(|(name, description)| {
                        name.contains(&needle) || description.contains(&needle)
                    })
                    .filter_map(|(name, _)| state.entry(name))
                    .collect();
                (200, feed(&found))
            }
            (Method::GET, name) => match state.entry(&name.to_owned()) {
                Some(found) => (200, feed(&[found])),
                None => (404, not_found(name)),
            },
            (Method::POST, "") => {
                let name = form.get("name").cloned().unwrap();
                let description = form.get("description").cloned().unwrap_or_default();
                state.saved.insert(name.clone(), description);
                if state.blind_create {
                    state.refuse.push((Method::GET, name));
                    return (201, Vec::new());
                }
                (201, feed(&[state.entry(&name).unwrap()]))
            }
            (Method::POST, name) => {
                let name = name.to_owned();
                let Some(description) = state.saved.get_mut(&name) else {
                    return (404, not_found(&name));
                };
                if let Some(updated) = form.get("description") {
                    description.clone_from(updated);
                }
                let written = state.settings.entry(name.clone()).or_default();
                for (key, value) in &form {
                    if key != "description" && key != "name" {
                        written.insert(key.clone(), value.clone());
                    }
                }
                (200, feed(&[state.entry(&name).unwrap()]))
            }
            (Method::DELETE, name) => match state.saved.remove(name) {
                Some(_) => {
                    state.settings.remove(name);
                    (200, feed(&[]))
                }
                None => (404, not_found(name)),
            },
            _ => (405, Vec::new()),
        }
    }
}

impl Transport for FakeSplunk {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let (status, body) = self.answer(&request);
        if matches!(self.lookup(&request), Some(Context::Unreachable)) {
            return Box::pin(async {
                Err(TransportFailure::Unreachable {
                    reason: "the connection dropped".to_owned(),
                })
            });
        }
        let url = request.url().clone();
        Box::pin(async move {
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                {
                    // No test waits on the real clock: a retry waits no time.
                    let mut headers = HeaderMap::new();
                    headers.insert("retry-after", "0".parse().unwrap());
                    headers
                },
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body),
            ))
        })
    }
}

impl TransportFactory for FakeSplunk {
    fn make(&self, _spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, transport::SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

/// One installed fake at a time: the transport is the process's.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

/// A step's warnings (code, message), or its failure's code and message and
/// the warnings of what it did before it failed.
type Done = Result<Vec<(String, String)>, (String, String, Vec<(String, String)>)>;

fn warnings(outcome: &opentide_connectors::connector::DeployOutcome) -> Vec<(String, String)> {
    outcome
        .warnings
        .iter()
        .map(|warning| (warning.code.clone(), warning.message.clone()))
        .collect()
}

/// The body `opentide deploy` sends for a step: the saved search's settings,
/// or, for a retirement, the description that names the rule.
fn body(operation: Operation, uuid: &str, query: &str) -> Vec<u8> {
    let mut settings = Object::new();
    if operation != Operation::Delete {
        settings.insert("search".into(), Json::Str(query.to_owned()));
    }
    settings.insert(
        "description".into(),
        Json::Str(splunk_rule::described("A rule.", uuid)),
    );
    if operation != Operation::Delete {
        settings.insert("is_scheduled".into(), Json::Int(1));
    }
    Json::Object(settings).to_compact().into_bytes()
}

/// Runs *steps* (rule name, rule UUID, query) as deploys on a tenant served
/// by *fake*.
fn deploy(fake: &FakeSplunk, steps: &[(&str, &str, &str)]) -> Vec<Done> {
    let requests: Vec<DeployRequest> = steps
        .iter()
        .map(|(name, uuid, query)| {
            DeployRequest::new(
                *name,
                Operation::Update,
                body(Operation::Update, uuid, query),
            )
        })
        .collect();
    send(fake, &requests)
}

/// Sends *requests* on a tenant served by *fake*.
fn send(fake: &FakeSplunk, requests: &[DeployRequest]) -> Vec<Done> {
    send_outcomes(fake, requests)
        .into_iter()
        .map(|done| {
            done.map(|done| warnings(&done)).map_err(|failed| {
                (
                    failed.failure.code.to_owned(),
                    failed.failure.message.clone(),
                    failed.partial.as_deref().map(warnings).unwrap_or_default(),
                )
            })
        })
        .collect()
}

/// [`send`], with each step's outcome as the deployer returned it, on the
/// tenant `lab`.
fn send_outcomes(fake: &FakeSplunk, requests: &[DeployRequest]) -> Vec<Outcome> {
    send_outcomes_on(fake, &["lab"], requests).remove(0)
}

type Outcome = Result<
    opentide_connectors::connector::DeployOutcome,
    opentide_connectors::connector::DeployError,
>;

/// *requests* sent in turn to each of *tenants* (named, each with the token
/// `t-<name>`) by one connector, as one run does; each tenant's outcomes.
fn send_outcomes_on(
    fake: &FakeSplunk,
    tenants: &[&str],
    requests: &[DeployRequest],
) -> Vec<Vec<Outcome>> {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let _installed = transport::install(Arc::new(fake.clone()));
    let connector = Splunk::new();
    tenants
        .iter()
        .map(|name| {
            let env = Environment::from_pairs([("SPLUNK_TOKEN", format!("t-{name}"))]);
            let setup: opentide_core::json::Object = toml::from_str(
                "url = \"splunk.invalid\"\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n",
            )
            .unwrap();
            let tenant = Tenant::from_setup(
                splunk::PLATFORM,
                name,
                &setup,
                &env,
                Resolve::Required,
                &splunk::http_settings(Duration::from_secs(5)),
            )
            .unwrap();
            let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
            let cancel = CancellationToken::new();
            let cx = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            requests
                .iter()
                .map(|request| block_on(async { connector.deploy(cx, request).await }).unwrap())
                .collect()
        })
        .collect()
}

const A: &str = "00000000-0000-4000-8099-0000000000a1";
const B: &str = "00000000-0000-4000-8099-0000000000b2";

fn holding(saved: &[(&str, &str)]) -> FakeSplunk {
    let fake = FakeSplunk::default();
    fake.0.lock().unwrap().saved = saved
        .iter()
        .map(|(name, uuid)| ((*name).to_owned(), splunk_rule::described("Old.", uuid)))
        .collect();
    fake
}

fn names(fake: &FakeSplunk) -> Vec<String> {
    fake.0.lock().unwrap().saved.keys().cloned().collect()
}

/// A renamed rule's old saved search is deleted once the new one is
/// written, and the outcome says so; another rule's saved search, and a
/// rule deployed under its own name, are left alone.
#[test]
fn a_renamed_rules_old_saved_search_is_deleted() {
    let fake = holding(&[("Old name", A), ("Other rule", B)]);
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["New name", "Other rule"]);
    // The same name again: the listing finds nothing else to delete.
    let again = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(again, [Ok(Vec::new())]);
    assert_eq!(names(&fake), ["New name", "Other rule"]);
}

/// A write of *name* for the rule *uuid*, its rename cleanup as *cleanup*
/// says.
fn cleaning(name: &str, uuid: &str, cleanup: RenameCleanup) -> DeployRequest {
    DeployRequest::new(
        name,
        Operation::Update,
        body(Operation::Update, uuid, "index=main"),
    )
    .with_rename_cleanup(cleanup)
}

/// Each warning of *outcome*: its code, whether it is raised, and whether
/// its message names *in* (each in turn).
fn said(outcome: &Outcome, names: &[&str]) -> Vec<(String, bool, bool)> {
    let done = outcome.as_ref().unwrap();
    done.warnings
        .iter()
        .zip(names)
        .map(|(warning, name)| {
            (
                warning.code.clone(),
                warning.raised,
                warning.message.contains(&format!("{name:?}")),
            )
        })
        .collect()
}

/// The saved searches *outcome*'s events say the cleanup kept on purpose.
fn kept(outcome: &Outcome) -> Vec<String> {
    let done = outcome.as_ref().unwrap();
    done.events
        .iter()
        .filter(|event| event.name == SAVED_SEARCH_KEPT)
        .flat_map(|event| event.fields.iter())
        .filter(|(key, _)| key == "name")
        .map(|(_, name)| name.clone())
        .collect()
}

/// #4587, a run that cannot persist state on a tenant that accepts
/// `RELEASE` (deployment 1.21): the cleanup deletes no earlier name. The one
/// this change alone recorded is said (the record moves it to its
/// `duplicates`); any other is production's, raised as
/// `deployment_state_shard_kept`.
#[test]
fn a_run_that_leaves_production_deletes_no_earlier_name() {
    let fake = holding(&[("Interim", A), ("Old name", A), ("Other rule", B)]);
    let cleanup = RenameCleanup::Nothing {
        own: Some("Interim".to_owned()),
    };
    let done = send_outcomes(&fake, &[cleaning("New name", A, cleanup)]);
    assert_eq!(
        said(&done[0], &["Interim", "Old name"]),
        [
            ("splunk_renamed_search_kept".to_owned(), false, true),
            ("deployment_state_shard_kept".to_owned(), true, true),
        ]
    );
    assert_eq!(done[0].as_ref().unwrap().warnings.len(), 2);
    // Each, named for the read-back of a delete (#4594).
    assert_eq!(kept(&done[0]), ["Interim", "Old name"]);
    assert_eq!(
        names(&fake),
        ["Interim", "New name", "Old name", "Other rule"]
    );
    let seen = fake.0.lock().unwrap().seen.clone();
    assert!(
        !seen.iter().any(|line| line.starts_with("DELETE")),
        "{seen:?}"
    );
}

/// #4794: production retires a rule, and leaves the saved search that an open
/// change staged under another name, which it says.
#[test]
fn a_retirement_leaves_the_copy_an_open_change_staged() {
    let fake = holding(&[("New name", A), ("Old name", A), ("Older name", A)]);
    let cleanup = RenameCleanup::Except {
        name: "New name".to_owned(),
        holder: "#7".to_owned(),
    };
    let retire = DeployRequest::new(
        "Old name",
        Operation::Delete,
        body(Operation::Delete, A, "index=main"),
    )
    .with_rename_cleanup(cleanup);
    let done = send_outcomes(&fake, &[retire]);
    assert_eq!(names(&fake), ["New name"]);
    assert_eq!(kept(&done[0]), ["New name"]);
    let warnings = &done[0].as_ref().unwrap().warnings;
    let left = (warnings.iter()).find(|warning| warning.code == "splunk_renamed_search_kept");
    assert!(left.unwrap().message.contains("#7 staged"), "{warnings:?}");
}

/// #4587 on a `PREVIEW`-only tenant (splunk-1.0 1.10): only the earlier
/// name the record binds for this change alone is deleted; any other is
/// raised as `splunk_renamed_search_kept`. With none named, none is deleted.
#[test]
fn a_preview_tenants_cleanup_deletes_only_the_name_it_is_given() {
    let fake = holding(&[("Old name", A), ("Stray", A)]);
    let only = RenameCleanup::Only {
        names: vec!["Old name".to_owned()],
    };
    let done = send_outcomes(&fake, &[cleaning("New name", A, only)]);
    assert_eq!(
        said(&done[0], &["Old name", "Stray"]),
        [
            (RENAMED_DELETED.to_owned(), false, false),
            ("splunk_renamed_search_kept".to_owned(), true, true),
        ]
    );
    assert_eq!(done[0].as_ref().unwrap().warnings[0].message, "Old name");
    // The deleted name is not kept (#4594).
    assert_eq!(kept(&done[0]), ["Stray"]);
    assert_eq!(names(&fake), ["New name", "Stray"]);
    let none = RenameCleanup::Only { names: Vec::new() };
    let done = send_outcomes(&fake, &[cleaning("Newer name", A, none)]);
    assert_eq!(done[0].as_ref().unwrap().warnings.len(), 2);
    assert!(
        done[0]
            .as_ref()
            .unwrap()
            .warnings
            .iter()
            .all(|warning| warning.code == "splunk_renamed_search_kept" && warning.raised)
    );
    assert_eq!(names(&fake), ["New name", "Newer name", "Stray"]);
}

/// Two rules that swap names in one run keep both saved searches: the
/// cleanup is keyed by each rule's own UUID, never by a name.
#[test]
fn rules_that_swap_names_keep_both_saved_searches() {
    let fake = holding(&[("First", A), ("Second", B)]);
    let done = deploy(
        &fake,
        &[("Second", A, "index=main"), ("First", B, "index=main")],
    );
    assert!(done.iter().all(Result::is_ok), "{done:?}");
    assert_eq!(names(&fake), ["First", "Second"]);
    let saved = fake.0.lock().unwrap().saved.clone();
    assert!(saved["Second"].contains(A), "{saved:?}");
    assert!(saved["First"].contains(B), "{saved:?}");
}

/// A write the tenant refuses deletes nothing: the old saved search keeps
/// running until the rule is written under its new name.
#[test]
fn a_refused_write_deletes_nothing() {
    let fake = holding(&[("Old name", A)]);
    fake.0
        .lock()
        .unwrap()
        .refuse
        .push((Method::POST, String::new()));
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert!(done[0].is_err(), "{done:?}");
    assert_eq!(names(&fake), ["Old name"]);
    assert!(
        !fake
            .0
            .lock()
            .unwrap()
            .seen
            .iter()
            .any(|call| call.starts_with("DELETE")),
        "{:?}",
        fake.0.lock().unwrap().seen
    );
}

/// #4646: a create Splunk accepted is a write, even when neither its answer
/// nor the read after it can be read: the failure names the saved search the
/// tenant holds. A create it refused names none.
#[test]
fn a_create_accepted_with_an_unreadable_answer_is_named_by_the_failure() {
    let request = || body(Operation::Create, A, "index=main");
    for (blind, written) in [(true, Some("New name")), (false, None)] {
        let fake = holding(&[]);
        {
            let mut state = fake.0.lock().unwrap();
            state.blind_create = blind;
            if !blind {
                state.refuse.push((Method::POST, String::new()));
            }
        }
        let sent = DeployRequest::new("New name", Operation::Create, request());
        let done = send_outcomes(&fake, &[sent]);
        let Err(failed) = &done[0] else {
            panic!("{done:?}")
        };
        let partial = failed.partial.as_deref();
        let named = partial.and_then(|partial| partial.remote_id.as_deref());
        assert_eq!(named, written, "{failed:?}");
        assert_eq!(names(&fake).len(), usize::from(blind));
    }
}

/// A delete the tenant refuses fails the rule, naming the old saved search
/// and saying the new one was written; the next deploy finds the old one
/// again and deletes it.
#[test]
fn a_refused_delete_fails_the_rule_and_the_next_deploy_retries() {
    let fake = holding(&[("Old name", A)]);
    fake.0
        .lock()
        .unwrap()
        .refuse
        .push((Method::DELETE, "Old name".to_owned()));
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    let Err((code, message, _)) = &done[0] else {
        panic!("{done:?}")
    };
    assert_eq!(code, RENAMED_CLEANUP_FAILED);
    assert!(
        message.contains("\"New name\" was written") && message.contains("\"Old name\""),
        "{message}"
    );
    assert_eq!(names(&fake), ["New name", "Old name"]);
    fake.0.lock().unwrap().refuse.clear();
    let retried = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        retried,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["New name"]);
}

/// Only a description whose last line is the rule's marker counts: a saved
/// search that merely mentions the rule's UUID (a note, another rule's
/// description) is left alone.
#[test]
fn a_saved_search_that_only_mentions_the_uuid_is_kept() {
    let fake = holding(&[("Old name", A)]);
    fake.0.lock().unwrap().saved.insert(
        "Mentions it".to_owned(),
        format!("Tuned after rule {A} fired.\n\nopentide rule {B}"),
    );
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["Mentions it", "New name"]);
}

/// The tenant app's `nobody` user is the only owner whose saved searches the
/// cleanup deletes: a saved search another app shares (which the app's
/// listing also holds) and a private copy an analyst cloned in Splunk (the
/// clone keeps the description, marker included) survive the rename.
#[test]
fn another_apps_and_an_analysts_saved_searches_are_kept() {
    let fake = holding(&[
        ("Old name", A),
        ("Shared from another app", A),
        ("Analyst clone", A),
    ]);
    {
        let mut state = fake.0.lock().unwrap();
        state.acl.insert(
            "Shared from another app".to_owned(),
            ("other_app".to_owned(), "nobody".to_owned()),
        );
        state.acl.insert(
            "Analyst clone".to_owned(),
            ("search".to_owned(), "admin".to_owned()),
        );
    }
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(
        names(&fake),
        ["Analyst clone", "New name", "Shared from another app"]
    );
}

/// A retired rule deletes its saved search, then the copies an earlier name
/// left: a rule renamed and retired in one commit leaves nothing behind,
/// even though its new name was never written. A bare delete (no body, as
/// an SDK may send) deletes the named saved search alone.
#[test]
fn a_retired_rule_deletes_the_copies_an_earlier_name_left() {
    let fake = holding(&[("Old name", A), ("Other rule", B)]);
    let done = send(
        &fake,
        &[DeployRequest::new(
            "New name",
            Operation::Delete,
            body(Operation::Delete, A, ""),
        )],
    );
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["Other rule"]);

    let fake = holding(&[("Name now", A), ("Old name", A)]);
    let done = send(&fake, &[DeployRequest::delete("Name now")]);
    assert_eq!(
        done,
        [Ok(vec![(
            "splunk_alert_deleted".to_owned(),
            "Name now".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["Old name"]);
}

/// When a later delete fails, the copies already deleted are still said:
/// in the failure's message and in its `partial` warnings, which `opentide
/// deploy` lists under `removed`.
#[test]
fn copies_deleted_before_a_failed_delete_are_kept_in_the_failure() {
    let fake = holding(&[("Old name 1", A), ("Old name 2", A)]);
    fake.0
        .lock()
        .unwrap()
        .refuse
        .push((Method::DELETE, "Old name 2".to_owned()));
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    let Err((code, message, partial)) = &done[0] else {
        panic!("{done:?}")
    };
    assert_eq!(code, RENAMED_CLEANUP_FAILED);
    assert!(
        message.contains("\"Old name 2\"") && message.contains("deleted before it: \"Old name 1\""),
        "{message}"
    );
    assert_eq!(
        partial,
        &[(RENAMED_DELETED.to_owned(), "Old name 1".to_owned())]
    );
    assert_eq!(names(&fake), ["New name", "Old name 2"]);
}

/// A rule the tenant already holds as the request has it is unchanged, and
/// writes nothing (#1711); the rename cleanup runs all the same, so the
/// copy an earlier name left is deleted, and a failed delete is found again
/// by the next deploy of the rule, though it reads unchanged too.
#[test]
fn an_unchanged_rule_still_has_its_old_copies_deleted() {
    let fake = FakeSplunk::default();
    let request = DeployRequest::new(
        "New name",
        Operation::Update,
        body(Operation::Update, A, "index=main"),
    );
    let first = send_outcomes(&fake, std::slice::from_ref(&request));
    assert!(!first[0].as_ref().unwrap().unchanged());
    // An earlier name of the rule is still on the tenant, which refuses its
    // delete the first time.
    fake.0
        .lock()
        .unwrap()
        .saved
        .insert("Old name".to_owned(), splunk_rule::described("Old.", A));
    fake.0
        .lock()
        .unwrap()
        .refuse
        .push((Method::DELETE, "Old name".to_owned()));
    fake.0.lock().unwrap().seen.clear();
    let refused = send(&fake, std::slice::from_ref(&request));
    assert_eq!(refused[0].as_ref().unwrap_err().0, RENAMED_CLEANUP_FAILED);
    assert!(
        !fake
            .0
            .lock()
            .unwrap()
            .seen
            .contains(&"POST New name".to_owned()),
        "nothing is written to a saved search the tenant already holds"
    );
    fake.0.lock().unwrap().refuse.clear();
    fake.0.lock().unwrap().seen.clear();
    let again = send_outcomes(&fake, std::slice::from_ref(&request));
    let again = again[0].as_ref().unwrap();
    assert!(again.unchanged());
    assert_eq!(
        warnings(again),
        [(RENAMED_DELETED.to_owned(), "Old name".to_owned())]
    );
    assert_eq!(names(&fake), ["New name"]);
    assert!(
        !fake
            .0
            .lock()
            .unwrap()
            .seen
            .contains(&"POST New name".to_owned()),
        "{:?}",
        fake.0.lock().unwrap().seen
    );
}

/// A request whose cron is `cron` as sent, and `template` as the dry run
/// shows it.
fn scheduled(cron: &str, template: Option<&str>) -> DeployRequest {
    let with = |cron: &str| {
        let mut settings: Object =
            serde_json::from_slice::<Json>(&body(Operation::Update, A, "index=main"))
                .unwrap()
                .as_object()
                .unwrap()
                .clone();
        settings.insert("cron_schedule".into(), Json::Str(cron.into()));
        Json::Object(settings).to_compact().into_bytes()
    };
    let request = DeployRequest::new("Rule", Operation::Update, with(cron));
    match template {
        Some(template) => request.with_dry_body(with(template)),
        None => request,
    }
}

/// In `current` scheduling the send writes its own minute (#3606): a rule the
/// tenant holds as defined is unchanged at another minute, and writes
/// nothing; a change of the rest of the schedule is written.
#[test]
fn a_current_schedule_at_another_minute_is_unchanged() {
    const DRY: &str = "<send-time:minute> */2 * * *";
    let fake = FakeSplunk::default();
    let first = send_outcomes(&fake, &[scheduled("07 */2 * * *", Some(DRY))]);
    assert!(!first[0].as_ref().unwrap().unchanged());
    fake.0.lock().unwrap().seen.clear();
    let later = send_outcomes(&fake, &[scheduled("23 */2 * * *", Some(DRY))]);
    assert!(later[0].as_ref().unwrap().unchanged());
    assert!(
        !fake
            .0
            .lock()
            .unwrap()
            .seen
            .iter()
            .any(|call| call.starts_with("POST Rule")),
        "{:?}",
        fake.0.lock().unwrap().seen
    );
    // The rest of the cron changed: written, at the minute of the send.
    let slower = send_outcomes(
        &fake,
        &[scheduled(
            "23 */3 * * *",
            Some("<send-time:minute> */3 * * *"),
        )],
    );
    assert!(!slower[0].as_ref().unwrap().unchanged());
    assert_eq!(
        fake.0.lock().unwrap().settings["Rule"]["cron_schedule"],
        "23 */3 * * *"
    );
    // A request with no dry body (a `custom` or `random` schedule, or an
    // SDK's) compares its cron as written: another minute is a write.
    let other = send_outcomes(&fake, &[scheduled("24 */3 * * *", None)]);
    assert!(!other[0].as_ref().unwrap().unchanged());
}

/// A typed setting the block stopped setting stays on the tenant until the
/// deploy sends it at its default (#3610): a deploy that omits
/// `alert.expires` over a saved search holding `48h` writes `24h`, and the
/// next one writes nothing. A create sends no such setting.
#[test]
fn a_removed_typed_setting_is_written_back_to_its_default() {
    let fake = FakeSplunk::default();
    let request = scheduled("07 */2 * * *", None);
    let created = send_outcomes(&fake, std::slice::from_ref(&request));
    assert!(!created[0].as_ref().unwrap().unchanged());
    assert!(
        !fake.0.lock().unwrap().settings["Rule"].contains_key("alert.expires"),
        "a deploy of a block that sets nothing sends no default"
    );
    fake.0
        .lock()
        .unwrap()
        .settings
        .get_mut("Rule")
        .unwrap()
        .insert("alert.expires".into(), "48h".into());
    // An advanced key the block does not set is the tenant's.
    fake.0
        .lock()
        .unwrap()
        .settings
        .get_mut("Rule")
        .unwrap()
        .insert("request.ui_dispatch_view".into(), "search".into());
    let repaired = send_outcomes(&fake, std::slice::from_ref(&request));
    assert!(!repaired[0].as_ref().unwrap().unchanged());
    let state = fake.0.lock().unwrap();
    assert_eq!(state.settings["Rule"]["alert.expires"], "24h");
    assert_eq!(state.settings["Rule"]["request.ui_dispatch_view"], "search");
    drop(state);
    let again = send_outcomes(&fake, std::slice::from_ref(&request));
    assert!(again[0].as_ref().unwrap().unchanged());
}

/// The read-back of *request* on a tenant served by *fake*.
fn audit(fake: &FakeSplunk, request: &AuditRequest) -> Audit {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let _installed = transport::install(Arc::new(fake.clone()));
    let env = Environment::from_pairs([("SPLUNK_TOKEN", "t-lab")]);
    let setup: opentide_core::json::Object =
        toml::from_str("url = \"splunk.invalid\"\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n")
            .unwrap();
    let tenant = Tenant::from_setup(
        splunk::PLATFORM,
        "lab",
        &setup,
        &env,
        Resolve::Required,
        &splunk::http_settings(Duration::from_secs(5)),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    block_on(async { Splunk::new().audit(cx, request).await })
        .unwrap()
        .unwrap()
}

/// What the dry run shows for the rule `Rule` in `current` scheduling: the
/// create, then the settings of [`scheduled`] with the send's minute a
/// placeholder.
fn expected_writes() -> Json {
    let settings = serde_json::from_slice::<Json>(
        scheduled("<send-time:minute> */2 * * *", None)
            .body
            .as_slice(),
    )
    .unwrap();
    let write = |body: Json| {
        let mut write = Object::new();
        write.insert("method".into(), Json::Str("POST".into()));
        write.insert("body".into(), body);
        Json::Object(write)
    };
    let mut create = Object::new();
    create.insert("name".into(), Json::Str("Rule".into()));
    create.insert("search".into(), Json::Str("index=main".into()));
    Json::Array(vec![write(Json::Object(create)), write(settings)])
}

/// Drift reads the saved search the deploy wrote with the deploy's own
/// check: in sync at the send's other minute, drifted at a changed schedule,
/// missing when the tenant has none, and, for a rule that should be gone,
/// lingering while a saved search carries its UUID. It sends only reads.
#[test]
fn the_read_back_is_the_deploys_check_and_sends_only_reads() {
    let fake = FakeSplunk::default();
    send_outcomes(&fake, &[scheduled("07 */2 * * *", None)]);
    let request = |body: Json, expect: Expect| AuditRequest {
        uuid: None,
        rule_id: A.to_owned(),
        expect,
        disabled: false,
        body,
        compiled: None,
    };
    let present = request(expected_writes(), Expect::Present);
    fake.0.lock().unwrap().seen.clear();
    let held = audit(&fake, &present);
    assert_eq!(held.state, AuditState::InSync, "{:?}", held.differences);
    assert_eq!(fake.0.lock().unwrap().seen, ["GET Rule"]);
    // Another minute is the send's; another schedule is a change.
    fake.0
        .lock()
        .unwrap()
        .settings
        .get_mut("Rule")
        .unwrap()
        .insert("cron_schedule".into(), "41 */2 * * *".into());
    assert_eq!(audit(&fake, &present).state, AuditState::InSync);
    fake.0
        .lock()
        .unwrap()
        .settings
        .get_mut("Rule")
        .unwrap()
        .insert("cron_schedule".into(), "41 */3 * * *".into());
    let drifted = audit(&fake, &present);
    assert_eq!(drifted.state, AuditState::Drifted);
    assert_eq!(drifted.differences.len(), 1);
    assert_eq!(drifted.differences[0].path, "cron_schedule");
    // A search disabled by hand is drifted, at `disabled`.
    fake.0
        .lock()
        .unwrap()
        .settings
        .get_mut("Rule")
        .unwrap()
        .insert("cron_schedule".into(), "41 */2 * * *".into());
    fake.0
        .lock()
        .unwrap()
        .settings
        .get_mut("Rule")
        .unwrap()
        .insert("disabled".into(), "1".into());
    let disabled = audit(&fake, &present);
    assert_eq!(disabled.state, AuditState::Drifted);
    assert_eq!(disabled.differences[0].path, "disabled");
    // Lingering, then missing.
    let gone = request(Json::Null, Expect::Absent);
    assert_eq!(audit(&fake, &gone).state, AuditState::Lingering);
    // A copy the run kept on purpose is not the deleted rule (#4594); a
    // kept name that is another saved search leaves this one lingering.
    let keeping = |names: &[&str]| {
        let mut body = Object::new();
        body.insert(
            "kept".to_owned(),
            Json::Array(names.iter().map(|name| Json::str(*name)).collect()),
        );
        request(Json::Object(body), Expect::Absent)
    };
    assert_eq!(audit(&fake, &keeping(&["Rule"])).state, AuditState::InSync);
    assert_eq!(
        audit(&fake, &keeping(&["Another"])).state,
        AuditState::Lingering
    );
    fake.0.lock().unwrap().saved.clear();
    assert_eq!(audit(&fake, &gone).state, AuditState::InSync);
    assert_eq!(audit(&fake, &present).state, AuditState::Missing);
    let writes: Vec<String> = fake
        .0
        .lock()
        .unwrap()
        .seen
        .iter()
        .filter(|call| !call.starts_with("GET"))
        .cloned()
        .collect();
    assert!(writes.is_empty(), "{writes:?}");
}

/// #4653: a saved search of the rule's name that is a person's, or another
/// rule's, is not the rule's to compare: the rule is missing.
#[test]
fn drift_does_not_compare_a_rule_with_a_saved_search_that_is_not_its_own() {
    let writes = expected_writes();
    for (held, state) in [
        (splunk_rule::described("A rule.", A), AuditState::InSync),
        (splunk_rule::described("A rule.", B), AuditState::Missing),
        ("A rule.".to_owned(), AuditState::Missing),
    ] {
        let fake = FakeSplunk::default();
        send_outcomes(&fake, &[scheduled("07 */2 * * *", None)]);
        let mut saved = fake.0.lock().unwrap();
        saved.saved.insert("Rule".into(), held.clone());
        drop(saved);
        let request = AuditRequest {
            uuid: None,
            rule_id: A.to_owned(),
            expect: Expect::Present,
            disabled: false,
            body: writes.clone(),
            compiled: None,
        };
        assert_eq!(audit(&fake, &request).state, state, "{held:?}");
    }
}

/// #4653: a saved search the deploy just created is not `unchanged`, even
/// when Splunk's answer to the create already holds every setting it sends.
#[test]
fn a_create_that_needs_no_update_is_not_unchanged() {
    let fake = holding(&[]);
    let mut settings = Object::new();
    settings.insert("search".into(), Json::str("index=main"));
    let description = splunk_rule::described("A rule.", A);
    settings.insert("description".into(), Json::str(description.as_str()));
    let bytes = Json::Object(settings).to_compact().into_bytes();
    let create = || DeployRequest::new("Name", Operation::Create, bytes.clone());
    let outcomes = send_outcomes(&fake, &[create(), create()]);
    assert!(!outcomes[0].as_ref().unwrap().unchanged());
    assert!(outcomes[1].as_ref().unwrap().unchanged());
}

/// How many times the deploy asked who the token signs in as.
fn context_reads(fake: &FakeSplunk) -> usize {
    fake.0
        .lock()
        .unwrap()
        .seen
        .iter()
        .filter(|call| *call == "GET current-context")
        .count()
}

/// Splunk records the user the token signs in as, not the `nobody` of the
/// namespace opentide writes through, as the owner of a saved search it
/// creates: a copy owned by that user is opentide's, and is deleted; the
/// user is read once for the run, not once per rule (#1727).
#[test]
fn a_copy_owned_by_the_authenticated_user_is_deleted() {
    let fake = holding(&[("Old name", A), ("Other old name", B)]);
    {
        let mut state = fake.0.lock().unwrap();
        state.context = Context::User("admin".to_owned());
        for name in ["Old name", "Other old name"] {
            state
                .acl
                .insert(name.to_owned(), ("search".to_owned(), "admin".to_owned()));
        }
    }
    let done = deploy(
        &fake,
        &[
            ("New name", A, "index=main"),
            ("Other new name", B, "index=main"),
        ],
    );
    assert_eq!(
        done,
        [
            Ok(vec![(RENAMED_DELETED.to_owned(), "Old name".to_owned())]),
            Ok(vec![(
                RENAMED_DELETED.to_owned(),
                "Other old name".to_owned()
            )]),
        ]
    );
    assert_eq!(names(&fake), ["New name", "Other new name"]);
    assert_eq!(context_reads(&fake), 1);
}

/// A copy another user owns is an analyst's, and is kept, beside the copy
/// the authenticated user owns, which is deleted.
#[test]
fn a_copy_owned_by_another_user_is_kept() {
    let fake = holding(&[("Old name", A), ("Analyst clone", A)]);
    {
        let mut state = fake.0.lock().unwrap();
        state.context = Context::User("admin".to_owned());
        state.acl.insert(
            "Old name".to_owned(),
            ("search".to_owned(), "admin".to_owned()),
        );
        state.acl.insert(
            "Analyst clone".to_owned(),
            ("search".to_owned(), "alice".to_owned()),
        );
    }
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["Analyst clone", "New name"]);
}

/// When the lookup of the authenticated user fails, only `nobody`'s copies
/// are deleted: an `admin`-owned copy is kept, and the deploy still succeeds.
#[test]
fn a_failed_user_lookup_falls_back_to_nobody() {
    let fake = holding(&[("Old name", A), ("Admin copy", A)]);
    {
        let mut state = fake.0.lock().unwrap();
        state.context = Context::Refused;
        state.acl.insert(
            "Admin copy".to_owned(),
            ("search".to_owned(), "admin".to_owned()),
        );
    }
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(names(&fake), ["Admin copy", "New name"]);
    assert_eq!(context_reads(&fake), 1);
}

/// Copies `nobody` owns need no lookup: the request is sent only when a
/// copy of another owner is listed.
#[test]
fn nobodys_copies_are_deleted_without_asking_who_signs_in() {
    let fake = holding(&[("Old name", A)]);
    let done = deploy(&fake, &[("New name", A, "index=main")]);
    assert_eq!(
        done,
        [Ok(vec![(
            RENAMED_DELETED.to_owned(),
            "Old name".to_owned()
        )])]
    );
    assert_eq!(context_reads(&fake), 0);
}

/// Every tracing event's level and its fields, one text each, from the
/// first test that asks.
#[derive(Clone, Default)]
struct Logs(Arc<Mutex<Vec<(tracing::Level, String)>>>);

impl<S: tracing::Subscriber> tracing_subscriber::Layer<S> for Logs {
    fn on_event(&self, event: &tracing::Event<'_>, _: tracing_subscriber::layer::Context<'_, S>) {
        struct Fields<'a>(&'a mut String);
        impl tracing::field::Visit for Fields<'_> {
            fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
                self.0.push_str(&format!("{}={value:?} ", field.name()));
            }
        }
        let mut text = String::new();
        event.record(&mut Fields(&mut text));
        self.0
            .lock()
            .unwrap()
            .push((*event.metadata().level(), text));
    }
}

/// The global subscriber, installed once, before any request.
fn logs() -> &'static Logs {
    use tracing_subscriber::layer::SubscriberExt as _;
    static LOGS: std::sync::OnceLock<Logs> = std::sync::OnceLock::new();
    LOGS.get_or_init(|| {
        let logs = Logs::default();
        tracing::subscriber::set_global_default(tracing_subscriber::registry().with(logs.clone()))
            .unwrap();
        logs
    })
}

/// The warnings that say the user could not be read, on *tenant*.
fn lookup_warnings(tenant: &str) -> Vec<String> {
    logs()
        .0
        .lock()
        .unwrap()
        .iter()
        .filter(|(level, text)| {
            *level == tracing::Level::WARN
                && text.contains(&format!("tenant={tenant} "))
                && text.contains("could not read the user")
        })
        .map(|(_, text)| text.clone())
        .collect()
}

/// A rule's deploy under *name*.
fn request(name: &str, uuid: &str) -> DeployRequest {
    DeployRequest::new(
        name,
        Operation::Update,
        body(Operation::Update, uuid, "index=main"),
    )
}

/// A lookup that answers *context* on a tenant of its own: only `nobody`'s
/// copy of the rule is deleted, the `admin`-owned one is kept, the deploy
/// succeeds, and exactly one warning on the tenant says why.
fn falls_back_to_nobody(context: Context, tenant: &str) {
    logs();
    let fake = holding(&[("Old name", A), ("Admin copy", A)]);
    {
        let mut state = fake.0.lock().unwrap();
        state.context = context;
        state.acl.insert(
            "Admin copy".to_owned(),
            ("search".to_owned(), "admin".to_owned()),
        );
    }
    let done = send_outcomes_on(&fake, &[tenant], &[request("New name", A)]).remove(0);
    let done = done[0].as_ref().unwrap();
    assert_eq!(
        warnings(done),
        [(RENAMED_DELETED.to_owned(), "Old name".to_owned())]
    );
    assert_eq!(names(&fake), ["Admin copy", "New name"]);
    assert_eq!(context_reads(&fake), 1);
    let warned = lookup_warnings(tenant);
    assert_eq!(warned.len(), 1, "{warned:?}");
}

#[test]
fn an_answer_without_a_user_falls_back_to_nobody() {
    falls_back_to_nobody(Context::NoEntry, "no-entry");
}

#[test]
fn an_empty_username_falls_back_to_nobody() {
    falls_back_to_nobody(Context::EmptyUsername, "empty-username");
}

#[test]
fn an_html_answer_falls_back_to_nobody() {
    falls_back_to_nobody(Context::Html, "html");
}

#[test]
fn a_refused_lookup_falls_back_to_nobody() {
    falls_back_to_nobody(Context::Refused, "refused");
}

#[test]
fn a_lookup_that_cannot_connect_falls_back_to_nobody() {
    falls_back_to_nobody(Context::Unreachable, "unreachable");
}

/// A user that is read is not warned about.
#[test]
fn a_lookup_that_answers_logs_no_warning() {
    logs();
    let fake = holding(&[("Old name", A)]);
    fake.0.lock().unwrap().acl.insert(
        "Old name".to_owned(),
        ("search".to_owned(), "admin".to_owned()),
    );
    fake.0.lock().unwrap().context = Context::User("admin".to_owned());
    let done = send_outcomes_on(&fake, &["answers"], &[request("New name", A)]).remove(0);
    assert!(done[0].is_ok());
    assert_eq!(names(&fake), ["New name"]);
    assert!(lookup_warnings("answers").is_empty());
}

/// Two tenants of one run each have their own user read: one lookup per
/// tenant, and a tenant's user never applies to the other's copies.
#[test]
fn each_tenant_has_its_own_user_read() {
    let fake = holding(&[("East copy", A), ("West copy", A)]);
    {
        let mut state = fake.0.lock().unwrap();
        state
            .by_token
            .insert("t-east".to_owned(), Context::User("admin".to_owned()));
        state
            .by_token
            .insert("t-west".to_owned(), Context::User("svc".to_owned()));
        state.acl.insert(
            "East copy".to_owned(),
            ("search".to_owned(), "admin".to_owned()),
        );
        state.acl.insert(
            "West copy".to_owned(),
            ("search".to_owned(), "svc".to_owned()),
        );
    }
    let requests = [request("New name", A), request("New name", A)];
    let east = send_outcomes_on(&fake, &["east"], &requests[..1]);
    assert!(east[0][0].is_ok());
    assert_eq!(names(&fake), ["New name", "West copy"]);
    // A second tenant of the same run, on the same connector.
    let both = send_outcomes_on(&fake, &["east", "west"], &requests[1..]);
    assert!(both.iter().flatten().all(Result::is_ok));
    assert_eq!(names(&fake), ["New name"]);
    // One read for the first run, then one per tenant of the second.
    assert_eq!(context_reads(&fake), 3);
}

// ---------------------------------------------------------------- delete

/// A delete the tenant answers for its own "no such saved search" deleted
/// nothing: the rule is gone from the tenant already (`RULE_GONE`), and no
/// `DELETE` is sent (#3849).
#[test]
fn a_delete_of_a_saved_search_the_tenant_does_not_hold_is_gone() {
    let fake = holding(&[("Other rule", B)]);
    let outcomes = send_outcomes(&fake, &[DeployRequest::delete("Name now")]);
    let outcome = outcomes[0].as_ref().unwrap();
    assert!(outcome.gone());
    assert!(!outcome.unchanged());
    assert_eq!(warnings(outcome), Vec::new());
    assert_eq!(names(&fake), ["Other rule"]);
    let seen = fake.0.lock().unwrap().seen.clone();
    assert!(
        !seen.iter().any(|call| call.starts_with("DELETE")),
        "{seen:?}"
    );
}

/// A copy an earlier name left is deleted all the same: something was
/// deleted, so the rule is not gone.
#[test]
fn a_delete_that_removes_a_renamed_copy_is_not_gone() {
    let fake = holding(&[("Old name", A)]);
    let outcomes = send_outcomes(
        &fake,
        &[DeployRequest::new(
            "New name",
            Operation::Delete,
            body(Operation::Delete, A, ""),
        )],
    );
    assert!(!outcomes[0].as_ref().unwrap().gone());
    assert_eq!(names(&fake), Vec::<String>::new());
}

/// #4709: a delete goes by the rule's name, so it reads whose saved search
/// has it. One another rule marks is never deleted (the rule that took the
/// name in the same push), nor is an unmarked one, which is a person's and
/// the run warns (#4653). The rule's own is always deleted.
#[test]
fn a_delete_leaves_a_saved_search_of_its_name_that_is_not_the_rules() {
    for (marked, left) in [
        (Some(A), None),
        (Some(B), Some((format!("is rule {B}'s"), false))),
        (
            None,
            Some(("does not carry the rule's marker".to_owned(), true)),
        ),
    ] {
        let case = format!("{marked:?}");
        let fake = holding(&[("Name", marked.unwrap_or(A))]);
        if marked.is_none() {
            let mut state = fake.0.lock().unwrap();
            state.saved.insert("Name".into(), "By hand.".into());
        }
        let body = body(Operation::Delete, A, "");
        let request = DeployRequest::new("Name", Operation::Delete, body);
        let outcomes = send_outcomes(&fake, &[request]);
        let outcome = outcomes[0].as_ref().unwrap();
        assert_eq!(outcome.gone(), left.is_some(), "{case}");
        assert_eq!(outcome.warnings.len(), 1, "{case}");
        let warning = &outcome.warnings[0];
        if let Some((why, raised)) = left {
            assert_eq!(names(&fake), ["Name"], "{case}");
            assert_eq!(warning.code, splunk::NOT_THE_RULES, "{case}");
            assert_eq!(warning.raised, raised, "{case}");
            assert_eq!(
                warning.message,
                format!(
                    "saved search \"Name\" on tenant \"lab\" {why}, so deleting rule {A} left it"
                ),
            );
        } else {
            assert_eq!(names(&fake), Vec::<String>::new(), "{case}");
            assert_eq!(warning.code, "splunk_alert_deleted", "{case}");
        }
    }
}

/// #4653: a write goes by the rule's name too, so it reads whose saved search
/// has it. A person's (no marker, or a marker that is not the last line) is
/// refused and left as it was, whatever the write is; another rule's is
/// replaced (it left the name in the same push), and so is the rule's own.
#[test]
fn a_write_never_replaces_a_saved_search_a_person_made() {
    let by_hand = [
        String::new(),
        "By hand.".to_owned(),
        format!("opentide rule {A}\nCopied by hand."),
        "opentide rule tuning copy".to_owned(),
    ];
    for operation in [Operation::Create, Operation::Update, Operation::Disable] {
        for held in &by_hand {
            let case = format!("{operation:?} {held:?}");
            let fake = holding(&[("Old name", A)]);
            let mut state = fake.0.lock().unwrap();
            state.saved.insert("Name".into(), held.clone());
            drop(state);
            let request = DeployRequest::new("Name", operation, body(operation, A, "index=main"));
            let done = send_outcomes(&fake, &[request]);
            let failed = done[0].as_ref().unwrap_err();
            assert_eq!(failed.failure.code, splunk::NAME_TAKEN, "{case}");
            assert!(failed.partial.is_none(), "{case}: {failed:?}");
            assert_eq!(
                failed.failure.message,
                format!(
                    "Splunk already has a saved search named \"Name\" on tenant \"lab\" \
                     whose description does not end with opentide's line, so a person may have \
                     made it and nothing was written. Rename the rule, or rename or delete the \
                     saved search. To let the rule replace it, make \"opentide rule {A}\" the \
                     last line of its description"
                ),
                "{case}"
            );
            let state = fake.0.lock().unwrap();
            // Nothing is written, and the copy of an earlier name still runs.
            assert_eq!(state.seen, ["GET Name"], "{case}");
            assert_eq!(state.saved["Name"], *held, "{case}");
            assert!(state.saved.contains_key("Old name"), "{case}");
        }
    }
    for owner in [A, B] {
        let fake = holding(&[("Name", owner)]);
        assert!(deploy(&fake, &[("Name", A, "index=main")])[0].is_ok());
        let held = fake.0.lock().unwrap().saved["Name"].clone();
        assert_eq!(held, splunk_rule::described("A rule.", A), "{owner}");
    }
}

/// #4653: the create carries the rule's marker, so a rule whose first update
/// fails is written by the next deploy instead of refused as a person's.
#[test]
fn a_create_whose_update_fails_is_still_the_rules() {
    let fake = holding(&[]);
    let refused = (Method::POST, "Name".to_owned());
    fake.0.lock().unwrap().refuse.push(refused);
    let step = [("Name", A, "index=main")];
    assert!(deploy(&fake, &step)[0].is_err());
    let held = fake.0.lock().unwrap().saved["Name"].clone();
    assert_eq!(held, splunk_rule::described("A rule.", A));
    fake.0.lock().unwrap().refuse.clear();
    assert!(deploy(&fake, &step)[0].is_ok());
}

/// A saved search left under the name does not stop the cleanup of the
/// rule's own copies: they are deleted, so the rule is not gone.
#[test]
fn a_delete_that_leaves_another_rules_search_still_deletes_its_own_copies() {
    let fake = holding(&[("Name", B), ("Old name", A)]);
    let body = body(Operation::Delete, A, "");
    let request = DeployRequest::new("Name", Operation::Delete, body);
    let outcomes = send_outcomes(&fake, &[request]);
    assert!(!outcomes[0].as_ref().unwrap().gone());
    assert_eq!(names(&fake), ["Name"]);
}

/// Every other failure of a delete fails the rule, and deletes nothing: a
/// refused credential or permission (`401`, `403`), a server error, on the
/// read of the saved search or on its delete.
#[test]
fn a_delete_the_tenant_refuses_fails_the_rule() {
    for status in [401, 403, 500, 503] {
        for method in [Method::GET, Method::DELETE] {
            let fake = holding(&[("Name now", A)]);
            fake.0
                .lock()
                .unwrap()
                .answers
                .push((method.clone(), "Name now".to_owned(), status));
            let outcomes = send_outcomes(&fake, &[DeployRequest::delete("Name now")]);
            let failed = outcomes[0].as_ref().unwrap_err();
            assert!(
                failed.failure.message.contains(&format!("HTTP {status}")),
                "{method} {status}: {}",
                failed.failure.message
            );
            assert_eq!(names(&fake), ["Name now"], "{method} {status}");
        }
    }
}

/// A `404` that is not Splunk's "no such saved search" is the route's (a
/// wrong app answers `Action forbidden.`): the rule fails, it is not gone,
/// and nothing is deleted or created.
#[test]
fn a_route_that_is_not_found_is_an_error_not_a_gone_rule() {
    let fake = holding(&[("Name now", A)]);
    fake.0.lock().unwrap().route_404 = true;
    let outcomes = send_outcomes(&fake, &[DeployRequest::delete("Name now")]);
    let failed = outcomes[0].as_ref().unwrap_err();
    assert!(
        failed.failure.message.contains("HTTP 404"),
        "{}",
        failed.failure.message
    );
    assert!(failed.failure.message.contains("Action forbidden"));
    assert_eq!(names(&fake), ["Name now"]);
    // The same route fails a write, rather than creating what it cannot.
    let outcomes = send_outcomes(
        &fake,
        &[DeployRequest::new(
            "Name now",
            Operation::Update,
            body(Operation::Update, A, "index=main"),
        )],
    );
    assert!(outcomes[0].is_err());
}

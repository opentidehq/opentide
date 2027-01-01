//! `opentide deploy` of the search macros of `platforms/splunk.toml`, and
//! `opentide sync splunk` (splunk-macros-1.0, RFC 0033, #3554), through the
//! command line against a stand-in Splunk tenant installed as the run's
//! transport: the order of a tenant's macros (callees first), the state
//! file each run leaves, a second run that writes nothing, a macro that
//! fails, a macro that left the file (retirable, then retired with
//! `--retire-definitions` once the tenant has a snapshot), the dry run's
//! rows, and the snapshot a sync writes. The stand-in does what Splunk's
//! documentation says `configs/conf-macros` does; each request and answer
//! is the connector's own (`opentide-connectors`' `splunk_macros` tests).
//! A test binary of its own: the transport is the process's while
//! installed.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;
use isolate::git;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::json::Json;
use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const TOKEN: &str = "splunk-stand-in-token-0123";

/// The stand-in tenant: stanzas by (app, stanza), the requests seen, and
/// the creates it refuses.
#[derive(Clone, Debug, Default)]
struct Stand(Arc<Mutex<Held>>);

#[derive(Debug, Default)]
struct Held {
    stanzas: BTreeMap<(String, String), Value>,
    seen: Vec<String>,
    refuse_create: Vec<String>,
    /// Stanzas whose update Splunk answers `400`.
    refuse_update: Vec<String>,
    clock: u32,
}

fn not_found(stanza: &str) -> (u16, Value) {
    (
        404,
        json!({"messages": [{"type": "ERROR", "text": format!("Could not find object id={stanza}")}]}),
    )
}

impl Stand {
    fn lines(&self) -> Vec<String> {
        self.0.lock().unwrap().seen.clone()
    }

    fn clear(&self) {
        self.0.lock().unwrap().seen.clear();
    }

    fn stanza(&self, app: &str, stanza: &str) -> Option<Value> {
        self.0
            .lock()
            .unwrap()
            .stanzas
            .get(&(app.to_owned(), stanza.to_owned()))
            .cloned()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one match arm per endpoint of the stand-in, as Splunk answers it"
    )]
    fn answer(&self, request: &Request) -> (u16, Value) {
        let mut held = self.0.lock().unwrap();
        let method = request.method().as_str().to_owned();
        let path = request.url().path().to_owned();
        held.seen.push(format!("{method} {path}"));
        let form: BTreeMap<String, String> = request
            .body()
            .map(|body| url::form_urlencoded::parse(body).into_owned().collect())
            .unwrap_or_default();
        let parts = segments(&path);
        let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
        held.clock += 1;
        let updated = format!("2026-12-17T10:00:{:02}+00:00", held.clock);
        match (method.as_str(), parts.as_slice()) {
            ("GET", ["servicesNS", "-", "-", "saved", "searches"]) => (200, json!({"entry": []})),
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
            ) => match held.stanzas.get(&((*app).to_owned(), (*stanza).to_owned())) {
                Some(entry) => (200, json!({"entry": [entry]})),
                None => not_found(stanza),
            },
            ("POST", ["servicesNS", "nobody", app, "configs", "conf-macros"]) => {
                let stanza = form.get("name").cloned().unwrap_or_default();
                if held.refuse_create.contains(&stanza) {
                    return (
                        400,
                        json!({"messages": [{"type": "ERROR", "text": "Bad definition"}]}),
                    );
                }
                let entry = created(app, &stanza, &form, &updated);
                held.stanzas
                    .insert(((*app).to_owned(), stanza.clone()), entry.clone());
                (201, json!({"entry": [entry]}))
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
                match held
                    .stanzas
                    .get_mut(&((*app).to_owned(), (*stanza).to_owned()))
                {
                    Some(entry) => {
                        entry["acl"]["owner"] = json!(form.get("owner"));
                        entry["acl"]["sharing"] = json!(form.get("sharing"));
                        entry["updated"] = json!(updated);
                        (200, json!({"entry": [entry.clone()]}))
                    }
                    None => not_found(stanza),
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
                if held.refuse_update.iter().any(|refused| refused == stanza) {
                    return (
                        400,
                        json!({"messages": [{"type": "ERROR", "text": "Bad definition"}]}),
                    );
                }
                match held
                    .stanzas
                    .get_mut(&((*app).to_owned(), (*stanza).to_owned()))
                {
                    Some(entry) => {
                        for (key, value) in &form {
                            entry["content"][key] = json!(value);
                        }
                        entry["updated"] = json!(updated);
                        (200, json!({"entry": [entry.clone()]}))
                    }
                    None => not_found(stanza),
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
                match held
                    .stanzas
                    .remove(&((*app).to_owned(), (*stanza).to_owned()))
                {
                    Some(_) => (200, json!({"entry": []})),
                    None => not_found(stanza),
                }
            }
            _ => (
                404,
                json!({"messages": [{"type": "ERROR", "text": "Not Found"}]}),
            ),
        }
    }
}

/// The path's segments, percent-decoded.
fn segments(path: &str) -> Vec<String> {
    path.split('/')
        .skip(1)
        .map(|part| {
            url::form_urlencoded::parse(format!("x={part}").as_bytes())
                .next()
                .map(|(_, value)| value.into_owned())
                .unwrap_or_default()
        })
        .collect()
}

/// The stanza a create of *form* makes, as Splunk answers it.
fn created(app: &str, stanza: &str, form: &BTreeMap<String, String>, updated: &str) -> Value {
    let field = |key: &str| form.get(key).cloned().unwrap_or_default();
    json!({
        "name": stanza,
        "updated": updated,
        "content": {
            "definition": field("definition"),
            "args": field("args"),
            "iseval": field("iseval"),
            "validation": field("validation"),
            "errormsg": field("errormsg"),
            "description": field("description"),
            "disabled": "0",
        },
        "acl": {"app": app, "owner": "nobody", "sharing": "app", "removable": "1",
                "perms": {"read": ["*"], "write": ["admin"]}},
    })
}

impl Transport for Stand {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let (status, body) = self.answer(&request);
        let url = request.url().clone();
        Box::pin(async move {
            let mut headers = HeaderMap::new();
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

/// Runs `opentide <argv>` in `ws` against *stand*: the exit code, stdout
/// and stderr.
fn cli(stand: &Stand, ws: &Path, argv: &[&str]) -> (i32, String, String) {
    cli_with_env(stand, ws, argv, &[])
}

/// [`cli`] with *extra* variables in the run's environment.
fn cli_with_env(
    stand: &Stand,
    ws: &Path,
    argv: &[&str],
    extra: &[(&str, &str)],
) -> (i32, String, String) {
    let _installed = transport::install(Arc::new(stand.clone()));
    let ran = Cli::at(ws).env("SPLUNK_TOKEN", TOKEN).envs(extra).run(argv);
    (
        ran.code,
        output_schema::checked_stdout(ran.stdout),
        ran.stderr,
    )
}

const MACROS: &str = "# macros\n";

/// A workspace whose Splunk tenant `prod` (app `search`) has *macros*.
fn workspace(macros: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    configure(dir.path(), "splunk.invalid", macros);
    dir
}

/// Writes into *dir* the workspace whose Splunk tenant `prod`, at *url*, has
/// *macros*.
fn configure(dir: &Path, url: &str, macros: &str) {
    let platforms = dir.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(dir.join("objects/rules")).unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Splunk\"\n\n[[tenants]]\nname = \"prod\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nurl = \"{url}\"\n\
             app = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n\n{MACROS}{macros}"
        ),
    )
    .unwrap();
}

/// Replaces the `[[macros]]` of the workspace's `splunk.toml`.
fn set_macros(ws: &Path, macros: &str) {
    let path = ws.join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    let (tenants, _) = text.split_once(MACROS).unwrap();
    std::fs::write(&path, format!("{tenants}{MACROS}{macros}")).unwrap();
}

fn state(ws: &Path) -> Option<Value> {
    let text = std::fs::read_to_string(ws.join(".opentide/states/splunk-macros/prod.json")).ok()?;
    Some(serde_json::from_str(&text).unwrap())
}

const CHAIN: &str = "[[macros]]\nname = \"outer\"\nargs = [\"u\"]\n\
    definition = '`inner` user=\"$u$\"'\ndescription = \"Outer.\"\ntenants = [\"prod\"]\n\n\
    [[macros]]\nname = \"inner\"\ndefinition = 'index=main'\nsharing = \"global\"\n\
    tenants = [\"prod\"]\n";

const RUN: [&str; 8] = [
    "deploy",
    "--platform",
    "splunk",
    "--strategy",
    "PREVIEW",
    "--strategy",
    "RELEASE",
    "--all",
];

fn json_run(stand: &Stand, ws: &Path, extra: &[&str]) -> (i32, Json, String) {
    json_run_with_env(stand, ws, extra, &[])
}

fn json_run_with_env(
    stand: &Stand,
    ws: &Path,
    extra: &[&str],
    env: &[(&str, &str)],
) -> (i32, Json, String) {
    let mut argv = vec!["--json"];
    argv.extend(RUN);
    argv.extend(extra);
    let (code, out, err) = cli_with_env(stand, ws, &argv, env);
    (
        code,
        Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}")),
        err,
    )
}

fn results(document: &Json) -> Vec<(String, String, String)> {
    let Some(Json::Array(rows)) = document.get("results") else {
        return Vec::new();
    };
    let text = |row: &Json, key: &str| {
        row.get(key)
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    rows.iter()
        .map(|row| (text(row, "id"), text(row, "status"), text(row, "action")))
        .collect()
}

#[test]
fn a_full_run_creates_the_callee_first_records_both_and_a_second_run_writes_nothing() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        results(&document),
        [
            (
                "splunk_macro/search/inner".into(),
                "deployed".into(),
                "create".into()
            ),
            (
                "splunk_macro/search/outer(1)".into(),
                "deployed".into(),
                "create".into()
            ),
        ]
    );
    let lines = stand.lines();
    let creates = lines
        .iter()
        .filter(|line| *line == "POST /servicesNS/nobody/search/configs/conf-macros")
        .count();
    assert_eq!(creates, 2, "{lines:?}");
    // The global macro's sharing call: the create is app-shared.
    assert!(
        lines.contains(&"POST /servicesNS/nobody/search/configs/conf-macros/inner/acl".to_owned()),
        "{lines:?}"
    );
    assert!(
        !lines.iter().any(|line| line.contains("outer%281%29/acl")),
        "{lines:?}"
    );
    let first_create = lines
        .iter()
        .position(|line| line.ends_with("/conf-macros/inner"))
        .unwrap();
    let outer_read = lines
        .iter()
        .position(|line| line.ends_with("/conf-macros/outer%281%29"))
        .unwrap();
    assert!(first_create < outer_read, "{lines:?}");
    // The summary counts the macros as macros, not rules (#3554).
    let message = document.get("message").and_then(Json::as_str).unwrap();
    assert!(
        message.starts_with("Applied 2 macros to 1 tenant · 2 created"),
        "{message}"
    );
    let outer = stand.stanza("search", "outer(1)").unwrap();
    assert_eq!(outer["content"]["args"], "u");
    assert_eq!(outer["content"]["description"], "Outer.");
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["schema"], "splunk.macros.state::1.0");
    let entries: Vec<(String, u64, String)> = recorded["entries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| {
            (
                e["name"].as_str().unwrap().to_owned(),
                e["arity"].as_u64().unwrap(),
                e["sharing"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    assert_eq!(
        entries,
        [
            ("inner".into(), 0, "global".into()),
            ("outer".into(), 1, "app".into())
        ]
    );
    // The second run reads each and writes nothing.
    stand.clear();
    let (code, document, _) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 0);
    assert!(
        results(&document)
            .iter()
            .all(|(_, status, action)| status == "deployed" && action == "unchanged"),
        "{:?}",
        results(&document)
    );
    assert!(stand.lines().iter().all(|line| line.starts_with("GET ")));
    assert!(!err.contains(TOKEN));
}

/// Git hiding the macros' state folder alone refuses a create before any
/// write: the identity deploy would record could never be committed
/// (deployment-state 1.19, `deployment_state_ignored`).
#[test]
fn a_create_whose_macros_state_is_hidden_by_gitignore_is_refused_as_ignored() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    std::fs::write(
        ws.path().join(".gitignore"),
        ".opentide/states/splunk-macros/\n",
    )
    .unwrap();
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!("{}", document.to_compact())
    };
    let inner = raw
        .iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some("splunk_macro/search/inner"))
        .unwrap();
    let error = inner.get("error").and_then(Json::as_str).unwrap();
    assert!(error.contains("deployment_state_ignored"), "{error}");
    // The ignore's own message, not the CI run's wording for a create that
    // cannot be recorded.
    assert!(error.contains("git ignores .opentide/states/"), "{error}");
    assert!(!error.contains("cannot be recorded"), "{error}");
    assert!(
        stand.lines().iter().all(|line| !line.starts_with("POST")),
        "{:?}",
        stand.lines()
    );
    assert!(state(ws.path()).is_none());
}

/// A create in a pull request's CI run, which commits no state, is refused
/// before any request, in the macro's own words (deployment-state 1.16).
#[test]
fn a_pull_request_create_whose_change_is_unnamed_is_refused_in_the_macros_words() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    let (code, document, err) = json_run_with_env(
        &stand,
        ws.path(),
        &[],
        &[
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
        ],
    );
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!("{}", document.to_compact())
    };
    let inner = raw
        .iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some("splunk_macro/search/inner"))
        .unwrap();
    let error = inner.get("error").and_then(Json::as_str).unwrap();
    assert!(error.contains("deployment_state_unpersisted"), "{error}");
    assert!(
        error.contains(
            "a create of a Splunk search macro on tenant \"prod\" in this pull or merge \
             request run cannot be recorded: the run's CI metadata names no change"
        ),
        "{error}"
    );
    assert!(
        error.contains(".opentide/inflight/splunk-macros/prod.json"),
        "{error}"
    );
    assert!(
        stand.lines().iter().all(|line| !line.starts_with("POST")),
        "{:?}",
        stand.lines()
    );
    assert!(state(ws.path()).is_none());
}

/// A saved search that calls a macro that failed is held back, but a
/// rule the run deletes calls nothing: it is not held for the macro.
#[test]
fn a_saved_search_calling_a_failed_macro_is_held_but_a_deleted_one_is_not() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    stand.0.lock().unwrap().refuse_create.push("inner".into());
    let ws = workspace(CHAIN);
    let rule = |name: &str, uuid: &str, status: &str| {
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: {name} \
             detects it.\nresponse:\n  alert_severity: High\nconfigurations:\n  splunk:\n    \
             status: {status}\n    query: '`inner`'\n"
        )
    };
    let held = "00000000-0000-4000-8047-000000000a01";
    let deleted = "00000000-0000-4000-8047-000000000a02";
    let rules = ws.path().join("objects/rules");
    std::fs::write(
        rules.join("held.yaml"),
        rule("Held search", held, "PRODUCTION"),
    )
    .unwrap();
    std::fs::write(
        rules.join("deleted.yaml"),
        rule("Deleted search", deleted, "1"),
    )
    .unwrap();
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"PRODUCTION\"\ndescription = \"d\"\nstrategy = \"RELEASE\"\n\n\
         [[statuses]]\nname = \"1\"\ndescription = \"d\"\nstrategy = \"DELETION\"\n",
    )
    .unwrap();
    let (_, document, err) = json_run(&stand, ws.path(), &["--keep-deprecated"]);
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!("{}\n{err}", document.to_compact())
    };
    let error_of = |uuid: &str| {
        raw.iter()
            .find(|row| row.get("id").and_then(Json::as_str) == Some(uuid))
            .unwrap_or_else(|| panic!("{uuid}: {}\n{err}", document.to_compact()))
            .get("error")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    let held_error = error_of(held);
    assert!(
        held_error.starts_with("splunk_macro_failed"),
        "{held_error}"
    );
    assert!(held_error.contains("inner"), "{held_error}");
    let deleted_error = error_of(deleted);
    assert!(
        !deleted_error.contains("splunk_macro_failed"),
        "{deleted_error}"
    );
}

#[test]
fn a_refused_create_fails_the_macro_and_the_run_and_records_nothing() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    stand.0.lock().unwrap().refuse_create.push("inner".into());
    let ws = workspace(CHAIN);
    let (code, document, _) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 1);
    let rows = results(&document);
    assert_eq!(rows[0].0, "splunk_macro/search/inner");
    assert_eq!(rows[0].1, "failed");
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!()
    };
    let error = raw[0].get("error").and_then(Json::as_str).unwrap();
    assert!(error.starts_with("splunk_macro_failed"), "{error}");
    assert_eq!(
        raw[0].get("kind").and_then(Json::as_str),
        Some("splunk_macro")
    );
    assert_eq!(raw[0].get("app").and_then(Json::as_str), Some("search"));
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"].as_array().unwrap().len(), 1);
}

/// A macro still called by an entry of the file, which the snapshot and the
/// tenant also hold, names that caller once in `splunk_macro_in_use`, and
/// the dry run's `callers` lists it once (#4032).
#[test]
fn a_caller_the_file_the_snapshot_and_the_tenant_hold_is_named_once() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    assert_eq!(json_run(&stand, ws.path(), &[]).0, 0);
    let (code, out, err) = cli(&stand, ws.path(), &["--json", "sync", "splunk"]);
    assert_eq!(code, 0, "{out}{err}");
    // `inner` leaves the file; `outer` still calls it.
    set_macros(
        ws.path(),
        "[[macros]]\nname = \"outer\"\nargs = [\"u\"]\n\
         definition = '`inner` user=\"$u$\"'\ndescription = \"Outer.\"\ntenants = [\"prod\"]\n",
    );
    let (code, out, err) = cli(
        &stand,
        ws.path(),
        &[&["--json"][..], &RUN[..], &["--dry-run"]].concat(),
    );
    assert_eq!(code, 0, "{out}{err}");
    let document = Json::parse(&out).unwrap();
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{out}")
    };
    let row = changes
        .iter()
        .find(|row| row.get("name").and_then(Json::as_str) == Some("inner"))
        .unwrap();
    let Some(Json::Array(callers)) = row.get("callers") else {
        panic!("{}", row.to_compact())
    };
    let outer: Vec<&str> = callers
        .iter()
        .filter_map(Json::as_str)
        .filter(|caller| caller.contains("'outer(1)'"))
        .collect();
    assert_eq!(
        outer,
        ["macro 'outer(1)' (app search) of .opentide/configurations/platforms/splunk.toml"],
        "{}",
        row.to_compact()
    );
    // The dry run of the retire names the same caller in its `retire` row.
    let (code, out, err) = cli(
        &stand,
        ws.path(),
        &[
            &["--json"][..],
            &RUN[..],
            &["--dry-run", "--retire-definitions"],
        ]
        .concat(),
    );
    assert_eq!(code, 0, "{out}{err}");
    let document = Json::parse(&out).unwrap();
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{out}")
    };
    let row = changes
        .iter()
        .find(|row| row.get("name").and_then(Json::as_str) == Some("inner"))
        .unwrap();
    assert_eq!(row.get("action").and_then(Json::as_str), Some("retire"));
    let Some(Json::Array(callers)) = row.get("callers") else {
        panic!("{}", row.to_compact())
    };
    assert!(
        callers.iter().filter_map(Json::as_str).any(|caller| caller
            == "macro 'outer(1)' (app search) of .opentide/configurations/platforms/splunk.toml"),
        "{}",
        row.to_compact()
    );
    let (code, document, err) = json_run(&stand, ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!("{}", document.to_compact())
    };
    let error = raw
        .iter()
        .filter_map(|row| row.get("error").and_then(Json::as_str))
        .find(|error| error.starts_with("splunk_macro_in_use"))
        .unwrap_or_else(|| panic!("{}", document.to_compact()));
    assert_eq!(error.matches("'outer(1)'").count(), 1, "{error}");
    assert!(stand.stanza("search", "inner").is_some());
}

/// A tenant no rule of the run reaches still gets its macros, in a batch of
/// its own, and a tenant a rule reaches gets them once, in the rule's.
#[test]
fn a_tenant_no_rule_reaches_gets_its_macros_in_a_batch_of_its_own() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(
        "[[macros]]\nname = \"inner\"\ndefinition = 'index=main'\n\
         tenants = [\"prod\", \"stage\"]\n",
    );
    let path = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    // `stage` (app `staging`) takes no RELEASE: the rule's batch is `prod`'s alone.
    std::fs::write(
        &path,
        text.replacen(
            MACROS,
            &format!(
                "[[tenants]]\nname = \"stage\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
                 url = \"splunk.invalid\"\napp = \"staging\"\ntoken = \"$SPLUNK_TOKEN\"\n\n{MACROS}"
            ),
            1,
        ),
    )
    .unwrap();
    std::fs::write(
        ws.path().join("objects/rules/rule.yaml"),
        "name: A search\nmetadata:\n  uuid: 00000000-0000-4000-8047-000000000b01\n  \
         schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  \
         tlp: clear\ndescription: A search detects it.\nresponse:\n  alert_severity: High\n\
         configurations:\n  splunk:\n    status: PRODUCTION\n    query: 'index=main'\n",
    )
    .unwrap();
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"PRODUCTION\"\ndescription = \"d\"\nstrategy = \"RELEASE\"\n",
    )
    .unwrap();
    let (_, document, err) = json_run(&stand, ws.path(), &[]);
    let macros: Vec<_> = results(&document)
        .into_iter()
        .filter(|(id, _, _)| id.starts_with("splunk_macro/"))
        .collect();
    assert_eq!(
        macros,
        [
            (
                "splunk_macro/search/inner".into(),
                "deployed".into(),
                "create".into()
            ),
            (
                "splunk_macro/staging/inner".into(),
                "deployed".into(),
                "create".into()
            ),
        ],
        "{}\n{err}",
        document.to_compact()
    );
    assert!(stand.stanza("search", "inner").is_some());
    assert!(stand.stanza("staging", "inner").is_some());
}

#[test]
fn a_dropped_macro_is_retirable_then_retired_with_a_snapshot_and_the_flag() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    assert_eq!(json_run(&stand, ws.path(), &[]).0, 0);
    set_macros(
        ws.path(),
        "[[macros]]\nname = \"inner\"\ndefinition = 'index=main'\nsharing = \"global\"\n\
         tenants = [\"prod\"]\n",
    );
    // The dry run's row.
    let (code, out, err) = cli(
        &stand,
        ws.path(),
        &[&["--json"][..], &RUN[..], &["--dry-run"]].concat(),
    );
    assert_eq!(code, 0, "{out}{err}");
    let document = Json::parse(&out).unwrap();
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{out}")
    };
    let row = changes
        .iter()
        .find(|row| row.get("name").and_then(Json::as_str) == Some("outer"))
        .unwrap();
    assert_eq!(
        row.to_compact(),
        r#"{"platform":"splunk","tenant":"prod","id":"splunk_macro/search/outer(1)","name":"outer","action":"retirable","kind":"splunk_macro","app":"search","arity":1,"callers":[]}"#
    );
    // A full run leaves it, warned.
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 0, "{err}");
    assert!(
        results(&document).contains(&(
            "splunk_macro/search/outer(1)".into(),
            "deployed".into(),
            "retirable".into()
        )),
        "{:?}",
        results(&document)
    );
    assert!(err.contains("splunk_macro_retirable"), "{err}");
    assert!(stand.stanza("search", "outer(1)").is_some());
    // The retirable row names its callers (none); a written one has no such list.
    let row_of = |document: &Json, name: &str| {
        let Some(Json::Array(raw)) = document.get("results") else {
            panic!("{}", document.to_compact())
        };
        raw.iter()
            .find(|row| {
                row.get("id").and_then(Json::as_str) == Some(&format!("splunk_macro/search/{name}"))
            })
            .cloned()
            .unwrap_or_else(|| panic!("{name}: {}", document.to_compact()))
    };
    let outer = row_of(&document, "outer(1)");
    assert!(
        matches!(outer.get("callers"), Some(Json::Array(callers)) if callers.is_empty()),
        "{}",
        outer.to_compact()
    );
    assert_eq!(row_of(&document, "inner").get("callers"), None);
    // Retiring without a snapshot is refused.
    let (code, document, _) = json_run(&stand, ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 1);
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!()
    };
    assert!(
        raw.iter().any(|row| row
            .get("error")
            .and_then(Json::as_str)
            .is_some_and(|error| error.starts_with("splunk_macro_unverified"))),
        "{}",
        document.to_compact()
    );
    // A sync, then the retire.
    let (code, out, err) = cli(&stand, ws.path(), &["--json", "sync", "splunk"]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, document, err) = json_run(&stand, ws.path(), &["--retire-definitions"]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert!(stand.stanza("search", "outer(1)").is_none());
    assert!(
        stand.lines().contains(
            &"DELETE /servicesNS/nobody/search/configs/conf-macros/outer%281%29".to_owned()
        )
    );
    // The retired row has no list of callers: only a retirable one names them.
    let retired = row_of(&document, "outer(1)");
    assert_eq!(retired.get("callers"), None, "{}", retired.to_compact());
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"].as_array().unwrap().len(), 1);
}

#[test]
fn a_sync_writes_the_snapshot_a_second_writes_nothing_and_check_finds_drift() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    assert_eq!(json_run(&stand, ws.path(), &[]).0, 0);
    stand.clear();
    let (code, out, err) = cli(&stand, ws.path(), &["--json", "sync", "splunk"]);
    assert_eq!(code, 0, "{out}{err}");
    let document = Json::parse(&out).unwrap();
    assert_eq!(
        document.get("command").and_then(Json::as_str),
        Some("sync splunk")
    );
    let Some(Json::Array(rows)) = document.get("tenants") else {
        panic!("{out}")
    };
    assert_eq!(
        rows[0].get("status").and_then(Json::as_str),
        Some("changed")
    );
    assert_eq!(
        rows[0].get("changed").unwrap().to_compact(),
        r#"["macros.json","meta.json"]"#
    );
    assert_eq!(
        rows[0].get("counts").unwrap().to_compact(),
        r#"{"macros":2}"#
    );
    assert_eq!(stand.lines(), ["GET /servicesNS/-/-/configs/conf-macros"]);
    let folder = ws.path().join(".opentide/catalogs/splunk/prod");
    let meta: Value =
        serde_json::from_str(&std::fs::read_to_string(folder.join("meta.json")).unwrap()).unwrap();
    assert_eq!(meta["url"], "https://splunk.invalid:8089");
    assert_eq!(meta["tenant"], "prod");
    let macros = std::fs::read_to_string(folder.join("macros.json")).unwrap();
    assert!(macros.contains("\"stanza\": \"outer(1)\""), "{macros}");
    // Read back by the workspace's reader.
    let fs = opentide_workspace::OsFs;
    let (snapshot, _) = opentide_workspace::catalogs::splunk::read(&fs, ws.path(), "prod")
        .unwrap()
        .unwrap();
    assert_eq!(snapshot.macros.len(), 2);
    // A second sync writes nothing; --check agrees.
    let before = std::fs::read_to_string(folder.join("meta.json")).unwrap();
    let (code, out, _) = cli(&stand, ws.path(), &["--json", "sync", "splunk"]);
    assert_eq!(code, 0);
    assert!(out.contains(r#""status":"unchanged""#), "{out}");
    assert_eq!(
        std::fs::read_to_string(folder.join("meta.json")).unwrap(),
        before
    );
    let (code, _, _) = cli(&stand, ws.path(), &["--json", "sync", "splunk", "--check"]);
    assert_eq!(code, 0);
    // In text, a line per tenant says what its sync came to.
    let (code, out, err) = cli(&stand, ws.path(), &["sync", "splunk"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("  prod  2 macros · unchanged · "), "{out}");
    // The tenant changes: --check fails and writes nothing.
    stand
        .0
        .lock()
        .unwrap()
        .stanzas
        .get_mut(&("search".to_owned(), "inner".to_owned()))
        .unwrap()["content"]["definition"] = json!("index=other");
    let (code, out, _) = cli(&stand, ws.path(), &["--json", "sync", "splunk", "--check"]);
    assert_eq!(code, 1, "{out}");
    let document = Json::parse(&out).unwrap();
    assert_eq!(
        document
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str),
        Some("splunk_snapshot_drift")
    );
    assert_eq!(
        std::fs::read_to_string(folder.join("macros.json")).unwrap(),
        macros
    );
}

/// #4359: a `RELEASE` push's dry run folds the name-keyed records too, in
/// memory: the macro a merged pull request created is planned as the deploy
/// plans it after its fold (an `update`, from the state file the fold
/// writes), and nothing under the workspace is written or sent. With the
/// change still open the record stays, and the run reads it for ownership
/// (deployment-state 1.33), so it plans the same `update`.
#[test]
fn a_release_push_dry_run_plans_a_merged_macro_from_the_folded_state() {
    use opentide_workspace::OsFs;
    use opentide_workspace::state::inflight::{Change, Forge, MacroKey, MacrosRecord};
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(
        "[[macros]]\nname = \"inner\"\ndefinition = 'index=main'\nsharing = \"global\"\n\
         tenants = [\"prod\"]\n",
    );
    let mut record = MacrosRecord::load(&OsFs, ws.path(), "prod").unwrap();
    record
        .bind(
            &MacroKey {
                app: "search".to_owned(),
                name: "inner".to_owned(),
                arity: 0,
            },
            opentide_core::splunk_macros::Sharing::Global,
            None,
            Change {
                forge: Forge::GitHub,
                number: 41,
                url: "https://github.com/o/r/pull/41".to_owned(),
                version: None,
                recorded_at: "2026-12-21T10:15:00+00:00".to_owned(),
                merged: false,
            },
        )
        .unwrap();
    std::fs::create_dir_all(record.path.parent().unwrap()).unwrap();
    record.save(&OsFs).unwrap();
    let record_bytes = std::fs::read(&record.path).unwrap();
    let forge = tempfile::tempdir().unwrap();
    let action = |answer: &str| {
        let states = forge.path().join(format!("{answer}.json"));
        std::fs::write(&states, format!(r#"{{"github": {{"41": "{answer}"}}}}"#)).unwrap();
        let (code, document, err) = json_run_with_env(
            &stand,
            ws.path(),
            &["--dry-run", "--change-states", states.to_str().unwrap()],
            &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")],
        );
        assert_eq!(code, 0, "{}\n{err}", document.to_compact());
        let Some(Json::Array(changes)) = document.get("changes") else {
            panic!("{}", document.to_compact())
        };
        let row = changes
            .iter()
            .find(|row| row.get("name").and_then(Json::as_str) == Some("inner"))
            .unwrap_or_else(|| panic!("{}", document.to_compact()));
        row.get("action").and_then(Json::as_str).unwrap().to_owned()
    };
    assert_eq!(action("merged"), "update");
    assert_eq!(action("open"), "update");
    // Nothing written: the record is as it was, and no state file exists.
    assert_eq!(std::fs::read(&record.path).unwrap(), record_bytes);
    assert!(state(ws.path()).is_none());
    assert!(stand.lines().is_empty(), "{:?}", stand.lines());
}

/// The `[[macros]]` entry of the ownership tests.
const OWNED: &str =
    "[[macros]]\nname = \"noisy\"\ndefinition = 'index=main'\ntenants = [\"prod\"]\n";
const INFLIGHT: &str = ".opentide/inflight/splunk-macros/prod.json";
const HELD_UPDATED: &str = "2026-12-01T00:00:00+00:00";

/// The inflight record that lists `noisy`, as the tenant last answered it,
/// staged by change 41, written as the tenant's record; its text.
fn inflight(ws: &Path) -> String {
    let text = serde_json::to_string_pretty(&json!({
        "entries": [{
            "app": "search",
            "arity": 0,
            "changes": [{
                "number": 41,
                "platform": "github",
                "recorded_at": "2026-12-21T10:15:00+00:00",
                "url": "https://github.com/o/r/pull/41",
            }],
            "name": "noisy",
            "owner": "nobody",
            "sharing": "app",
            "updated": HELD_UPDATED,
        }],
        "schema": "splunk.macros.inflight::1.0",
        "tenant": "prod",
    }))
    .unwrap();
    std::fs::create_dir_all(ws.join(INFLIGHT).parent().unwrap()).unwrap();
    std::fs::write(ws.join(INFLIGHT), &text).unwrap();
    text
}

/// The tenant holds `noisy` with *definition*.
fn holding(definition: &str) -> Stand {
    let stand = Stand::default();
    let form = BTreeMap::from([("definition".to_owned(), definition.to_owned())]);
    stand.0.lock().unwrap().stanzas.insert(
        ("search".to_owned(), "noisy".to_owned()),
        created("search", "noisy", &form, HELD_UPDATED),
    );
    stand
}

/// The requests that write: everything but the reads.
fn writes(stand: &Stand) -> Vec<String> {
    stand
        .lines()
        .into_iter()
        .filter(|line| !line.starts_with("GET "))
        .collect()
}

/// The `error` of the first result row.
fn first_error(document: &Json) -> String {
    let Some(Json::Array(raw)) = document.get("results") else {
        panic!("{}", document.to_compact())
    };
    raw[0]
        .get("error")
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// deployment-state 1.33: a production run updates a macro the inflight
/// record lists, records it in the state file, and leaves the record as it
/// was.
#[test]
fn a_record_owned_macro_is_updated_and_written_into_the_state_file() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    let record = inflight(ws.path());
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    assert_eq!(
        stand.stanza("search", "noisy").unwrap()["content"]["definition"],
        "index=main"
    );
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["name"], "noisy", "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// An owned macro the tenant already holds as the file has it gets no write,
/// and is still written into the state file.
#[test]
fn a_record_owned_macro_that_is_unchanged_is_still_written_into_the_state_file() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=main");
    let ws = workspace(OWNED);
    let record = inflight(ws.path());
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["name"], "noisy", "{recorded}");
    assert_eq!(
        recorded["entries"][0]["updated"], HELD_UPDATED,
        "{recorded}"
    );
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// A macro whose changes the forge reports all closed, whose identity the
/// run's file defines for the tenant, is the one retire handed to production
/// (splunk-macros 1.3): production binds it, updates it to the file's
/// definition and writes it into the state file; the record is left for the
/// next retire.
#[test]
fn a_closed_record_macro_the_file_defines_is_handed_to_production() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    let record = inflight(ws.path());
    std::fs::write(
        ws.path().join("states.json"),
        r#"{"github": {"41": "closed"}}"#,
    )
    .unwrap();
    // The dry run reads the record for ownership with the same answers
    // (#4359: `--change-states` reaches the ownership read) and plans what
    // the run does: the file defines the macro, so it is production's to
    // update. It reads the tenant's snapshot, synced into a workspace of its
    // own.
    let dry = workspace(OWNED);
    inflight(dry.path());
    std::fs::copy(
        ws.path().join("states.json"),
        dry.path().join("states.json"),
    )
    .unwrap();
    let synced = holding("index=old");
    let (code, out, err) = cli(&synced, dry.path(), &["--json", "sync", "splunk"]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, document, err) = json_run(
        &synced,
        dry.path(),
        &["--change-states", "states.json", "--dry-run"],
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let planned = document.to_compact();
    assert!(!planned.contains("splunk_macro_name_taken"), "{planned}");
    assert!(planned.contains(r#""update":1,"#), "{planned}");
    assert!(writes(&synced).is_empty(), "{:?}", writes(&synced));
    let (code, document, err) = json_run(&stand, ws.path(), &["--change-states", "states.json"]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["name"], "noisy", "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// A macro whose changes the forge reports all closed, whose identity the
/// run's file does not define, is not the workspace's: a full run that
/// retires definitions neither binds nor retires it, and writes nothing of it.
#[test]
fn a_closed_record_macro_the_file_does_not_define_is_not_productions() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let other = "[[macros]]\nname = \"other\"\ndefinition = 'index=x'\ntenants = [\"prod\"]\n";
    let ws = workspace(other);
    let record = inflight(ws.path());
    std::fs::write(
        ws.path().join("states.json"),
        r#"{"github": {"41": "closed"}}"#,
    )
    .unwrap();
    let (code, document, err) = json_run(
        &stand,
        ws.path(),
        &["--change-states", "states.json", "--retire-definitions"],
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let out = document.to_compact();
    assert!(!out.contains("noisy"), "{out}");
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros"]
    );
    let recorded = state(ws.path()).unwrap();
    assert_eq!(
        recorded["entries"].as_array().unwrap().len(),
        1,
        "{recorded}"
    );
    assert_eq!(recorded["entries"][0]["name"], "other", "{recorded}");
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// A tenant that accepts no `RELEASE` run has no production: its record
/// makes nothing owned.
#[test]
fn a_preview_only_tenant_does_not_own_a_macro_by_the_record() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config)
        .unwrap()
        .replace("[\"PREVIEW\", \"RELEASE\"]", "[\"PREVIEW\"]");
    std::fs::write(&config, text).unwrap();
    inflight(ws.path());
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = first_error(&document);
    assert!(error.starts_with("splunk_macro_name_taken"), "{error}");
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
    assert!(state(ws.path()).is_none());
}

/// A record that does not parse leaves the tenant's ownership unknown: the
/// run is refused before any request.
#[test]
fn a_macros_record_out_of_shape_is_refused_and_nothing_is_sent() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    inflight(ws.path());
    std::fs::write(ws.path().join(INFLIGHT), "{").unwrap();
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_ne!(code, 0, "{}\n{err}", document.to_compact());
    let out = document.to_compact();
    assert!(out.contains("deployment_state_shape"), "{out}");
    // The record is named under the workspace, with `/` on every OS.
    assert!(
        out.contains(" .opentide/inflight/splunk-macros/prod.json ")
            || out.contains("\".opentide/inflight/splunk-macros/prod.json "),
        "{out}"
    );
    assert!(stand.lines().is_empty(), "{:?}", stand.lines());
    assert!(state(ws.path()).is_none());
}

/// A dry run reads the record as the run does: a macro the committed snapshot
/// shows on the tenant, which the record owns, is the workspace's, not
/// `splunk_macro_name_taken`; without the record it is taken.
#[test]
fn a_dry_run_does_not_call_a_record_owned_macro_in_the_snapshot_taken() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    let (code, out, err) = cli(&stand, ws.path(), &["--json", "sync", "splunk"]);
    assert_eq!(code, 0, "{out}{err}");
    stand.clear();
    inflight(ws.path());
    let (code, document, err) = json_run(&stand, ws.path(), &["--dry-run"]);
    let out = document.to_compact();
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(!out.contains("splunk_macro_name_taken"), "{out}");
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
    std::fs::remove_file(ws.path().join(INFLIGHT)).unwrap();
    let (code, document, _) = json_run(&stand, ws.path(), &["--dry-run"]);
    assert_ne!(code, 0);
    assert!(
        document.to_compact().contains("splunk_macro_name_taken"),
        "{}",
        document.to_compact()
    );
}

/// The state file wins over the record for the same macro: once production
/// recorded `noisy` (and the tenant moved its `updated` on that write), a
/// record still listing the older `updated` is not read, so the next update
/// is checked against the state file's and warns nothing.
#[test]
fn the_state_file_wins_over_a_stale_record_for_the_same_macro() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    inflight(ws.path());
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let recorded = state(ws.path()).unwrap();
    assert_ne!(
        recorded["entries"][0]["updated"], HELD_UPDATED,
        "the write moved the tenant's updated: {recorded}"
    );
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&config)
        .unwrap()
        .replace("definition = 'index=main'", "definition = 'index=other'");
    std::fs::write(&config, text).unwrap();
    stand.clear();
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    let out = document.to_compact();
    assert_eq!(code, 0, "{out}\n{err}");
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    assert!(!out.contains("splunk_macro_changed"), "{out}\n{err}");
    assert!(!err.contains("splunk_macro_changed"), "{err}");
}

/// A record-owned macro gone from the tenant is created again; when Splunk
/// refuses that create, the macro fails and its ownership is not written
/// into the state file.
#[test]
fn a_record_owned_macro_whose_re_create_is_refused_records_nothing() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    stand.0.lock().unwrap().refuse_create.push("noisy".into());
    let ws = workspace(OWNED);
    let record = inflight(ws.path());
    let (code, document, err) = json_run(&stand, ws.path(), &[]);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert!(
        !first_error(&document).is_empty(),
        "{}",
        document.to_compact()
    );
    assert!(state(ws.path()).is_none(), "{:?}", state(ws.path()));
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
}

/// The `(id, action)` of each row of a document's `changes`.
fn planned(document: &Json) -> Vec<(String, String)> {
    let Some(Json::Array(rows)) = document.get("changes") else {
        return Vec::new();
    };
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).unwrap().to_owned();
    rows.iter()
        .map(|row| (text(row, "id"), text(row, "action")))
        .collect()
}

/// #4359: a `RELEASE` push's dry run folds the name-keyed records before it
/// plans, so a macro a merged pull request created and `splunk.toml` no
/// longer defines is in the state file the plan reads: `retirable`, or with
/// `--retire-definitions` a `retire`, as the push's deploy plans it. With
/// the change still open, the record keeps it and nothing is planned for
/// it. The dry run writes nothing and sends nothing.
#[test]
fn a_release_push_dry_run_retires_a_merged_macro_the_file_dropped_as_the_deploy_plans() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let push = [("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];
    let noisy = "splunk_macro/search/noisy".to_owned();
    for (answer, retire, expected) in [
        (
            "merged",
            false,
            vec![(noisy.clone(), "retirable".to_owned())],
        ),
        ("merged", true, vec![(noisy.clone(), "retire".to_owned())]),
        ("open", false, Vec::new()),
        ("open", true, Vec::new()),
    ] {
        let run = |dry: bool| {
            let stand = holding("index=old");
            let ws = workspace("");
            let record = inflight(ws.path());
            let states = ws.path().join("states.json");
            std::fs::write(&states, format!(r#"{{"github": {{"41": "{answer}"}}}}"#)).unwrap();
            let mut args = vec!["--change-states", states.to_str().unwrap()];
            if dry {
                args.push("--dry-run");
            }
            if retire {
                args.push("--retire-definitions");
            }
            let (_, document, err) = json_run_with_env(&stand, ws.path(), &args, &push);
            if dry {
                // Nothing written or sent: the record as it was, no state file.
                assert_eq!(
                    std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
                    record
                );
                assert!(state(ws.path()).is_none(), "{:?}", state(ws.path()));
                assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
            }
            (planned(&document), document, err)
        };
        let (dry, document, err) = run(true);
        assert_eq!(
            dry,
            expected,
            "{answer} {retire}: {}\n{err}",
            document.to_compact()
        );
        let (deployed, document, err) = run(false);
        assert_eq!(
            deployed,
            dry,
            "{answer} {retire}: {}\n{err}",
            document.to_compact()
        );
    }
}

/// The environment of a GitHub pull request run whose event file, written in
/// *dir*, names pull request *number*.
fn pull_request(dir: &Path, number: u64) -> Vec<(String, String)> {
    let event = dir.join(format!("event-{number}.json"));
    std::fs::write(
        &event,
        format!(
            "{{\"pull_request\": {{\"number\": {number}, \"html_url\": \
             \"https://github.com/o/r/pull/{number}\"}}}}"
        ),
    )
    .unwrap();
    vec![
        ("GITHUB_ACTIONS".to_owned(), "true".to_owned()),
        ("GITHUB_EVENT_NAME".to_owned(), "pull_request".to_owned()),
        (
            "GITHUB_EVENT_PATH".to_owned(),
            event.to_str().unwrap().to_owned(),
        ),
    ]
}

/// [`RUN`] as pull request *number*'s run.
fn pull_request_run(stand: &Stand, ws: &Path, number: u64) -> (i32, Json, String) {
    let events = tempfile::tempdir().unwrap();
    let env = pull_request(events.path(), number);
    let pairs: Vec<(&str, &str)> = env
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    json_run_with_env(stand, ws, &[], &pairs)
}

/// The tenant's macros inflight record, parsed, if there is one.
fn macros_record(ws: &Path) -> Option<Value> {
    let text = std::fs::read_to_string(ws.join(INFLIGHT)).ok()?;
    Some(serde_json::from_str(&text).unwrap())
}

/// The numbers of the changes that hold the record's macro `noisy`.
fn holders(record: &Value) -> Vec<u64> {
    record["entries"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == "noisy")
        .unwrap()["changes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|change| change["number"].as_u64().unwrap())
        .collect()
}

/// splunk-macros 1.2, "Pull-request staging": a pull request's create is
/// recorded in the tenant's inflight record with its change, never in the
/// state file. A macro it creates is not one it adopted, and is not logged
/// as `splunk_macro_adopted`.
#[test]
fn a_pull_request_run_creates_a_macro_and_records_it_with_its_change() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(OWNED);
    let (code, document, err) = pull_request_run(&stand, ws.path(), 42);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert!(
        writes(&stand)
            .iter()
            .any(|line| line == "POST /servicesNS/nobody/search/configs/conf-macros"),
        "{:?}",
        writes(&stand)
    );
    assert!(state(ws.path()).is_none(), "a pull request writes no state");
    let record = macros_record(ws.path()).unwrap();
    let entry = &record["entries"][0];
    assert_eq!(entry["app"], "search", "{record}");
    assert_eq!(entry["arity"], 0, "{record}");
    assert_eq!(entry["sharing"], "app", "{record}");
    assert!(entry["updated"].is_string(), "{record}");
    assert_eq!(holders(&record), [42]);
    assert!(entry["changes"][0].get("version").is_none(), "{record}");
    assert!(!err.contains("splunk_macro_adopted"), "{err}");
}

/// A rerun, or another change, binds the macro its record names, logs
/// `splunk_macro_adopted` without raising the warning exit, updates it, and
/// lists itself as a holder; the state file is never written.
#[test]
fn a_pull_request_run_binds_the_macro_its_record_names_and_lists_its_change() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    inflight(ws.path());
    let (code, document, err) = pull_request_run(&stand, ws.path(), 42);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    assert!(err.contains("splunk_macro_adopted"), "{err}");
    assert!(state(ws.path()).is_none());
    let record = macros_record(ws.path()).unwrap();
    assert_eq!(holders(&record), [41, 42]);
    assert_ne!(record["entries"][0]["updated"], HELD_UPDATED, "{record}");
}

/// A macro of the identity that neither file names is never taken over: it
/// stays `splunk_macro_name_taken`, and the message says what to do
/// (splunk-macros 1.2, "A fork, or a run that cannot publish the record").
#[test]
fn a_pull_request_never_adopts_an_unrecorded_macro_and_says_what_to_do() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    let (code, document, err) = pull_request_run(&stand, ws.path(), 42);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = first_error(&document);
    assert!(error.starts_with("splunk_macro_name_taken:"), "{error}");
    assert!(error.contains("tenant 'prod'"), "{error}");
    assert!(error.contains("Rerun from a branch"), "{error}");
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
    assert!(macros_record(ws.path()).is_none());
    assert!(state(ws.path()).is_none());
}

/// #4571's review, S3: a run that finds the recorded macro already as the
/// file has it sends nothing, and still lists its change on the record's
/// entry: else closing change 41 would let `retire-staging` delete a macro
/// change 42 still deploys.
#[test]
fn a_pull_request_run_that_leaves_the_recorded_macro_unchanged_still_lists_its_change() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=main");
    let ws = workspace(OWNED);
    inflight(ws.path());
    let (code, document, err) = pull_request_run(&stand, ws.path(), 42);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
    assert!(state(ws.path()).is_none());
    let record = macros_record(ws.path()).unwrap();
    assert_eq!(holders(&record), [41, 42]);
    assert_eq!(record["entries"][0]["updated"], HELD_UPDATED, "{record}");
}

/// An update of the macro the record binds that Splunk refuses lists no
/// change: the run holds nothing it did not write (#4571's review).
#[test]
fn a_pull_request_run_whose_update_fails_does_not_list_its_change() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    stand
        .0
        .lock()
        .unwrap()
        .refuse_update
        .push("noisy".to_owned());
    let ws = workspace(OWNED);
    let record = inflight(ws.path());
    let (code, document, err) = pull_request_run(&stand, ws.path(), 42);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    assert_eq!(
        std::fs::read_to_string(ws.path().join(INFLIGHT)).unwrap(),
        record
    );
    assert!(state(ws.path()).is_none());
}

/// Adds the `PREVIEW`-only tenant `stage`, of `prod`'s instance and app.
fn beside_stage(ws: &Path) {
    let path = ws.join(".opentide/configurations/platforms/splunk.toml");
    let text = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        &path,
        text.replacen(
            MACROS,
            &format!(
                "[[tenants]]\nname = \"stage\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
                 url = \"splunk.invalid\"\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n\n{MACROS}"
            ),
            1,
        ),
    )
    .unwrap();
}

/// `prod`'s state file, naming `noisy`; its text.
fn record_noisy(ws: &Path) -> String {
    let text = serde_json::to_string_pretty(&json!({
        "entries": [{"app": "search", "arity": 0, "name": "noisy", "owner": "nobody",
            "sharing": "app", "updated": HELD_UPDATED}],
        "schema": "splunk.macros.state::1.0",
        "tenant": "prod",
    }))
    .unwrap();
    let folder = ws.join(".opentide/states/splunk-macros");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("prod.json"), &text).unwrap();
    text
}

/// deployment-state 1.46, "What left the file stays for production" (#4632):
/// a pull request with `--retire-definitions` leaves the macro production's
/// state file names, and its dry run says so.
#[test]
fn a_pull_request_does_not_retire_productions_macro() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=main");
    let ws = workspace("");
    let before = record_noisy(ws.path());
    let events = tempfile::tempdir().unwrap();
    let env = pull_request(events.path(), 42);
    let pairs: Vec<(&str, &str)> = env
        .iter()
        .map(|(name, value)| (name.as_str(), value.as_str()))
        .collect();
    let retire = "--retire-definitions";
    let (code, document, err) =
        json_run_with_env(&stand, ws.path(), &[retire, "--dry-run"], &pairs);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let Some(Json::Array(changes)) = document.get("changes") else {
        panic!("{}", document.to_compact())
    };
    assert_eq!(changes.len(), 1, "{}", document.to_compact());
    assert_eq!(changes[0].get("kept"), Some(&Json::Bool(true)));
    let (_, document, err) = json_run_with_env(&stand, ws.path(), &[retire], &pairs);
    assert_eq!(
        results(&document)
            .into_iter()
            .map(|(id, status, _)| (id, status))
            .collect::<Vec<_>>(),
        [("splunk_macro/search/noisy".to_owned(), "skipped".to_owned())],
        "{}\n{err}",
        document.to_compact()
    );
    assert!(err.contains("deployment_state_shard_kept"), "{err}");
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
    let path = ws.path().join(".opentide/states/splunk-macros/prod.json");
    assert_eq!(std::fs::read_to_string(path).unwrap(), before);
}

/// #4633: a pull request through a `PREVIEW`-only tenant of production's
/// instance updates the macro production's state file names, and records it
/// for its own tenant.
#[test]
fn a_pull_request_updates_productions_macro_through_the_staging_tenant() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(&OWNED.replace("[\"prod\"]", "[\"stage\"]"));
    beside_stage(ws.path());
    let before = record_noisy(ws.path());
    let (code, document, err) = pull_request_run(&stand, ws.path(), 42);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    let path = ws.path().join(".opentide/states/splunk-macros/prod.json");
    assert_eq!(std::fs::read_to_string(path).unwrap(), before);
    let text = std::fs::read_to_string(
        ws.path()
            .join(".opentide/inflight/splunk-macros/stage.json"),
    )
    .unwrap();
    assert_eq!(holders(&serde_json::from_str(&text).unwrap()), [42]);
}

/// #4633, the other way: a production run takes over a macro its file defines
/// from the staging tenant's record, and writes it into its state file.
#[test]
fn production_takes_over_the_macro_the_staging_tenant_recorded() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = holding("index=old");
    let ws = workspace(OWNED);
    beside_stage(ws.path());
    let text = inflight(ws.path()).replace("\"prod\"", "\"stage\"");
    std::fs::remove_file(ws.path().join(INFLIGHT)).unwrap();
    let record = ws
        .path()
        .join(".opentide/inflight/splunk-macros/stage.json");
    std::fs::write(&record, &text).unwrap();
    let push = [("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];
    let (code, document, err) = json_run_with_env(&stand, ws.path(), &[], &push);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
    let recorded = state(ws.path()).unwrap();
    assert_eq!(recorded["entries"][0]["name"], "noisy", "{recorded}");
    assert_eq!(std::fs::read_to_string(&record).unwrap(), text);
}

const OTHERS: &str = "[[macros]]\nname = \"noisy\"\ndefinition = 'index=b'\ntenants = [\"prod\"]\n";
const B_STATE: &str = "b/.opentide/states/splunk-macros/prod.json";
const NAMED_BY_B: &str = "the deployment state of the workspace b/ of the repository names it";

/// A repository whose workspaces `a/` and `b/` both define `noisy`, `b/`'s
/// tenant at *url*, and `b/` has deployed it to *stand*.
fn two_workspaces(stand: &Stand, url: &str) -> tempfile::TempDir {
    let top = tempfile::tempdir().unwrap();
    configure(&top.path().join("a"), "splunk.invalid", OWNED);
    configure(&top.path().join("b"), url, OTHERS);
    git(top.path(), &["init", "-q", "-b", "main"]);
    git(top.path(), &["add", "-A"]);
    git(top.path(), &["commit", "-q", "-m", "two workspaces"]);
    let (code, document, err) = json_run(stand, &top.path().join("b"), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    stand.clear();
    top
}

/// The macro was deleted and made again by `b/` since `a/`'s pull request
/// created it: `a/`'s record alone does not overwrite it (#6106).
#[test]
fn a_record_does_not_overwrite_the_macro_another_workspaces_state_names() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    for pull_request in [true, false] {
        let stand = Stand::default();
        let top = two_workspaces(&stand, "splunk.invalid");
        let a = top.path().join("a");
        let record = inflight(&a);
        // The dry run says it from the snapshot, before anything is sent.
        let (code, out, err) = cli(&stand, &a, &["--json", "sync", "splunk"]);
        assert_eq!(code, 0, "{out}{err}");
        let dry = [&["--json"][..], &RUN[..], &["--dry-run"]].concat();
        let (code, out, err) = cli(&stand, &a, &dry);
        assert_eq!(code, 1, "{out}{err}");
        assert!(out.contains(NAMED_BY_B), "{out}");
        std::fs::remove_dir_all(a.join(".opentide/catalogs")).unwrap();
        stand.clear();
        let (code, document, err) = if pull_request {
            pull_request_run(&stand, &a, 41)
        } else {
            json_run(&stand, &a, &[])
        };
        assert_eq!(code, 1, "{}\n{err}", document.to_compact());
        let error = first_error(&document);
        assert!(error.starts_with("splunk_macro_name_taken:"), "{error}");
        assert!(error.contains(NAMED_BY_B), "{error}");
        assert!(!error.contains("delete the macro"), "{error}");
        assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
        assert_eq!(std::fs::read_to_string(a.join(INFLIGHT)).unwrap(), record);
        assert!(state(&a).is_none());
    }
}

/// A macro another workspace has on another backend is not this one.
#[test]
fn a_record_still_overwrites_a_macro_another_backend_has_under_the_name() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let top = two_workspaces(&stand, "other.invalid");
    let a = top.path().join("a");
    inflight(&a);
    let (code, document, err) = pull_request_run(&stand, &a, 41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        writes(&stand),
        ["POST /servicesNS/nobody/search/configs/conf-macros/noisy"]
    );
}

/// A state file of the other workspace that does not read may name it.
#[test]
fn a_record_does_not_overwrite_what_an_unreadable_state_may_name() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let top = two_workspaces(&stand, "splunk.invalid");
    std::fs::write(top.path().join(B_STATE), "{ not a state\n").unwrap();
    let a = top.path().join("a");
    inflight(&a);
    let (code, document, err) = pull_request_run(&stand, &a, 41);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let error = first_error(&document);
    assert!(
        error.contains("the deployment state of the workspace b/ of the repository cannot be read"),
        "{error}"
    );
    assert!(writes(&stand).is_empty(), "{:?}", writes(&stand));
}

/// Both state files name the macro, `a/`'s adopted by hand: a full run of
/// `a/` whose file dropped it does not retire it from the backend `b/` has it
/// on (#6106).
#[test]
fn a_macro_another_workspaces_state_names_is_not_retired() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    for (url, shared) in [("splunk.invalid", true), ("other.invalid", false)] {
        let stand = Stand::default();
        let top = two_workspaces(&stand, url);
        let a = top.path().join("a");
        let adopted = a.join(".opentide/states/splunk-macros/prod.json");
        std::fs::create_dir_all(adopted.parent().unwrap()).unwrap();
        std::fs::copy(top.path().join(B_STATE), &adopted).unwrap();
        set_macros(&a, "");
        let (code, out, err) = cli(&stand, &a, &["--json", "sync", "splunk"]);
        assert_eq!(code, 0, "{out}{err}");
        let (_, document, err) = json_run(&stand, &a, &["--retire-definitions"]);
        assert_eq!(
            stand.stanza("search", "noisy").is_some(),
            shared,
            "{url}: {}\n{err}",
            document.to_compact()
        );
        assert_eq!(state(&a).is_some(), shared, "{url}");
        assert_eq!(
            document.to_compact().contains(NAMED_BY_B),
            shared,
            "{}",
            document.to_compact()
        );
        assert_eq!(err.contains("deployment_state_shard_kept"), shared, "{err}");
    }
}

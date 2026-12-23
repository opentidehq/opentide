//! `opentide drift` and `opentide drift fix` over the search macros of
//! `platforms/splunk.toml` (the kind `splunk_search_macro`, drift 1.15,
//! splunk-macros-1.0 "Drift", #3555), through the command line against the
//! stand-in Splunk tenant of `deploy_splunk_macros.rs` installed as the run's
//! transport: a deployed macro is in sync, a macro changed in Splunk Web is
//! drifted with both values, a stanza gone is missing, an entry never
//! deployed is `not_deployed`, a macro that left the file is noted
//! retirable, and a macro the state does not record (an app's own) is never
//! read. `drift` reads only; `drift fix --to tenant` is a deploy narrowed to
//! the macro, and `--to repository` writes the tenant's values into the
//! entry. A test binary of its own: the transport is the process's while
//! installed.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const TOKEN: &str = "splunk-stand-in-token-0123";

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The stand-in tenant: stanzas by (app, stanza), the requests seen, and
/// the creates it refuses.
#[derive(Clone, Debug, Default)]
struct Stand(Arc<Mutex<Held>>);

#[derive(Debug, Default)]
struct Held {
    stanzas: BTreeMap<(String, String), Value>,
    seen: Vec<String>,
    refuse_create: Vec<String>,
    /// Reads of a stanza answer a `404` that is not Splunk's not-found for
    /// it: the app is gone, the route's failure.
    route_gone: bool,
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
            ) => {
                if held.route_gone {
                    return (
                        404,
                        json!({"messages": [{"type": "ERROR", "text": format!("Application does not exist: {app}")}]}),
                    );
                }
                match held.stanzas.get(&((*app).to_owned(), (*stanza).to_owned())) {
                    Some(entry) => (200, json!({"entry": [entry]})),
                    None => not_found(stanza),
                }
            }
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
    use opentide_cli::logging::Sink;
    use opentide_cli::{Host, run as run_cli};
    let _installed = transport::install(Arc::new(stand.clone()));
    let stderr = Buffer::default();
    let sink: Sink = Arc::new(Mutex::new(stderr.clone()));
    let host = Host {
        version: "0.28.1".into(),
        stdout_tty: false,
        stderr_tty: false,
        log_sink: sink,
        cwd: Some(ws.to_path_buf()),
        width: None,
        interrupt: opentide_cli::app::Interrupt::default(),
    };
    let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("SPLUNK_TOKEN".to_owned(), TOKEN.to_owned())]),
    );
    let code = run_cli(&argv, &env, &host, &mut out, &mut err);
    let text = String::from_utf8(stderr.0.lock().unwrap().clone()).unwrap();
    (
        code,
        output_schema::checked_stdout(String::from_utf8(out).unwrap()),
        text,
    )
}

const MACROS: &str = "# macros\n";

/// A workspace whose Splunk tenant `prod` (app `search`) has *macros*.
fn workspace(macros: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Splunk\"\n\n[[tenants]]\nname = \"prod\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nurl = \"splunk.invalid\"\nport = 8089\n\
             app = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n\n{MACROS}{macros}"
        ),
    )
    .unwrap();
    dir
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
    let mut argv = vec!["--json"];
    argv.extend(RUN);
    argv.extend(extra);
    let (code, out, err) = cli(stand, ws, &argv);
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

impl Stand {
    /// Changes the held stanza as a person in Splunk Web would.
    fn edit(&self, app: &str, stanza: &str, change: impl FnOnce(&mut Value)) {
        let mut held = self.0.lock().unwrap();
        let entry = held
            .stanzas
            .get_mut(&(app.to_owned(), stanza.to_owned()))
            .unwrap();
        change(entry);
        entry["updated"] = json!("2026-12-17T11:00:00+00:00");
    }

    /// A stanza the state does not record: an app's own.
    fn put(&self, app: &str, stanza: &str, definition: &str) {
        let form = BTreeMap::from([("definition".to_owned(), definition.to_owned())]);
        let entry = created(app, stanza, &form, "2026-12-01T00:00:00+00:00");
        self.0
            .lock()
            .unwrap()
            .stanzas
            .insert((app.to_owned(), stanza.to_owned()), entry);
    }

    fn remove(&self, app: &str, stanza: &str) {
        self.0
            .lock()
            .unwrap()
            .stanzas
            .remove(&(app.to_owned(), stanza.to_owned()));
    }

    /// The requests that wrote: anything but a `GET`.
    fn writes(&self) -> Vec<String> {
        self.lines()
            .into_iter()
            .filter(|line| !line.starts_with("GET "))
            .collect()
    }
}

/// `opentide --json drift ...` (or `drift fix ...`) for Splunk's macros.
fn drift(stand: &Stand, ws: &Path, argv: &[&str]) -> (i32, Json, String) {
    let mut full = vec!["--json", "drift"];
    full.extend(argv);
    let (code, out, err) = cli(stand, ws, &full);
    (
        code,
        Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{err}")),
        err,
    )
}

/// The macro findings of a drift document: (stanza, state, the paths that
/// differ, the notes).
fn findings(document: &Json) -> Vec<(String, String, Vec<String>, Vec<String>)> {
    let Some(Json::Array(rows)) = document.get("findings") else {
        return Vec::new();
    };
    let words = |json: Option<&Json>, key: Option<&str>| -> Vec<String> {
        json.and_then(Json::as_array)
            .into_iter()
            .flatten()
            .filter_map(|item| match key {
                Some(key) => item.get(key).and_then(Json::as_str),
                None => item.as_str(),
            })
            .map(str::to_owned)
            .collect()
    };
    rows.iter()
        .filter(|row| row.get("kind").and_then(Json::as_str) == Some("splunk_search_macro"))
        .map(|row| {
            let key = row.get("key").unwrap();
            let name = key.get("name").and_then(Json::as_str).unwrap();
            let arity = key.get("arity").and_then(Json::as_i64).unwrap();
            assert_eq!(key.get("app").and_then(Json::as_str), Some("search"));
            assert_eq!(row.get("platform").and_then(Json::as_str), Some("splunk"));
            assert_eq!(row.get("tenant").and_then(Json::as_str), Some("prod"));
            (
                format!("{name}/{arity}"),
                row.get("state").and_then(Json::as_str).unwrap().to_owned(),
                words(row.get("differences"), Some("path")),
                words(row.get("notes"), None),
            )
        })
        .collect()
}

const KIND: [&str; 2] = ["--kind", "splunk_search_macro"];

/// A workspace whose macros of [`CHAIN`] are deployed to the stand-in.
fn deployed(stand: &Stand) -> tempfile::TempDir {
    let ws = workspace(CHAIN);
    let (code, document, err) = json_run(stand, ws.path(), &[]);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(results(&document).len(), 2);
    assert!(state(ws.path()).is_some());
    stand.clear();
    ws
}

#[test]
fn deployed_macros_are_in_sync_and_drift_reads_only_the_recorded_ones() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    // An app's own macro, which the state does not record, on the tenant.
    stand.put("search", "app_own", "index=_internal");
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let summary = document.get("summary").unwrap();
    assert_eq!(summary.get("objects"), Some(&Json::from(2_usize)));
    assert_eq!(summary.get("in_sync"), Some(&Json::from(2_usize)));
    // In sync is not listed.
    assert!(findings(&document).is_empty());
    // Read only, and only the recorded stanzas, each in its app.
    let mut lines = stand.lines();
    lines.sort();
    assert_eq!(
        lines,
        [
            "GET /servicesNS/nobody/search/configs/conf-macros/inner",
            "GET /servicesNS/nobody/search/configs/conf-macros/outer%281%29",
        ]
    );
    // Splunk registers the kind.
    let platforms = document.get("platforms").and_then(Json::as_array).unwrap();
    let kinds = platforms[0].get("kinds").unwrap();
    assert_eq!(
        kinds.to_compact(),
        r#"["splunk_search_macro"]"#,
        "{}",
        document.to_compact()
    );
}

#[test]
fn a_macro_changed_by_hand_is_drifted_and_a_stanza_gone_is_missing() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    stand.edit("search", "outer(1)", |entry| {
        entry["content"]["definition"] = json!("`inner` user=\"$u$\" | head 5");
        entry["acl"]["sharing"] = json!("global");
    });
    stand.remove("search", "inner");
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(
        document
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str),
        Some("drift_found")
    );
    let mut found = findings(&document);
    found.sort();
    assert_eq!(
        found,
        [
            ("inner/0".into(), "missing".into(), vec![], vec![]),
            (
                "outer/1".into(),
                "drifted".into(),
                vec!["definition".to_owned(), "sharing".to_owned()],
                vec![]
            ),
        ]
    );
    // Both values, as the report shows them.
    let rows = document.get("findings").and_then(Json::as_array).unwrap();
    let outer = rows
        .iter()
        .find(|row| row.get("state").and_then(Json::as_str) == Some("drifted"))
        .unwrap();
    let difference = &outer.get("differences").and_then(Json::as_array).unwrap()[0];
    assert_eq!(
        difference.get("expected").and_then(Json::as_str),
        Some("`inner` user=\"$u$\"")
    );
    assert_eq!(
        difference.get("observed").and_then(Json::as_str),
        Some("`inner` user=\"$u$\" | head 5")
    );
    // Both fields write back to the entry, so each is expressible (#4031's
    // regression: every difference said `false`).
    for difference in outer.get("differences").and_then(Json::as_array).unwrap() {
        assert_eq!(
            difference.get("expressible"),
            Some(&Json::Bool(true)),
            "{}",
            difference.to_compact()
        );
    }
    assert!(stand.writes().is_empty(), "{:?}", stand.writes());
}

#[test]
fn an_entry_never_deployed_and_a_macro_that_left_the_file_are_not_drift() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    // `outer` leaves the file; a new entry is not yet deployed.
    set_macros(
        ws.path(),
        "[[macros]]\nname = \"inner\"\ndefinition = 'index=main'\nsharing = \"global\"\n\
         tenants = [\"prod\"]\n\n[[macros]]\nname = \"fresh\"\ndefinition = 'index=x'\n\
         tenants = [\"prod\"]\n",
    );
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    // `not_deployed` is drift: the tenant does not hold what the file says.
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let mut found = findings(&document);
    found.sort();
    assert_eq!(
        found,
        [
            ("fresh/0".into(), "not_deployed".into(), vec![], vec![]),
            (
                "outer/1".into(),
                "in_sync".into(),
                vec![],
                vec!["splunk_macro_retirable".to_owned()]
            ),
        ]
    );
    // Neither is read.
    assert_eq!(
        stand.lines(),
        ["GET /servicesNS/nobody/search/configs/conf-macros/inner"]
    );
}

#[test]
fn a_fix_toward_the_tenant_deploys_the_macro_alone() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    stand.edit("search", "outer(1)", |entry| {
        entry["content"]["description"] = json!("Changed in Splunk Web.");
    });
    let mut argv = vec!["fix", "--to", "tenant"];
    argv.extend(KIND);
    // The dry run writes nothing.
    let (code, document, err) = drift(&stand, ws.path(), &argv);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        document.get("status").and_then(Json::as_str),
        Some("planned")
    );
    assert!(stand.writes().is_empty(), "{:?}", stand.writes());
    stand.clear();
    argv.push("--yes");
    let (code, document, err) = drift(&stand, ws.path(), &argv);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let fixes = document.get("fixes").and_then(Json::as_array).unwrap();
    assert_eq!(fixes.len(), 1, "{}", document.to_compact());
    let fix = &fixes[0];
    assert_eq!(
        fix.get("kind").and_then(Json::as_str),
        Some("splunk_search_macro")
    );
    assert_eq!(fix.get("action").and_then(Json::as_str), Some("deploy"));
    assert_eq!(fix.get("result").and_then(Json::as_str), Some("applied"));
    assert_eq!(fix.get("direction").and_then(Json::as_str), Some("tenant"));
    let rows = fix.get("deploy").and_then(Json::as_array).unwrap();
    assert_eq!(
        rows[0].get("id").and_then(Json::as_str),
        Some("splunk_macro/search/outer(1)")
    );
    // Only the drifted macro was written: its update, not `inner`.
    assert_eq!(
        stand.writes(),
        ["POST /servicesNS/nobody/search/configs/conf-macros/outer%281%29"]
    );
    assert_eq!(
        stand.stanza("search", "outer(1)").unwrap()["content"]["description"],
        json!("Outer.")
    );
    // And the next comparison finds it in sync.
    let (code, document, _) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 0, "{}", document.to_compact());
}

#[test]
fn a_fix_toward_the_repository_writes_the_tenants_values_into_the_entry() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    stand.edit("search", "outer(1)", |entry| {
        entry["content"]["description"] = json!("Kept from Splunk Web.");
        entry["content"]["args"] = json!("user");
        entry["content"]["definition"] = json!("`inner` user=\"$user$\"");
    });
    let file = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let before = std::fs::read_to_string(&file).unwrap();
    let mut argv = vec!["fix", "--to", "repository", "--yes"];
    argv.extend(KIND);
    let (code, document, err) = drift(&stand, ws.path(), &argv);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let fix = &document.get("fixes").and_then(Json::as_array).unwrap()[0];
    assert_eq!(fix.get("action").and_then(Json::as_str), Some("write_back"));
    assert_eq!(fix.get("result").and_then(Json::as_str), Some("applied"));
    let after = std::fs::read_to_string(&file).unwrap();
    assert!(
        after.contains("description = \"Kept from Splunk Web.\""),
        "{after}"
    );
    assert!(after.contains("args = [\"user\"]"), "{after}");
    assert!(
        after.contains("definition = '`inner` user=\"$user$\"'"),
        "{after}"
    );
    // The other entry and the tenant are as they were.
    let (head, _) = before.split_once("[[macros]]\nname = \"inner\"").unwrap();
    assert!(after.starts_with(head.split("[[macros]]").next().unwrap()));
    assert!(after.contains(
        "[[macros]]\nname = \"inner\"\ndefinition = 'index=main'\nsharing = \"global\"\n"
    ));
    // Nothing was sent to the tenant, and the next comparison is in sync.
    assert!(stand.writes().is_empty(), "{:?}", stand.writes());
    let (code, document, _) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 0, "{}", document.to_compact());
}

#[test]
fn a_stanza_disabled_by_hand_is_not_written_back() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    stand.edit("search", "inner", |entry| {
        entry["content"]["disabled"] = json!("1");
    });
    let mut argv = vec!["fix", "--to", "repository", "--yes"];
    argv.extend(KIND);
    let (code, document, err) = drift(&stand, ws.path(), &argv);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let fix = &document.get("fixes").and_then(Json::as_array).unwrap()[0];
    assert_eq!(
        fix.get("result").and_then(Json::as_str),
        Some("not_expressible")
    );
    assert_eq!(
        fix.get("reason_code").and_then(Json::as_str),
        Some("follows_enabled")
    );
}

#[test]
fn the_kind_is_accepted_and_a_kind_named_macro_is_a_usage_error() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace(CHAIN);
    let (code, document, _) = drift(&stand, ws.path(), &["--kind", "macro"]);
    assert_eq!(code, 2, "{}", document.to_compact());
    let message = document
        .get("failure")
        .and_then(|failure| failure.get("message"))
        .and_then(Json::as_str)
        .unwrap();
    assert!(message.contains("splunk_search_macro"), "{message}");
}

/// The `unreadable` macro findings of a drift document: (tenant, reason).
fn unreadable(document: &Json) -> Vec<(String, String)> {
    let Some(Json::Array(rows)) = document.get("findings") else {
        return Vec::new();
    };
    rows.iter()
        .filter(|row| row.get("kind").and_then(Json::as_str) == Some("splunk_search_macro"))
        .filter(|row| row.get("state").and_then(Json::as_str) == Some("unreadable"))
        .map(|row| {
            (
                row.get("tenant").and_then(Json::as_str).unwrap().to_owned(),
                row.get("reason").and_then(Json::as_str).unwrap().to_owned(),
            )
        })
        .collect()
}

#[test]
fn a_state_file_or_a_macro_file_the_plan_refuses_is_unreadable_not_skipped() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    // A state file out of shape: the plan has nothing for the tenant.
    let path = ws.path().join(".opentide/states/splunk-macros/prod.json");
    let kept = std::fs::read(&path).unwrap();
    std::fs::write(&path, "{ not json").unwrap();
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(
        document.get("status").and_then(Json::as_str),
        Some("failed")
    );
    assert_eq!(
        document
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str),
        Some("drift_incomplete")
    );
    let found = unreadable(&document);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, "prod");
    assert!(
        found[0].1.starts_with("deployment_state_shape: "),
        "{}",
        found[0].1
    );
    assert!(stand.lines().is_empty(), "{:?}", stand.lines());
    // A file entry that breaks a constraint: nothing is planned anywhere.
    std::fs::write(&path, kept).unwrap();
    set_macros(
        ws.path(),
        "[[macros]]\nname = \"bad\"\ndefinition = 'index=a ('\ntenants = [\"prod\"]\n",
    );
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let found = unreadable(&document);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].1.starts_with("splunk_macro_definition: "),
        "{}",
        found[0].1
    );
}

#[test]
fn a_404_that_is_not_the_stanzas_not_found_is_the_route_and_not_reached() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = deployed(&stand);
    stand.0.lock().unwrap().route_gone = true;
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let mut found = findings(&document);
    found.sort();
    let states: Vec<&str> = found.iter().map(|row| row.1.as_str()).collect();
    assert_eq!(states, ["not_reached", "not_reached"], "{found:?}");
    // The route's failure ends the reads of the tenant: one read only.
    assert_eq!(stand.lines().len(), 1, "{:?}", stand.lines());
}

/// deployment-state "Drift": on a tenant that only pull requests reach, the
/// macros inflight record is the tenant's state, read as a pull-request run
/// reads it: a macro it records is compared, not `not_deployed`. A tenant
/// that accepts `RELEASE` keeps its state in the state file alone.
#[test]
fn on_a_preview_only_tenant_drift_reads_the_macros_the_inflight_record_holds() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let record = fresh_record();
    for (strategies, read) in [
        ("[\"PREVIEW\"]", true),
        ("[\"PREVIEW\", \"RELEASE\"]", false),
    ] {
        let stand = Stand::default();
        stand.put("search", "fresh", "index=x");
        let (ws, path) = with_record(strategies, &record);
        let (code, document, err) = drift(&stand, ws.path(), &KIND);
        if read {
            assert_eq!(code, 0, "{}\n{err}", document.to_compact());
            assert!(findings(&document).is_empty(), "{}", document.to_compact());
            assert_eq!(
                stand.lines(),
                ["GET /servicesNS/nobody/search/configs/conf-macros/fresh"]
            );
        } else {
            assert_eq!(
                findings(&document),
                [("fresh/0".into(), "not_deployed".into(), vec![], vec![])],
                "{strategies}"
            );
            assert!(stand.lines().is_empty(), "{:?}", stand.lines());
        }
        assert!(state(ws.path()).is_none());
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            record,
            "never written"
        );
    }
}

/// `fresh`, defined as `index=x` on `prod`.
const FRESH: &str = "[[macros]]\nname = \"fresh\"\ndefinition = 'index=x'\ntenants = [\"prod\"]\n";

/// A workspace holding [`FRESH`] on `prod` with *strategies*, and *record* as
/// the tenant's macros inflight record; the record's path.
fn with_record(strategies: &str, record: &str) -> (tempfile::TempDir, std::path::PathBuf) {
    let ws = workspace(FRESH);
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/splunk.toml");
    let toml = std::fs::read_to_string(&config).unwrap().replace(
        "strategies = [\"PREVIEW\", \"RELEASE\"]",
        &format!("strategies = {strategies}"),
    );
    std::fs::write(&config, toml).unwrap();
    let path = ws.path().join(".opentide/inflight/splunk-macros/prod.json");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, record).unwrap();
    (ws, path)
}

/// The macros inflight record that lists `fresh`, staged by change 41.
fn fresh_record() -> String {
    serde_json::to_string_pretty(&json!({
        "entries": [{
            "app": "search",
            "arity": 0,
            "changes": [{
                "number": 41,
                "platform": "github",
                "recorded_at": "2026-12-21T10:15:00+00:00",
                "url": "https://github.com/o/r/pull/41",
            }],
            "name": "fresh",
            "owner": "nobody",
            "sharing": "app",
            "updated": "2026-12-01T00:00:00+00:00",
        }],
        "schema": "splunk.macros.inflight::1.0",
        "tenant": "prod",
    }))
    .unwrap()
}

/// #4571's review, S1: a macro only the inflight record binds on a
/// `PREVIEW`-only tenant is a pull request's staging copy: `drift fix --to
/// tenant` reports it, and writes nothing.
#[test]
fn drift_fix_only_reports_a_macro_the_inflight_record_alone_binds() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    stand.put("search", "fresh", "index=changed");
    let record = fresh_record();
    let (ws, path) = with_record("[\"PREVIEW\"]", &record);
    let (code, document, err) = drift(&stand, ws.path(), &KIND);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    let found = findings(&document);
    assert_eq!(found.len(), 1, "{}", document.to_compact());
    assert_eq!(found[0].1, "drifted");
    assert_eq!(found[0].3, ["inflight_record_staged"]);
    let mut argv = vec!["fix", "--to", "tenant", "--yes"];
    argv.extend(KIND);
    let (code, document, err) = drift(&stand, ws.path(), &argv);
    assert_ne!(code, 0, "{}\n{err}", document.to_compact());
    let fixes = document.get("fixes").and_then(Json::as_array).unwrap();
    assert_eq!(fixes.len(), 1, "{}", document.to_compact());
    assert_eq!(
        fixes[0].get("result").and_then(Json::as_str),
        Some("reported")
    );
    assert_eq!(
        fixes[0].get("reason_code").and_then(Json::as_str),
        Some("held_by_inflight_record")
    );
    assert!(stand.writes().is_empty(), "{:?}", stand.writes());
    assert!(state(ws.path()).is_none());
    assert_eq!(std::fs::read_to_string(&path).unwrap(), record);
}

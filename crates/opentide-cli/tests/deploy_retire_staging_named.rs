//! `opentide deploy retire-staging` on the name-keyed records end to end
//! (deployment-state "Name-keyed state in pull requests"): a git workspace
//! at its default-branch tip, a Sysdig Falco record and a Splunk macros
//! record, and one stand-in transport answering both tenants.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use isolate::git;

use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::commands::Report;
use opentide_cli::commands::deploy_retire_staging::{Args, Context, report};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::logging::{Config, LogLayer, subscriber};
use opentide_cli::redact::Redactor;
use opentide_cli::render::text::Colour;
use opentide_connectors::Registry;
use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

type Answer = dyn Fn(&str, &str) -> (u16, Value) + Send + Sync;

/// A stand-in for both tenants: *answer* by method and path (query
/// included), and what it was asked, as `METHOD path`.
#[derive(Clone)]
struct Stand {
    answer: Arc<Answer>,
    seen: Arc<Mutex<Vec<String>>>,
}

impl Stand {
    fn new(answer: impl Fn(&str, &str) -> (u16, Value) + Send + Sync + 'static) -> Self {
        Self {
            answer: Arc::new(answer),
            seen: Arc::default(),
        }
    }

    fn seen(&self) -> Vec<String> {
        self.seen.lock().unwrap().clone()
    }
}

impl std::fmt::Debug for Stand {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Stand")
    }
}

impl Transport for Stand {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let url = request.url().clone();
        let path = match url.query() {
            Some(query) => format!("{}?{query}", url.path()),
            None => url.path().to_owned(),
        };
        let method = request.method().as_str().to_owned();
        self.seen.lock().unwrap().push(format!("{method} {path}"));
        let (status, body) = (self.answer)(&method, &path);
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

const SYSDIG_MACRO: &str =
    "\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"proc.name = x\"\n";
const SPLUNK_MACRO: &str = "\n[[macros]]\nname = \"corp\"\ndefinition = \"index=main\"\n\
     description = \"Corp.\"\ntenants = [\"lab\"]\n";

/// A workspace whose Sysdig tenant `eu3` and Splunk tenant `lab` take
/// *strategies*, the tip's files defining *sysdig* and *splunk* entries,
/// committed, its `origin/main` at `HEAD`, with *files* (path, text) written
/// before the commit.
fn workspace(
    strategies: &str,
    (sysdig, splunk): (&str, &str),
    files: &[(&str, String)],
) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("sysdig.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Sysdig\"\n\n[[tenants]]\nname = \"eu3\"\n\
             strategies = {strategies}\n[tenants.setup]\nurl = \"https://sysdig.invalid\"\n\
             api_token = \"$SYSDIG_SECURE_API_TOKEN\"\n{sysdig}"
        ),
    )
    .unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Splunk\"\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = {strategies}\n[tenants.setup]\nurl = \"splunk.invalid\"\n\
             app = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n{splunk}"
        ),
    )
    .unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    for (path, text) in files {
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    git(dir.path(), &["init", "-q", "-b", "main"]);
    git(dir.path(), &["add", "-A"]);
    git(dir.path(), &["commit", "-q", "-m", "tip"]);
    git(
        dir.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    dir
}

const FALCO_RECORD: &str = ".opentide/inflight/sysdig-falco/eu3.json";
const MACROS_RECORD: &str = ".opentide/inflight/splunk-macros/lab.json";

fn change(number: u64) -> Value {
    json!({
        "number": number,
        "platform": "github",
        "recorded_at": "2026-12-21T10:15:00+00:00",
        "url": format!("https://github.com/o/r/pull/{number}"),
    })
}

/// A Falco record of *entries* (kind, name, append, id, changes).
fn falco_record(entries: &[(&str, &str, bool, &str, &[u64])]) -> String {
    let entries: Vec<Value> = entries
        .iter()
        .map(|(kind, name, append, id, changes)| {
            json!({
                "append": append,
                "changes": changes.iter().map(|number| change(*number)).collect::<Vec<_>>(),
                "id": id,
                "kind": kind,
                "name": name,
            })
        })
        .collect();
    serde_json::to_string_pretty(&json!({
        "entries": entries,
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap()
}

/// A macros record of *entries* (name, changes), app `search`, no arguments.
fn macros_record(entries: &[(&str, &[u64])]) -> String {
    let entries: Vec<Value> = entries
        .iter()
        .map(|(name, changes)| {
            json!({
                "app": "search",
                "arity": 0,
                "changes": changes.iter().map(|number| change(*number)).collect::<Vec<_>>(),
                "name": name,
                "owner": "nobody",
                "sharing": "app",
            })
        })
        .collect();
    serde_json::to_string_pretty(&json!({
        "entries": entries,
        "schema": "splunk.macros.inflight::1.0",
        "tenant": "lab",
    }))
    .unwrap()
}

fn retire(ws: &Path, stand: &Stand) -> Report {
    retire_in(
        ws,
        stand,
        &[
            ("SYSDIG_SECURE_API_TOKEN", "sysdig-stand-in-token"),
            ("SPLUNK_TOKEN", "splunk-stand-in-token-0123"),
        ],
        &opentide_connectors::builtin(),
        &|| false,
    )
}

/// [`retire`] with the tenants' variables *tokens*, the connectors
/// *registry*, and the run interrupted once *interrupted* says so.
fn retire_in(
    ws: &Path,
    stand: &Stand,
    tokens: &[(&str, &str)],
    registry: &Registry,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> Report {
    let _one = ONE_AT_A_TIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let _installed = transport::install(Arc::new(stand.clone()));
    let mut pairs = vec![("OPENTIDE_DEFAULT_BRANCH", "main")];
    pairs.extend_from_slice(tokens);
    let env = Env::from_pairs(pairs);
    output_schema::checked(report(
        &Args {
            closed_unmerged: vec![41],
            forge: Some("github".to_owned()),
            change_states: None,
        },
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted,
            registry,
            now: "2026-12-22T12:00:00Z".parse().unwrap(),
        },
    ))
}

fn entries<'r>(report: &'r Report, key: &str) -> &'r [Json] {
    match report.outcome.data.get(key) {
        Some(Json::Array(entries)) => entries,
        other => panic!("{key}: {other:?}"),
    }
}

fn field<'j>(entry: &'j Json, key: &str) -> &'j str {
    match entry {
        Json::Object(members) => match members.get(key) {
            Some(Json::Str(text)) => text,
            other => panic!("{key}: {other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

/// `(id, outcome)` of each entry of *report*'s list *key*.
fn outcomes(report: &Report, key: &str) -> Vec<(String, String)> {
    entries(report, key)
        .iter()
        .map(|entry| {
            (
                field(entry, "id").to_owned(),
                field(entry, "outcome").to_owned(),
            )
        })
        .collect()
}

fn pair(id: &str, outcome: &str) -> (String, String) {
    (id.to_owned(), outcome.to_owned())
}

fn not_found() -> (u16, Value) {
    (404, json!({"message": "not found"}))
}

/// A Sysdig entry as `GET` answers it.
fn falco(id: u64, name: &str, append: bool) -> Value {
    json!({"id": id, "name": name, "append": append, "condition": {"condition": "x"}})
}

#[test]
fn a_closed_changes_falco_entries_are_deleted_appends_first() {
    let record = falco_record(&[
        ("list", "l", false, "9", &[41, 42]),
        ("macro", "m", false, "7", &[41]),
        ("macro", "m", true, "8", &[41]),
    ]);
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record)]);
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "m", false)),
        ("GET", "/api/secure/falco/macros/8") => (200, falco(8, "m", true)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => {
            (200, json!([falco(7, "m", false), falco(8, "m", true)]))
        }
        ("DELETE", _) => (200, json!({})),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(
        stand.seen(),
        [
            "GET /api/secure/falco/macros/8",
            "DELETE /api/secure/falco/macros/8",
            "GET /api/secure/falco/macros/7",
            "GET /api/secure/falco/macros/groups?name=m",
            "DELETE /api/secure/falco/macros/7",
        ]
    );
    assert_eq!(
        outcomes(&report, "staging_retired"),
        [pair("8", "deleted"), pair("7", "deleted")]
    );
    let retired = &entries(&report, "staging_retired")[0];
    let Json::Object(members) = retired else {
        panic!()
    };
    assert!(!members.contains_key("object_uuid"));
    assert_eq!(field(retired, "held"), "entry");
    let Some(Json::Object(key)) = members.get("key") else {
        panic!("{retired:?}")
    };
    assert_eq!(key.get("append"), Some(&Json::Bool(true)));
    // Only the list an open change holds is left, held by that change.
    let left: Value =
        serde_json::from_str(&std::fs::read_to_string(ws.path().join(FALCO_RECORD)).unwrap())
            .unwrap();
    assert_eq!(left["entries"].as_array().unwrap().len(), 1);
    assert_eq!(left["entries"][0]["id"], "9");
    assert_eq!(left["entries"][0]["changes"], json!([change(42)]));
}

#[test]
fn a_falco_entry_that_fails_the_ownership_check_is_left_and_forgotten() {
    // Another name under the id; then the tenant's state file names the key.
    let record = falco_record(&[("macro", "m", false, "7", &[41])]);
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record.clone())]);
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "other", false)),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(stand.seen(), ["GET /api/secure/falco/macros/7"]);
    assert_eq!(outcomes(&report, "staging_retired"), [pair("7", "left")]);
    assert!(!ws.path().join(FALCO_RECORD).exists());

    // The state file names the key (under another id), or the id (under
    // another key): either is the tenant's, and nothing is sent.
    for (name, id) in [("m", "70"), ("other", "7")] {
        let state = json!({
            "entries": [{"append": false, "id": id, "kind": "macro", "name": name}],
            "schema": "sysdig.falco.state::1.0",
            "tenant": "eu3",
        });
        let ws = workspace(
            "[\"PREVIEW\"]",
            ("", ""),
            &[
                (FALCO_RECORD, record.clone()),
                (".opentide/states/sysdig-falco/eu3.json", state.to_string()),
            ],
        );
        let stand = Stand::new(|_, _| not_found());
        let report = retire(ws.path(), &stand);
        assert!(stand.seen().is_empty(), "{name}: {:?}", stand.seen());
        let retired = &entries(&report, "staging_retired")[0];
        assert_eq!(field(retired, "reason"), "bound elsewhere", "{name}");
        assert!(!ws.path().join(FALCO_RECORD).exists(), "{name}");
    }
}

/// A displaced id the state file binds again (production deployed it under
/// its key since) is that state's live object: left, and nothing is sent.
#[test]
fn a_displaced_falco_id_the_state_file_binds_again_is_left() {
    let record = serde_json::to_string_pretty(&json!({
        "displaced": [{"append": false, "id": "5", "kind": "macro", "name": "m"}],
        "entries": [],
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap();
    let state = json!({
        "entries": [{"append": false, "id": "5", "kind": "macro", "name": "m"}],
        "schema": "sysdig.falco.state::1.0",
        "tenant": "eu3",
    });
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[
            (FALCO_RECORD, record),
            (".opentide/states/sysdig-falco/eu3.json", state.to_string()),
        ],
    );
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/5") => (200, falco(5, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([falco(5, "m", false)])),
        ("DELETE", "/api/secure/falco/macros/5") => (200, json!({})),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    assert_eq!(outcomes(&report, "staging_retired"), [pair("5", "left")]);
}

/// The fold displaced 5 because the state file holds its key under 9: the
/// key in the state file is no ownership of 5, which is deleted.
#[test]
fn a_displaced_falco_id_is_deleted_though_the_state_file_holds_its_key() {
    let record = serde_json::to_string_pretty(&json!({
        "displaced": [{"append": false, "id": "5", "kind": "macro", "name": "m"}],
        "entries": [],
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap();
    let state = json!({
        "entries": [{"append": false, "id": "9", "kind": "macro", "name": "m"}],
        "schema": "sysdig.falco.state::1.0",
        "tenant": "eu3",
    });
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[
            (FALCO_RECORD, record),
            (".opentide/states/sysdig-falco/eu3.json", state.to_string()),
        ],
    );
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/5") => (200, falco(5, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => {
            (200, json!([falco(5, "m", false), falco(9, "m", false)]))
        }
        ("DELETE", "/api/secure/falco/macros/5") => (200, json!({})),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(
        stand
            .seen()
            .contains(&"DELETE /api/secure/falco/macros/5".to_owned()),
        "{:?}",
        stand.seen()
    );
    assert_eq!(outcomes(&report, "staging_retired"), [pair("5", "deleted")]);
    assert!(!ws.path().join(FALCO_RECORD).exists());
}

#[test]
fn a_key_the_tip_defines_on_a_release_tenant_is_left_to_production() {
    let record = falco_record(&[("macro", "m", false, "7", &[41])]);
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        (SYSDIG_MACRO, ""),
        &[(FALCO_RECORD, record.clone())],
    );
    let stand = Stand::new(|_, _| not_found());
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let retired = &entries(&report, "staging_retired")[0];
    assert_eq!(
        field(retired, "reason"),
        "handed to production: the default branch deploys it"
    );
    // Handed to production (deployment-state 1.40): the record keeps the
    // entry, its list the closed change, for production to bind.
    assert_eq!(
        std::fs::read_to_string(ws.path().join(FALCO_RECORD)).unwrap(),
        record
    );
    // Once production wrote it into the state file, the next retire finds
    // the state file naming it, while the tip still defines it: forgotten,
    // and nothing is sent.
    let state = json!({
        "entries": [{"append": false, "id": "7", "kind": "macro", "name": "m"}],
        "schema": "sysdig.falco.state::1.0",
        "tenant": "eu3",
    });
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        (SYSDIG_MACRO, ""),
        &[
            (FALCO_RECORD, record.clone()),
            (".opentide/states/sysdig-falco/eu3.json", state.to_string()),
        ],
    );
    let stand = Stand::new(|_, _| not_found());
    let report = retire(ws.path(), &stand);
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let retired = &entries(&report, "staging_retired")[0];
    assert_eq!(field(retired, "reason"), "bound elsewhere");
    assert!(!ws.path().join(FALCO_RECORD).exists());
    // A `PREVIEW`-only tenant has no guard: it is deleted.
    let ws = workspace(
        "[\"PREVIEW\"]",
        (SYSDIG_MACRO, ""),
        &[(FALCO_RECORD, record)],
    );
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([falco(7, "m", false)])),
        ("DELETE", _) => (200, json!({})),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(outcomes(&report, "staging_retired"), [pair("7", "deleted")]);
}

#[test]
fn a_refused_falco_delete_keeps_the_entry_and_fails_the_run() {
    let record = falco_record(&[("macro", "m", false, "7", &[41])]);
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record.clone())]);
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([falco(7, "m", false)])),
        ("DELETE", _) => (400, json!({"message": "Undefined macro 'm' used in rule"})),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert_eq!(
        outcomes(&report, "staging_retire_failed"),
        [pair("7", "failed")]
    );
    assert!(
        field(&entries(&report, "staging_retire_failed")[0], "message")
            .starts_with("sysdig_falco_in_use")
    );
    let kept: Value =
        serde_json::from_str(&std::fs::read_to_string(ws.path().join(FALCO_RECORD)).unwrap())
            .unwrap();
    let before: Value = serde_json::from_str(&record).unwrap();
    assert_eq!(kept, before);
}

/// The Splunk stanza `corp` of `search`, `removable` as given.
fn stanza(removable: &str) -> Value {
    json!({"entry": [{
        "name": "corp",
        "updated": "2026-12-21T10:15:00+00:00",
        "content": {"definition": "index=main", "args": "", "iseval": "0", "validation": "",
                    "errormsg": "", "description": "Corp.", "disabled": "0"},
        "acl": {"app": "search", "owner": "nobody", "sharing": "app", "removable": removable,
                "perms": {"read": ["*"], "write": ["admin"]}},
    }]})
}

const STANZA: &str = "/servicesNS/nobody/search/configs/conf-macros/corp";

/// A Splunk stand-in holding `corp` (`removable` as given), whose saved
/// searches are *searches*, deleting as *delete* answers.
fn splunk(removable: &'static str, searches: Value, delete: u16) -> Stand {
    Stand::new(move |method, path| {
        let bare = path.split_once('?').map_or(path, |(bare, _)| bare);
        match (method, bare) {
            ("GET", STANZA) => (200, stanza(removable)),
            ("GET", "/servicesNS/-/-/saved/searches") => (200, searches.clone()),
            ("GET", "/servicesNS/-/-/configs/conf-macros") => (200, json!({"entry": []})),
            ("DELETE", STANZA) => (delete, json!({"entry": []})),
            _ => (
                404,
                json!({"messages": [{"type": "ERROR", "text": "Not Found"}]}),
            ),
        }
    })
}

fn deletes(stand: &Stand) -> usize {
    stand
        .seen()
        .iter()
        .filter(|line| line.starts_with("DELETE"))
        .count()
}

#[test]
fn a_closed_changes_splunk_macro_is_deleted_and_its_record_removed() {
    let record = macros_record(&[("corp", &[41]), ("kept", &[41, 42])]);
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(MACROS_RECORD, record)]);
    let stand = splunk("1", json!({"entry": []}), 200);
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(deletes(&stand), 1, "{:?}", stand.seen());
    assert_eq!(
        outcomes(&report, "staging_retired"),
        [pair("'corp' in app search", "deleted")]
    );
    let left: Value =
        serde_json::from_str(&std::fs::read_to_string(ws.path().join(MACROS_RECORD)).unwrap())
            .unwrap();
    assert_eq!(left["entries"].as_array().unwrap().len(), 1);
    assert_eq!(left["entries"][0]["name"], "kept");
    assert_eq!(left["entries"][0]["changes"], json!([change(42)]));
}

#[test]
fn a_shipped_splunk_macro_is_left_and_a_called_one_kept() {
    let record = macros_record(&[("corp", &[41])]);
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[(MACROS_RECORD, record.clone())],
    );
    let stand = splunk("0", json!({"entry": []}), 200);
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(deletes(&stand), 0);
    assert_eq!(
        outcomes(&report, "staging_retired"),
        [pair("'corp' in app search", "left")]
    );
    assert!(!ws.path().join(MACROS_RECORD).exists());

    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[(MACROS_RECORD, record.clone())],
    );
    let calls = json!({"entry": [{"name": "Use corp", "acl": {"app": "search"},
                                   "content": {"search": "`corp` | stats count"}}]});
    let stand = splunk("1", calls, 200);
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert_eq!(deletes(&stand), 0);
    assert!(
        field(&entries(&report, "staging_retire_failed")[0], "message")
            .starts_with("splunk_macro_in_use")
    );
    assert!(ws.path().join(MACROS_RECORD).exists());
}

#[test]
fn a_splunk_macro_the_tip_defines_on_a_release_tenant_is_left_and_sends_nothing() {
    let record = macros_record(&[("corp", &[41])]);
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        ("", SPLUNK_MACRO),
        &[(MACROS_RECORD, record.clone())],
    );
    let stand = splunk("1", json!({"entry": []}), 200);
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let retired = &entries(&report, "staging_retired")[0];
    assert_eq!(
        field(retired, "reason"),
        "handed to production: the default branch deploys it"
    );
    // Handed to production: the record keeps the macro and its closed change.
    assert_eq!(
        std::fs::read_to_string(ws.path().join(MACROS_RECORD)).unwrap(),
        record
    );
}

#[test]
fn a_preview_only_entry_merged_changes_hold_is_pruned_once_the_tip_drops_it() {
    let mut record: Value = serde_json::from_str(&macros_record(&[("corp", &[40])])).unwrap();
    record["entries"][0]["changes"][0]["merged"] = json!(true);
    let record = serde_json::to_string_pretty(&record).unwrap();
    // The tip still defines it there: kept, nothing sent.
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", SPLUNK_MACRO),
        &[(MACROS_RECORD, record.clone())],
    );
    let stand = splunk("1", json!({"entry": []}), 200);
    let report = retire(ws.path(), &stand);
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    assert!(entries(&report, "staging_retired").is_empty());
    assert!(ws.path().join(MACROS_RECORD).exists());
    // The tip no longer does: pruned.
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(MACROS_RECORD, record)]);
    let stand = splunk("1", json!({"entry": []}), 200);
    let report = retire(ws.path(), &stand);
    assert_eq!(deletes(&stand), 1);
    assert_eq!(
        outcomes(&report, "staging_retired"),
        [pair("'corp' in app search", "deleted")]
    );
    assert!(!ws.path().join(MACROS_RECORD).exists());
}

#[test]
fn an_unreadable_name_keyed_record_fails_the_run_and_sends_nothing() {
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[(FALCO_RECORD, "{\"schema\": \"nope\"}".to_owned())],
    );
    let stand = Stand::new(|_, _| not_found());
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(stand.seen().is_empty());
    let unread = entries(&report, "records_unread");
    assert_eq!(field(&unread[0], "path"), FALCO_RECORD);
}

/// Only a record folder that does not exist holds no record: one that cannot
/// be listed (here a file stands where the folder goes) may hide entries, so
/// the run fails and names it.
#[test]
fn a_record_folder_that_cannot_be_listed_fails_the_run_and_sends_nothing() {
    const FOLDER: &str = ".opentide/inflight/sysdig-falco";
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[(FOLDER, "not a folder".to_owned())],
    );
    let stand = Stand::new(|_, _| not_found());
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(stand.seen().is_empty());
    let unread = entries(&report, "records_unread");
    assert_eq!(field(&unread[0], "path"), FOLDER);
    assert!(
        field(&unread[0], "message").starts_with("cannot be listed ("),
        "{report:?}"
    );
}

#[test]
fn a_splunk_macro_already_gone_is_forgotten_and_an_unread_one_kept() {
    let record = macros_record(&[("corp", &[41])]);
    // Splunk's not-found: nothing to delete, the entry is forgotten.
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[(MACROS_RECORD, record.clone())],
    );
    let stand = Stand::new(|_, _| {
        (
            404,
            json!({"messages": [{"type": "ERROR", "text": "Could not find object id=corp"}]}),
        )
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(deletes(&stand), 0);
    assert_eq!(
        outcomes(&report, "staging_retired"),
        [pair("'corp' in app search", "deleted")]
    );
    assert!(!ws.path().join(MACROS_RECORD).exists());
    // A read that fails is not "missing": the entry is kept, nothing deleted.
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(MACROS_RECORD, record)]);
    let stand = Stand::new(|_, _| {
        (
            500,
            json!({"messages": [{"type": "ERROR", "text": "boom"}]}),
        )
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert_eq!(deletes(&stand), 0);
    assert_eq!(outcomes(&report, "staging_retire_failed").len(), 1);
    assert!(ws.path().join(MACROS_RECORD).exists());
}

#[test]
fn a_falco_entry_sysdig_no_longer_lists_is_forgotten_and_an_unread_one_kept() {
    let record = falco_record(&[("macro", "m", false, "7", &[41])]);
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record.clone())]);
    // A 404, and the name lookup no longer lists the id.
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([])),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(
        stand.seen(),
        [
            "GET /api/secure/falco/macros/7",
            "GET /api/secure/falco/macros/groups?name=m"
        ]
    );
    assert_eq!(outcomes(&report, "staging_retired"), [pair("7", "deleted")]);
    assert!(!ws.path().join(FALCO_RECORD).exists());
    // A 404 the lookup cannot confirm (it 404s too: a wrong base URL) keeps
    // the entry.
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record.clone())]);
    let stand = Stand::new(|_, _| not_found());
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(ws.path().join(FALCO_RECORD).exists());
    // An answer that does not read is a failure, never gone or left.
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record)]);
    let stand = Stand::new(|_, _| (200, json!("not an entry")));
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(!stand.seen().iter().any(|line| line.starts_with("DELETE")));
    assert_eq!(
        outcomes(&report, "staging_retire_failed"),
        [pair("7", "failed")]
    );
    assert!(ws.path().join(FALCO_RECORD).exists());
}

/// Adds the `RELEASE` tenant `production` to both platforms, of the backends
/// `eu3` and `lab` reach; Sysdig's token is *token*, Splunk's app `other`.
fn beside(ws: &Path, token: &str) {
    for (platform, setup) in [
        (
            "sysdig",
            format!("url = \"https://sysdig.invalid\"\napi_token = \"{token}\"\n"),
        ),
        (
            "splunk",
            "url = \"splunk.invalid\"\napp = \"other\"\ntoken = \"$SPLUNK_TOKEN\"\n".to_owned(),
        ),
    ] {
        let config = ws.join(format!(
            ".opentide/configurations/platforms/{platform}.toml"
        ));
        let text = std::fs::read_to_string(&config).unwrap();
        std::fs::write(
            &config,
            format!(
                "{text}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
                 [tenants.setup]\n{setup}"
            ),
        )
        .unwrap();
    }
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "production"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
}

/// #4606: a Falco definition a closed change recorded on a `PREVIEW`-only
/// tenant is left, and forgotten, when a `RELEASE` tenant of the same backend
/// binds it; where the logins do not tell the backends apart, another id
/// there is another definition. One the tip defines there and no state file
/// binds is handed to production, which takes it from the record (#4633),
/// so the record keeps it; where the backends only may be one, production
/// does not take it, and it is deleted.
#[test]
fn a_falco_definition_production_holds_on_a_shared_backend_is_left() {
    const SAME: &str = "$SYSDIG_SECURE_API_TOKEN";
    const UNSET: &str = "$PRODUCTION_TOKEN";
    let on_production = SYSDIG_MACRO.replace("eu3", "production");
    let cases = [
        (SAME, "", Some("7"), true),
        (SAME, "", Some("8"), true),
        (UNSET, "", Some("7"), true),
        (UNSET, on_production.as_str(), Some("8"), false),
        (SAME, on_production.as_str(), Some("7"), true),
        (SAME, on_production.as_str(), None, true),
        (UNSET, on_production.as_str(), None, false),
        (SAME, "", None, false),
    ];
    for (token, defined, bound, left) in cases {
        let case = format!("{token} {bound:?} {}", defined.is_empty());
        let mut files = vec![(
            FALCO_RECORD,
            falco_record(&[("macro", "m", false, "7", &[41])]),
        )];
        if let Some(id) = bound {
            let state = json!({
                "entries": [{"append": false, "id": id, "kind": "macro", "name": "m"}],
                "schema": "sysdig.falco.state::1.0",
                "tenant": "production",
            });
            files.push((
                ".opentide/states/sysdig-falco/production.json",
                state.to_string(),
            ));
        }
        let ws = workspace("[\"PREVIEW\"]", (defined, ""), &files);
        beside(ws.path(), token);
        let stand = Stand::new(|method, path| match (method, path) {
            ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "m", false)),
            ("GET", "/api/secure/falco/macros/groups?name=m") => {
                (200, json!([falco(7, "m", false)]))
            }
            ("DELETE", _) => (200, json!({})),
            _ => not_found(),
        });
        let report = retire(ws.path(), &stand);
        let outcome = if left { "left" } else { "deleted" };
        assert_eq!(
            outcomes(&report, "staging_retired"),
            [pair("7", outcome)],
            "{case}: {report:?}"
        );
        assert_eq!(stand.seen().is_empty(), left, "{case}: {:?}", stand.seen());
        // Only what production has yet to take stays in the record.
        assert_eq!(
            ws.path().join(FALCO_RECORD).exists(),
            left && bound.is_none(),
            "{case}"
        );
    }
}

/// #4606: a Splunk macro is one on its instance and app, so one the state
/// file of a `RELEASE` tenant of the instance names is left and forgotten.
/// One only the tip defines there is handed to production, which takes it
/// from the record (#4633), so the record keeps it; one nothing of
/// production's holds is deleted.
#[test]
fn a_splunk_macro_production_holds_on_the_same_instance_is_left() {
    let on_production = SPLUNK_MACRO.replace("[\"lab\"]", "[\"production\"]\napp = \"search\"");
    for (held, defined, left) in [
        ("corp", on_production.as_str(), true),
        ("another", on_production.as_str(), true),
        ("", on_production.as_str(), true),
        ("another", "", false),
    ] {
        let mut files = vec![(MACROS_RECORD, macros_record(&[("corp", &[41])]))];
        if !held.is_empty() {
            let state = json!({
                "entries": [{"app": "search", "arity": 0, "name": held, "owner": "nobody",
                    "sharing": "app"}],
                "schema": "splunk.macros.state::1.0",
                "tenant": "production",
            });
            files.push((
                ".opentide/states/splunk-macros/production.json",
                state.to_string(),
            ));
        }
        let ws = workspace("[\"PREVIEW\"]", ("", defined), &files);
        beside(ws.path(), "$SYSDIG_SECURE_API_TOKEN");
        let stand = splunk("1", json!({"entry": []}), 200);
        let report = retire(ws.path(), &stand);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(deletes(&stand) == 0, left, "{held}: {report:?}");
        assert_eq!(
            ws.path().join(MACROS_RECORD).exists(),
            left && held != "corp",
            "{held}: {report:?}"
        );
    }
}

/// Two entries of one tenant, both held by the closed change.
fn two_of_each() -> (String, String) {
    (
        falco_record(&[
            ("macro", "m", false, "7", &[41]),
            ("macro", "n", false, "8", &[41]),
        ]),
        macros_record(&[("corp", &[41]), ("kept", &[41])]),
    )
}

/// The report's `message` of each failed entry.
fn failures(report: &Report) -> Vec<&str> {
    entries(report, "staging_retire_failed")
        .iter()
        .map(|entry| field(entry, "message"))
        .collect()
}

fn assert_untouched(ws: &Path, records: &[(&str, &str)]) {
    for (path, text) in records {
        assert_eq!(
            std::fs::read_to_string(ws.join(path)).unwrap(),
            *text,
            "{path}"
        );
    }
}

/// What the tip defines on a `RELEASE` tenant is production's: where the
/// definitions file does not read, that cannot be told, so nothing is sent
/// and the record is named.
#[test]
fn definitions_that_do_not_read_keep_the_record_and_send_nothing() {
    let record = falco_record(&[("macro", "m", false, "7", &[41])]);
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        (
            "\n[[macros]]\nname = \"first\"\nbogus = 1\n\n[[macros]]\nname = \"second\"\nother = 2\n",
            "",
        ),
        &[(FALCO_RECORD, record.clone())],
    );
    let stand = Stand::new(|_, _| not_found());
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    assert!(entries(&report, "staging_retired").is_empty());
    let unread = entries(&report, "records_unread");
    assert_eq!(field(&unread[0], "path"), FALCO_RECORD);
    let message = field(&unread[0], "message");
    assert!(
        message.starts_with("the tip's file cannot be read: "),
        "{message}"
    );
    // Both entries' faults, one line: the second follows the first's last.
    assert!(
        message.contains("`bogus`") && message.contains("`other`"),
        "{message}"
    );
    assert!(message.contains("enabled; [[macros]] needs"), "{message}");
    assert_untouched(ws.path(), &[(FALCO_RECORD, &record)]);
}

/// A state file that does not read may own any entry of its record.
#[test]
fn a_state_file_that_does_not_read_keeps_its_record_and_sends_nothing() {
    let (falco_text, macros_text) = two_of_each();
    for (state, record, text) in [
        (
            ".opentide/states/sysdig-falco/eu3.json",
            FALCO_RECORD,
            &falco_text,
        ),
        (
            ".opentide/states/splunk-macros/lab.json",
            MACROS_RECORD,
            &macros_text,
        ),
    ] {
        let ws = workspace(
            "[\"PREVIEW\"]",
            ("", ""),
            &[(record, text.clone()), (state, "{not json".to_owned())],
        );
        let stand = Stand::new(|_, _| not_found());
        let report = retire(ws.path(), &stand);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
        assert!(stand.seen().is_empty(), "{:?}", stand.seen());
        assert!(entries(&report, "staging_retired").is_empty());
        let unread = entries(&report, "records_unread");
        assert_eq!(unread.len(), 1, "{report:?}");
        assert_eq!(field(&unread[0], "path"), record);
        assert!(
            field(&unread[0], "message").contains("cannot be read"),
            "{report:?}"
        );
        assert_untouched(ws.path(), &[(record, text)]);
    }
}

#[test]
fn a_splunk_macro_the_state_file_names_is_left_and_sends_nothing() {
    let state = json!({
        "entries": [{"app": "search", "arity": 0, "name": "corp", "owner": "nobody",
            "sharing": "app", "updated": "2026-12-21T10:15:00+00:00"}],
        "schema": "splunk.macros.state::1.0",
        "tenant": "lab",
    });
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[
            (MACROS_RECORD, macros_record(&[("corp", &[41])])),
            (".opentide/states/splunk-macros/lab.json", state.to_string()),
        ],
    );
    let stand = splunk("1", json!({"entry": []}), 200);
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let retired = &entries(&report, "staging_retired")[0];
    assert_eq!(field(retired, "reason"), "bound elsewhere");
}

#[test]
fn a_duplicate_falco_id_is_deleted_and_reported_as_one() {
    let record = serde_json::to_string_pretty(&json!({
        "duplicates": [{"append": false, "id": "5", "kind": "macro", "name": "m"}],
        "entries": [],
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap();
    let ws = workspace("[\"PREVIEW\"]", ("", ""), &[(FALCO_RECORD, record)]);
    let stand = Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/5") => (200, falco(5, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([falco(5, "m", false)])),
        ("DELETE", "/api/secure/falco/macros/5") => (200, json!({})),
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(outcomes(&report, "staging_retired"), [pair("5", "deleted")]);
    assert_eq!(
        field(&entries(&report, "staging_retired")[0], "held"),
        "duplicates"
    );
}

/// A change that merged is not closed without merging: its entry is kept for
/// the production run, and the run says so.
#[test]
fn a_change_recorded_as_merged_is_kept_and_logged() {
    let merged = |text: String| {
        let mut record: Value = serde_json::from_str(&text).unwrap();
        record["entries"][0]["changes"][0]["merged"] = json!(true);
        serde_json::to_string_pretty(&record).unwrap()
    };
    let falco_text = merged(falco_record(&[("macro", "m", false, "7", &[41])]));
    let macros_text = merged(macros_record(&[("corp", &[41])]));
    let ws = workspace(
        "[\"PREVIEW\"]",
        (SYSDIG_MACRO, SPLUNK_MACRO),
        &[
            (FALCO_RECORD, falco_text.clone()),
            (MACROS_RECORD, macros_text.clone()),
        ],
    );
    let stand = Stand::new(|_, _| not_found());
    let written = Lines::default();
    // These are `info` lines, which a run writes under `--debug`.
    let layer = LogLayer::new(
        Config {
            debug: true,
            quiet: false,
            json_lines: true,
            colour: Colour::None,
        },
        Arc::new(Mutex::new(written.clone())),
        Redactor::new(Vec::new(), Vec::new()),
        || "12:00:00".to_owned(),
    );
    let report = tracing::subscriber::with_default(subscriber(layer), || retire(ws.path(), &stand));
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let log = String::from_utf8(written.0.lock().unwrap().clone()).unwrap();
    let logged: Vec<Value> = log
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .filter(|line: &Value| line.to_string().contains("staging_change_merged"))
        .collect();
    assert_eq!(logged.len(), 2, "{log}");
    for (line, (platform, tenant)) in logged.iter().zip([("sysdig", "eu3"), ("splunk", "lab")]) {
        assert_eq!(line["platform"], platform, "{line}");
        assert_eq!(line["tenant"], tenant, "{line}");
        assert_eq!(line["change"], 41, "{line}");
    }
}

/// The log's bytes.
#[derive(Clone, Default)]
struct Lines(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Lines {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// With no connector, an interrupt or no way to sign in, every entry fails
/// unsent and stays in its record.
#[test]
fn an_entry_that_cannot_be_sent_fails_and_stays_recorded() {
    let (falco_text, macros_text) = two_of_each();
    let records = [
        (FALCO_RECORD, falco_text.as_str()),
        (MACROS_RECORD, macros_text.as_str()),
    ];
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &records.map(|(path, text)| (path, text.to_owned())),
    );
    let tokens = [
        ("SYSDIG_SECURE_API_TOKEN", "sysdig-stand-in-token"),
        ("SPLUNK_TOKEN", "splunk-stand-in-token-0123"),
    ];
    let stand = Stand::new(|_, _| not_found());
    let run = |tokens: &[(&str, &str)], registry: &Registry, interrupted: bool| {
        let report = retire_in(ws.path(), &stand, tokens, registry, &|| interrupted);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
        assert!(stand.seen().is_empty(), "{:?}", stand.seen());
        assert_untouched(ws.path(), &records);
        report
    };
    let report = run(&tokens, &Registry::new(), false);
    assert_eq!(
        failures(&report),
        [
            "no Sysdig connector",
            "no Sysdig connector",
            "no Splunk connector",
            "no Splunk connector"
        ]
    );
    let report = run(&tokens, &opentide_connectors::builtin(), true);
    assert_eq!(failures(&report), ["interrupted"; 4]);
    let report = run(&[], &opentide_connectors::builtin(), false);
    let failed = failures(&report);
    assert_eq!(failed.len(), 4, "{report:?}");
    assert!(
        failed[0].contains("SYSDIG_SECURE_API_TOKEN") && failed[2].contains("SPLUNK_TOKEN"),
        "{failed:?}"
    );
}

/// A tenant that refuses the sign-in is asked once: its other entries fail
/// unsent, and both records stay as they were.
#[test]
fn a_tenant_that_refuses_the_sign_in_is_asked_no_more() {
    let (falco_text, macros_text) = two_of_each();
    let records = [
        (FALCO_RECORD, falco_text.as_str()),
        (MACROS_RECORD, macros_text.as_str()),
    ];
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &records.map(|(path, text)| (path, text.to_owned())),
    );
    // Assumed: the body of a refused token; the status is what counts.
    let stand = Stand::new(|_, _| (401, json!({"message": "Unauthorized"})));
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    let seen = stand.seen();
    assert_eq!(seen.len(), 2, "one request a tenant: {seen:?}");
    let failed = failures(&report);
    assert_eq!(failed.len(), 4, "{report:?}");
    assert!(
        failed[0].contains("401") && failed[2].contains("401"),
        "{failed:?}"
    );
    assert_eq!(failed[0], failed[1]);
    assert_eq!(failed[2], failed[3]);
    assert_untouched(ws.path(), &records);
}

#[test]
fn a_name_keyed_record_that_cannot_be_written_is_named_and_fails_the_run() {
    let ws = workspace(
        "[\"PREVIEW\"]",
        ("", ""),
        &[(
            FALCO_RECORD,
            falco_record(&[("macro", "m", false, "7", &[41])]),
        )],
    );
    // While Sysdig deletes the macro, a folder takes the record's place.
    let record = ws.path().join(FALCO_RECORD);
    let replaced = record.clone();
    let stand = Stand::new(move |method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([falco(7, "m", false)])),
        ("DELETE", _) => {
            std::fs::remove_file(&replaced).unwrap();
            std::fs::create_dir(&replaced).unwrap();
            std::fs::write(replaced.join("in-the-way"), "").unwrap();
            (200, json!({}))
        }
        _ => not_found(),
    });
    let report = retire(ws.path(), &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert_eq!(outcomes(&report, "staging_retired"), [pair("7", "deleted")]);
    let unread = entries(&report, "records_unread");
    assert_eq!(field(&unread[0], "path"), FALCO_RECORD);
    let message = field(&unread[0], "message");
    assert!(message.starts_with("could not be written ("), "{message}");
    assert!(entries(&report, "removed").is_empty(), "{report:?}");
}

const B_SPLUNK_STATE: &str = "b/.opentide/states/splunk-macros/lab.json";
const B_FALCO_STATE: &str = "b/.opentide/states/sysdig-falco/eu3.json";

/// A repository at its default-branch tip with the workspaces `a/`, whose
/// records hold the macro `corp` and the Falco macro `m` (id 7) and list `l`
/// (a displaced id 5) for pull request 41, and `b/`, whose Splunk tenant is
/// at *url* in the app `other`, with *files* written before the commit.
fn two_workspaces(url: &str, files: &[(&str, String)]) -> tempfile::TempDir {
    let top = tempfile::tempdir().unwrap();
    for (at, url, app) in [("a", "splunk.invalid", "search"), ("b", url, "other")] {
        let made = workspace("[\"PREVIEW\"]", ("", ""), &[]);
        std::fs::remove_dir_all(made.path().join(".git")).unwrap();
        let splunk = made
            .path()
            .join(".opentide/configurations/platforms/splunk.toml");
        let text = std::fs::read_to_string(&splunk)
            .unwrap()
            .replace("splunk.invalid", url)
            .replace("app = \"search\"", &format!("app = \"{app}\""));
        std::fs::write(splunk, text).unwrap();
        std::fs::rename(made.path(), top.path().join(at)).unwrap();
    }
    let falco = serde_json::to_string_pretty(&json!({
        "displaced": [{"append": false, "id": "5", "kind": "list", "name": "l"}],
        "entries": [{"append": false, "changes": [change(41)], "id": "7", "kind": "macro",
                     "name": "m"}],
        "schema": "sysdig.falco.inflight::1.0",
        "tenant": "eu3",
    }))
    .unwrap();
    let records = [
        (
            format!("a/{MACROS_RECORD}"),
            macros_record(&[("corp", &[41])]),
        ),
        (format!("a/{FALCO_RECORD}"), falco),
    ];
    let files = files
        .iter()
        .map(|(path, text)| ((*path).to_owned(), text.clone()));
    for (path, text) in records.into_iter().chain(files) {
        let path = top.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    git(top.path(), &["init", "-q", "-b", "main"]);
    git(top.path(), &["add", "-A"]);
    git(top.path(), &["commit", "-q", "-m", "tip"]);
    git(
        top.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    top
}

/// `b/`'s state files naming `corp`, `m` (id 7) and the list (id 5).
fn theirs() -> [(&'static str, String); 2] {
    let splunk = json!({
        "entries": [{"app": "search", "arity": 0, "name": "corp", "owner": "nobody",
                     "sharing": "app"}],
        "schema": "splunk.macros.state::1.0",
        "tenant": "lab",
    });
    let falco = json!({
        "entries": [
            {"append": false, "id": "5", "kind": "list", "name": "l"},
            {"append": false, "id": "7", "kind": "macro", "name": "m"},
        ],
        "schema": "sysdig.falco.state::1.0",
        "tenant": "eu3",
    });
    [
        (B_SPLUNK_STATE, splunk.to_string()),
        (B_FALCO_STATE, falco.to_string()),
    ]
}

/// Both tenants, holding everything the records name.
fn holding_all() -> Stand {
    Stand::new(|method, path| match (method, path) {
        ("GET", "/api/secure/falco/macros/7") => (200, falco(7, "m", false)),
        ("GET", "/api/secure/falco/macros/groups?name=m") => (200, json!([falco(7, "m", false)])),
        ("GET", "/api/secure/falco/lists/5") => (200, falco(5, "l", false)),
        ("GET", "/api/secure/falco/lists/groups?name=l") => (200, json!([falco(5, "l", false)])),
        ("DELETE", _) => (200, json!({})),
        _ => not_found(),
    })
}

/// A name-keyed object another workspace's state names on the same backend is
/// bound elsewhere, whatever app its tenant has (#6106).
#[test]
fn what_another_workspaces_state_names_is_left() {
    let top = two_workspaces("splunk.invalid", &theirs());
    let a = top.path().join("a");
    let stand = holding_all();
    let report = retire(&a, &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let left = entries(&report, "staging_retired");
    assert_eq!(left.len(), 3, "{left:?}");
    for entry in left {
        assert_eq!(field(entry, "outcome"), "left");
        assert_eq!(field(entry, "reason"), "bound elsewhere");
    }
    assert!(!a.join(MACROS_RECORD).exists());
    assert!(!a.join(FALCO_RECORD).exists());
}

/// A state that names the same names on another backend, or other objects,
/// keeps nothing.
#[test]
fn what_another_workspace_has_on_another_backend_is_deleted() {
    let [(splunk, text), _] = theirs();
    let other_ids = json!({
        "entries": [{"append": false, "id": "70", "kind": "macro", "name": "m"}],
        "schema": "sysdig.falco.state::1.0",
        "tenant": "eu3",
    });
    let top = two_workspaces(
        "other.invalid",
        &[(splunk, text), (B_FALCO_STATE, other_ids.to_string())],
    );
    let stand = holding_all();
    let report = retire(&top.path().join("a"), &stand);
    let deleted: Vec<String> = stand
        .seen()
        .into_iter()
        .filter(|request| request.starts_with("DELETE "))
        .collect();
    assert!(
        deleted.contains(&"DELETE /api/secure/falco/macros/7".to_owned())
            && deleted.contains(&"DELETE /api/secure/falco/lists/5".to_owned()),
        "{report:?}"
    );
    assert!(
        stand
            .seen()
            .iter()
            .any(|request| request.contains("/conf-macros/corp")),
        "{:?}",
        stand.seen()
    );
}

/// A state file of the other workspace that does not read fails the record,
/// as for a rule: nothing is sent, and it is kept.
#[test]
fn another_workspaces_unreadable_state_keeps_the_record_and_fails_the_run() {
    let [(splunk, _), (falco_state, _)] = theirs();
    let broken = "{ not a state\n".to_owned();
    let top = two_workspaces(
        "splunk.invalid",
        &[(splunk, broken.clone()), (falco_state, broken)],
    );
    let a = top.path().join("a");
    let stand = holding_all();
    let report = retire(&a, &stand);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(stand.seen().is_empty(), "{:?}", stand.seen());
    let unread = entries(&report, "records_unread");
    assert_eq!(unread.len(), 2, "{unread:?}");
    for entry in unread {
        let message = field(entry, "message");
        assert!(
            message.contains(
                "the deployment state of the workspace b/ of the repository cannot be read"
            ),
            "{message}"
        );
    }
    assert!(a.join(MACROS_RECORD).exists());
    assert!(a.join(FALCO_RECORD).exists());
}

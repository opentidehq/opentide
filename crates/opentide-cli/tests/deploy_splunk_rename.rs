//! A renamed Splunk rule's rename cleanup (#1657) in a pull or merge request
//! run (#4587): `opentide deploy` through the command line against a
//! stand-in Splunk tenant installed as the run's transport. After a write,
//! the Splunk deployer deletes the saved searches of the app whose
//! description names the rule's UUID under another name. In a run that
//! cannot persist state, that old name is production's saved search on a
//! tenant that accepts `RELEASE` (the rename is not on the default branch
//! yet), and on a `PREVIEW`-only tenant it may be another open change's
//! staging copy: neither is this run's to delete (deployment 1.20, "In a run
//! that cannot persist state"). A push, and a pull request deleting a copy
//! only its own inflight id record holds, still clean up. A test binary of
//! its own: the transport is the process's while installed.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;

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
use tokio_util::sync::CancellationToken;

const TOKEN: &str = "splunk-stand-in-token-0123";
const SAVED: &str = "/servicesNS/nobody/search/saved/searches";
const UUID: &str = "00000000-0000-4000-8099-000000004587";
/// The rule's name in the change, and the name production deployed.
const NEW: &str = "Renamed rule";
const OLD: &str = "Original rule";
/// A name the rule had earlier in the pull request, which production never
/// deployed.
const MIDDLE: &str = "Interim rule";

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

/// The stand-in tenant: its saved searches (name to the settings written,
/// `description` among them), all of
/// the `search` app and owned by `nobody`, and the calls it saw
/// (`METHOD name`, the name empty for the collection).
#[derive(Clone, Debug, Default)]
struct Stand(Arc<Mutex<Held>>);

/// A saved search's settings, by key.
type Settings = BTreeMap<String, String>;

#[derive(Debug, Default)]
struct Held {
    saved: BTreeMap<String, Settings>,
    seen: Vec<String>,
}

fn escaped(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;")
}

fn encoded(name: &str) -> String {
    url::form_urlencoded::byte_serialize(name.as_bytes())
        .collect::<String>()
        .replace('+', "%20")
}

/// An Atom feed of *entries* (name, settings), as Splunk answers it.
fn feed(entries: &[(&String, &Settings)]) -> Vec<u8> {
    let mut text = String::new();
    for (name, settings) in entries {
        let mut keys = String::new();
        for (key, value) in *settings {
            keys.push_str(&format!("<s:key name=\"{key}\">{}</s:key>", escaped(value)));
        }
        text.push_str(&format!(
            "<entry><title>{}</title><link href=\"{SAVED}/{}\" rel=\"alternate\"/>\
             <content type=\"text/xml\"><s:dict>{keys}\
             <s:key name=\"eai:acl\"><s:dict><s:key name=\"app\">search</s:key>\
             <s:key name=\"owner\">nobody</s:key></s:dict></s:key></s:dict></content></entry>",
            escaped(name),
            encoded(name),
        ));
    }
    format!(
        "<feed xmlns=\"http://www.w3.org/2005/Atom\" \
         xmlns:s=\"http://dev.splunk.com/ns/rest\">{text}</feed>"
    )
    .into_bytes()
}

fn not_found(name: &str) -> Vec<u8> {
    format!(
        "<response><messages><msg type=\"ERROR\">Could not find object id={}</msg></messages>\
         </response>",
        escaped(name)
    )
    .into_bytes()
}

impl Stand {
    /// A tenant holding saved searches named *saved* (name, description).
    fn holding(saved: &[(&str, String)]) -> Self {
        let stand = Self::default();
        stand.0.lock().unwrap().saved = saved
            .iter()
            .map(|(name, description)| {
                let settings = Settings::from([("description".to_owned(), description.clone())]);
                ((*name).to_owned(), settings)
            })
            .collect();
        stand
    }

    fn names(&self) -> Vec<String> {
        self.0.lock().unwrap().saved.keys().cloned().collect()
    }

    fn seen(&self) -> Vec<String> {
        self.0.lock().unwrap().seen.clone()
    }

    fn deletes(&self) -> Vec<String> {
        self.0
            .lock()
            .unwrap()
            .seen
            .iter()
            .filter_map(|line| line.strip_prefix("DELETE "))
            .map(str::to_owned)
            .collect()
    }

    fn answer(&self, request: &Request) -> (u16, Vec<u8>) {
        let mut held = self.0.lock().unwrap();
        let url = request.url();
        let path = url.path().to_owned();
        if path == "/services/authentication/current-context" {
            return (
                200,
                b"{\"entry\":[{\"content\":{\"username\":\"nobody\"}}]}".to_vec(),
            );
        }
        let Some(rest) = path.strip_prefix(SAVED) else {
            return (404, not_found(&path));
        };
        let name =
            percent_encoding::percent_decode_str(&rest.trim_start_matches('/').replace('+', " "))
                .decode_utf8_lossy()
                .into_owned();
        let method = request.method().as_str().to_owned();
        held.seen.push(format!("{method} {name}"));
        let form: BTreeMap<String, String> = request
            .body()
            .map(|body| url::form_urlencoded::parse(body).into_owned().collect())
            .unwrap_or_default();
        let query: BTreeMap<String, String> = url.query_pairs().into_owned().collect();
        match (method.as_str(), name.as_str()) {
            ("GET", "") => {
                let needle = query.get("search").cloned().unwrap_or_default();
                let found: Vec<_> = held
                    .saved
                    .iter()
                    .filter(|(name, settings)| {
                        name.contains(&needle)
                            || settings
                                .get("description")
                                .is_some_and(|d| d.contains(&needle))
                    })
                    .collect();
                (200, feed(&found))
            }
            ("GET", name) => match held.saved.get_key_value(name) {
                Some(found) => (200, feed(&[found])),
                None => (404, not_found(name)),
            },
            ("POST", "") => {
                let name = form.get("name").cloned().unwrap_or_default();
                let settings = form.into_iter().filter(|(key, _)| key != "name").collect();
                held.saved.insert(name.clone(), settings);
                (201, feed(&[held.saved.get_key_value(&name).unwrap()]))
            }
            ("POST", name) => {
                let name = name.strip_suffix("/acl").unwrap_or(name).to_owned();
                let Some(settings) = held.saved.get_mut(&name) else {
                    return (404, not_found(&name));
                };
                settings.extend(form.into_iter().filter(|(key, _)| key != "name"));
                (200, feed(&[held.saved.get_key_value(&name).unwrap()]))
            }
            ("DELETE", name) => match held.saved.remove(name) {
                Some(_) => (200, feed(&[])),
                None => (404, not_found(name)),
            },
            _ => (405, Vec::new()),
        }
    }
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
            headers.insert("retry-after", "0".parse().unwrap());
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                headers,
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body),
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

/// Pull request 41's CI, its change named as the inflight id record lists it.
const PR_41: &[(&str, &str)] = &[
    ("GITHUB_ACTIONS", "true"),
    ("GITHUB_EVENT_NAME", "pull_request"),
    (
        "INFLIGHT_CHANGE_JSON",
        r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
    ),
];

/// A push's CI, on the default branch.
const PUSH: &[(&str, &str)] = &[("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_NAME", "push")];

/// The description a saved search of the rule carries: its marker last.
fn marked() -> String {
    opentide_compile::splunk::described("A renamed rule.", UUID)
}

/// A workspace whose Splunk tenant `lab` has *strategies* (TOML), holding
/// the rule `UUID` under its new name, `NEW`.
fn workspace(strategies: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Splunk\"\n\n[[tenants]]\nname = \"lab\"\n\
             strategies = {strategies}\n[tenants.setup]\nurl = \"splunk.invalid\"\n\
             app = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join("renamed.yaml"),
        format!(
            "name: {NEW}\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 2\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             description: A renamed rule.\nresponse:\n  alert_severity: High\n\
             configurations:\n  splunk:\n    status: STAGING\n    query: index=main EventCode=4688\n\
             \x20   scheduling:\n      schedule:\n        cron: \"0 * * * *\"\n"
        ),
    )
    .unwrap();
    dir
}

/// Production's binding of the rule on `lab`: its old name, in the shard.
fn bound_in_shard(ws: &Path) {
    let states = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(
        states.join(format!("{UUID}.json")),
        format!(
            "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"splunk\": {{\"lab\": \
             \"{OLD}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
}

/// The rule bound to its old name on `lab` by its inflight id record, held
/// by the pull requests *numbers*.
fn bound_in_record(ws: &Path, numbers: &[u64]) {
    recorded_as(ws, OLD, numbers);
}

/// The rule bound to *name* on `lab` by its inflight id record, held by the
/// pull requests *numbers*.
fn recorded_as(ws: &Path, name: &str, numbers: &[u64]) {
    let changes: Vec<String> = numbers
        .iter()
        .map(|number| {
            format!(
                "{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \
                 \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/{number}\", \
                 \"version\": 1}}"
            )
        })
        .collect();
    let record = ws.join(format!(".opentide/inflight/deployment/{UUID}.json"));
    std::fs::create_dir_all(record.parent().unwrap()).unwrap();
    std::fs::write(
        record,
        format!(
            "{{\"changes\": {{\"splunk\": {{\"lab\": [{}]}}}}, \"object_uuid\": \"{UUID}\", \
             \"platforms\": {{\"splunk\": {{\"lab\": \"{name}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n",
            changes.join(", ")
        ),
    )
    .unwrap();
}

/// The rule's inflight id record, as text (empty when there is none).
fn record(ws: &Path) -> String {
    std::fs::read_to_string(ws.join(format!(".opentide/inflight/deployment/{UUID}.json")))
        .unwrap_or_default()
}

/// The calls that write: every one but a read.
fn writes(stand: &Stand) -> Vec<String> {
    stand
        .seen()
        .into_iter()
        .filter(|line| !line.starts_with("GET "))
        .collect()
}

/// `opentide --json deploy --platform splunk --all` with *strategies* in
/// *ws* against *stand*, in the CI *place*: the exit code, the document and
/// stderr.
fn deploy(
    stand: &Stand,
    ws: &Path,
    strategies: &[&str],
    place: &[(&str, &str)],
) -> (i32, Json, String) {
    run(stand, ws, strategies, place, false)
}

/// [`deploy`] with `--dry-run` when *dry*.
fn run(
    stand: &Stand,
    ws: &Path,
    strategies: &[&str],
    place: &[(&str, &str)],
    dry: bool,
) -> (i32, Json, String) {
    use opentide_cli::logging::Sink;
    use opentide_cli::{Host, run as run_cli};
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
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
    let mut argv = vec!["--json", "deploy", "--platform", "splunk"];
    for strategy in strategies {
        argv.extend(["--strategy", strategy]);
    }
    argv.push("--all");
    if dry {
        argv.push("--dry-run");
    }
    let argv: Vec<String> = argv.iter().map(|arg| (*arg).to_owned()).collect();
    let env = Env::from_pairs(
        isolate::env()
            .into_iter()
            .chain([("SPLUNK_TOKEN".to_owned(), TOKEN.to_owned())])
            .chain(
                place
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
            ),
    );
    let mut out = Vec::new();
    let mut err = stderr.clone();
    let code = run_cli(&argv, &env, &host, &mut out, &mut err);
    let out = String::from_utf8(out).unwrap();
    let text = String::from_utf8(stderr.0.lock().unwrap().clone()).unwrap();
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{text}"));
    (code, document, text)
}

/// The rule's row's status.
fn row(document: &Json) -> String {
    let Some(Json::Array(rows)) = document.get("results") else {
        panic!("no results: {}", document.to_compact())
    };
    rows.iter()
        .find(|row| row.get("id").and_then(Json::as_str) == Some(UUID))
        .and_then(|row| row.get("status"))
        .and_then(Json::as_str)
        .unwrap_or_else(|| panic!("no row: {}", document.to_compact()))
        .to_owned()
}

/// #4587 on a tenant that accepts `RELEASE`: a pull request renames a rule
/// production deployed under its old name. The run stages the new name and
/// must leave production's saved search: the rename is not on the default
/// branch yet, and a change closed unmerged would leave production without
/// the rule.
#[test]
fn a_pull_request_rename_leaves_productions_old_saved_search_on_a_release_tenant() {
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]");
    bound_in_shard(ws.path());
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW", "RELEASE"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let status = row(&document);
    assert_eq!(status, "deployed", "{}", document.to_compact());
    assert_eq!(
        stand.deletes(),
        Vec::<String>::new(),
        "{:?}\n{err}",
        stand.seen()
    );
    assert_eq!(stand.names(), [OLD, NEW], "{err}");
    assert!(err.contains("deployment_state_shard_kept"), "{err}");
    assert!(!err.contains("splunk_renamed_search_deleted"), "{err}");
}

/// #4587 on a `PREVIEW`-only tenant: the record binds the old name for
/// another open change (pull request 7), whose staging copy it is. A write
/// under the new name would take the binding from it, so pull request 41's
/// run renames nothing: it sends no write and no delete, and leaves the
/// record as it was (splunk-1.0 1.10, "Pull-request staging").
#[test]
fn a_pull_request_rename_leaves_another_changes_staging_copy_on_a_preview_tenant() {
    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[7]);
    let before = record(ws.path());
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "skipped", "{}", document.to_compact());
    assert_eq!(writes(&stand), Vec::<String>::new(), "{err}");
    assert_eq!(stand.names(), [OLD], "{err}");
    assert!(err.contains("splunk_renamed_search_kept"), "{err}");
    assert_eq!(record(ws.path()), before);
}

/// #4587 on a `PREVIEW`-only tenant: a saved search of the rule under an
/// earlier name that no record holds (an orphan of a lost record) is not
/// this change's to delete. The new name is staged and the orphan left with
/// `splunk_renamed_search_kept`.
#[test]
fn a_pull_request_rename_leaves_an_unrecorded_copy_on_a_preview_tenant() {
    let ws = workspace("[\"PREVIEW\"]");
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "deployed", "{}", document.to_compact());
    assert_eq!(
        stand.deletes(),
        Vec::<String>::new(),
        "{:?}\n{err}",
        stand.seen()
    );
    assert_eq!(stand.names(), [OLD, NEW], "{err}");
    assert!(err.contains("splunk_renamed_search_kept"), "{err}");
}

/// The cleanup a pull request keeps doing on a `PREVIEW`-only tenant: the
/// old name's copy is this change's own (only pull request 41's record holds
/// it), so its staging copy under the new name replaces it.
#[test]
fn a_pull_request_rename_deletes_its_own_staging_copy_on_a_preview_tenant() {
    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[41]);
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let status = row(&document);
    assert_eq!(status, "deployed", "{}", document.to_compact());
    assert_eq!(stand.deletes(), [OLD], "{:?}\n{err}", stand.seen());
    assert_eq!(stand.names(), [NEW], "{err}");
    // Said, not raised: logged, not on the row.
    assert!(
        err.contains("\"event\":\"splunk_renamed_search_deleted\""),
        "{err}"
    );
}

/// The cleanup production keeps doing (#1657): a push of the merged rename
/// deletes the saved search under the old name.
#[test]
fn a_push_rename_deletes_the_old_saved_search() {
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]");
    bound_in_shard(ws.path());
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW", "RELEASE"], PUSH);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let status = row(&document);
    assert_eq!(status, "deployed", "{}", document.to_compact());
    assert_eq!(stand.deletes(), [OLD], "{:?}\n{err}", stand.seen());
    assert_eq!(stand.names(), [NEW], "{err}");
    // Said, not raised: logged, not on the row.
    assert!(
        err.contains("\"event\":\"splunk_renamed_search_deleted\""),
        "{err}"
    );
}

/// Runs git with *args* in *dir*, kept below the scratch folders.
fn git(dir: &Path, args: &[&str]) {
    let status = isolate::command(&mut std::process::Command::new("git"))
        .current_dir(dir)
        .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
        .args([
            "-c",
            "commit.gpgsign=false",
            "-c",
            "init.defaultBranch=main",
        ])
        .args(args)
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?}");
}

/// #4587 on a tenant that accepts `RELEASE`: a pull request renamed the rule
/// twice. Its first run staged the interim name, which only its record
/// binds; production still deploys the original name. The second run
/// deletes neither: the original is production's
/// (`deployment_state_shard_kept`), and the interim name moves to the
/// record's `duplicates`, which the staging cleanup deletes (splunk-1.0 1.10).
#[test]
fn a_pull_request_renaming_twice_moves_its_interim_name_to_duplicates() {
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]");
    bound_in_shard(ws.path());
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "tip"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    recorded_as(ws.path(), MIDDLE, &[41]);
    let stand = Stand::holding(&[(OLD, marked()), (MIDDLE, marked())]);
    let place: Vec<(&str, &str)> = PR_41
        .iter()
        .copied()
        .chain([("GITHUB_BASE_REF", "main")])
        .collect();
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW", "RELEASE"], &place);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "deployed", "{}", document.to_compact());
    assert_eq!(
        stand.deletes(),
        Vec::<String>::new(),
        "{:?}\n{err}",
        stand.seen()
    );
    assert_eq!(stand.names(), [MIDDLE, OLD, NEW], "{err}");
    assert!(err.contains("deployment_state_shard_kept"), "{err}");
    let record: serde_json::Value = serde_json::from_str(&record(ws.path())).unwrap();
    assert_eq!(record["platforms"]["splunk"]["lab"], NEW, "{record}");
    assert_eq!(
        record["duplicates"]["splunk"]["lab"],
        serde_json::json!([MIDDLE]),
        "{record}"
    );
}

/// The dry run's planned row of the rule on `lab`.
fn planned(document: &Json) -> Json {
    let Some(Json::Array(rows)) = document.get("changes") else {
        panic!("no changes: {}", document.to_compact())
    };
    rows.iter()
        .find(|row| {
            row.get("uuid").and_then(Json::as_str) == Some(UUID)
                && row.get("platform").and_then(Json::as_str) == Some("splunk")
        })
        .unwrap_or_else(|| panic!("no planned row: {}", document.to_compact()))
        .clone()
}

/// The dry run plans what the run does: a rename another open change's
/// record binding holds back is planned kept, with the reason, and sends
/// nothing; a rename this change may stage is not.
#[test]
fn a_dry_run_plans_a_held_back_rename_kept() {
    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[7]);
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = run(&stand, ws.path(), &["PREVIEW"], PR_41, true);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let row = planned(&document);
    assert_eq!(
        row.get("kept"),
        Some(&Json::Bool(true)),
        "{}",
        row.to_compact()
    );
    assert!(
        row.get("reason")
            .and_then(Json::as_str)
            .is_some_and(|reason| reason.contains("another open pull or merge request")),
        "{}",
        row.to_compact()
    );
    assert_eq!(stand.seen(), Vec::<String>::new());

    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[41]);
    let (code, document, err) = run(&stand, ws.path(), &["PREVIEW"], PR_41, true);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    let row = planned(&document);
    assert_eq!(row.get("kept"), None, "{}", row.to_compact());
}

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
    /// Whether a delete is refused.
    keeps: bool,
    /// Whether an update that turns the schedule on is refused.
    refuses_schedule: bool,
    /// Whether a create is refused.
    refuses_create: bool,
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
            // retire-staging's read before a delete (`output_mode=json`).
            ("GET", name) if query.get("output_mode").map(String::as_str) == Some("json") => {
                match held.saved.get(name) {
                    Some(settings) => (
                        200,
                        serde_json::json!({"entry": [{"name": name, "content": settings}]})
                            .to_string()
                            .into_bytes(),
                    ),
                    None => (
                        404,
                        serde_json::json!({"messages": [{"type": "ERROR",
                            "text": format!("Could not find object id={name}")}]})
                        .to_string()
                        .into_bytes(),
                    ),
                }
            }
            ("GET", name) => match held.saved.get_key_value(name) {
                Some(found) => (200, feed(&[found])),
                None => (404, not_found(name)),
            },
            ("POST", "") if held.refuses_create => (403, Vec::new()),
            ("POST", "") => {
                let name = form.get("name").cloned().unwrap_or_default();
                let settings = form.into_iter().filter(|(key, _)| key != "name").collect();
                held.saved.insert(name.clone(), settings);
                (201, feed(&[held.saved.get_key_value(&name).unwrap()]))
            }
            ("POST", _) if held.refuses_schedule && form.contains_key("is_scheduled") => {
                (403, Vec::new())
            }
            ("POST", name) => {
                let name = name.strip_suffix("/acl").unwrap_or(name).to_owned();
                let Some(settings) = held.saved.get_mut(&name) else {
                    return (404, not_found(&name));
                };
                settings.extend(form.into_iter().filter(|(key, _)| key != "name"));
                (200, feed(&[held.saved.get_key_value(&name).unwrap()]))
            }
            ("DELETE", _) if held.keeps => (500, Vec::new()),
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
/// the rule `UUID` under its new name, `NEW`, in `STAGING`.
fn workspace(strategies: &str) -> tempfile::TempDir {
    workspace_as(strategies, NEW, "STAGING")
}

/// [`workspace`] with the rule named *name* in *status*.
fn workspace_as(strategies: &str, name: &str, status: &str) -> tempfile::TempDir {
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
    rule_file(dir.path(), "renamed.yaml", UUID, name, status);
    dir
}

/// Writes the Splunk rule *uuid* named *name* in *status* to *file*.
fn rule_file(ws: &Path, file: &str, uuid: &str, name: &str, status: &str) {
    let rules = ws.join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(
        rules.join(file),
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 2\n  \
             created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             description: A renamed rule.\nresponse:\n  alert_severity: High\n\
             configurations:\n  splunk:\n    status: {status}\n    query: index=main EventCode=4688\n\
             \x20   scheduling:\n      schedule:\n        cron: \"0 * * * *\"\n"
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
    let mut args = vec!["deploy", "--platform", "splunk"];
    for strategy in strategies {
        args.extend(["--strategy", strategy]);
    }
    args.push("--all");
    if dry {
        args.push("--dry-run");
    }
    cli(stand, ws, &args, place)
}

/// `opentide --json` with *args* in *ws* against *stand*, in the CI
/// *place*: the exit code, the document and stderr.
fn cli(stand: &Stand, ws: &Path, args: &[&str], place: &[(&str, &str)]) -> (i32, Json, String) {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let _installed = transport::install(Arc::new(stand.clone()));
    let ran = Cli::at(ws)
        .env("SPLUNK_TOKEN", TOKEN)
        .envs(place)
        .run(&[&["--json"], args].concat());
    let (out, text) = (output_schema::checked_stdout(ran.stdout), ran.stderr);
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{text}"));
    (ran.code, document, text)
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

/// #4694: once the pull request that staged the rule has merged, its copy is
/// the tenant's state. A later pull request that renames the rule moves it to
/// the new name, which is then this change's own copy: the record lists it
/// alone, so the staging cleanup deletes it if the change closes unmerged.
#[test]
fn a_pull_request_renames_the_copy_a_merged_change_left_on_a_preview_tenant() {
    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[7]);
    let path = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{UUID}.json"));
    let merged = record(ws.path()).replace("{\"number\": 7", "{\"merged\": true, \"number\": 7");
    assert!(merged.contains("merged"), "{merged}");
    std::fs::write(&path, merged).unwrap();
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "deployed", "{}", document.to_compact());
    assert_eq!(stand.deletes(), [OLD], "{:?}\n{err}", stand.seen());
    assert_eq!(stand.names(), [NEW], "{err}");
    let recorded: serde_json::Value = serde_json::from_str(&record(ws.path())).unwrap();
    assert_eq!(recorded["platforms"]["splunk"]["lab"], NEW, "{recorded}");
    let changes = recorded["changes"]["splunk"]["lab"].as_array().unwrap();
    let numbers: Vec<_> = changes.iter().map(|change| &change["number"]).collect();
    assert_eq!(numbers, [41], "{recorded}");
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

/// #4646: Splunk writes the new name and refuses the delete of the old one.
/// The rule fails, and the record says all the same what is on the tenant:
/// it binds the new name, and lists the old one for the cleanup. The next run
/// of the pull request deletes the old one itself.
#[test]
fn a_rename_whose_old_copy_is_not_deleted_records_the_new_one() {
    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[41]);
    let stand = Stand::holding(&[(OLD, marked())]);
    stand.0.lock().unwrap().keeps = true;
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "failed", "{}", document.to_compact());
    assert!(
        document
            .to_compact()
            .contains("splunk_renamed_search_not_deleted"),
        "{}",
        document.to_compact()
    );
    assert_eq!(stand.names(), [OLD, NEW], "{err}");
    let held: serde_json::Value = serde_json::from_str(&record(ws.path())).unwrap();
    assert_eq!(held["platforms"]["splunk"]["lab"], NEW, "{held}");
    assert_eq!(
        held["duplicates"]["splunk"]["lab"],
        serde_json::json!([OLD]),
        "{held}"
    );
    stand.0.lock().unwrap().keeps = false;
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(stand.names(), [NEW], "{err}");
    assert!(!err.contains("splunk_renamed_search_kept"), "{err}");
}

/// The cleanup production keeps doing (#1657): a push of the merged rename
/// deletes the saved search under the old name.
#[test]
fn a_push_rename_deletes_the_old_saved_search() {
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]");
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

/// #4653: a person's saved search has the rule's name. The rule fails with a
/// code of its own, nothing is written, the old name's copy still runs, and a
/// pull request's record binds nothing its cleanup would later delete.
#[test]
fn a_rule_never_takes_a_persons_saved_search() {
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]");
    let stand = Stand::holding(&[(OLD, marked()), (NEW, "Made by hand.".to_owned())]);
    let place = PUSH;
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW", "RELEASE"], place);
    assert_eq!(code, 1, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "failed", "{}", document.to_compact());
    let text = document.to_compact();
    let says = "\"error\":\"splunk_saved_search_name_taken: Splunk already has";
    assert!(text.contains(says), "{text}");
    assert_eq!(writes(&stand), Vec::<String>::new());
    assert_eq!(stand.names(), [OLD, NEW]);

    let ws = workspace("[\"PREVIEW\"]");
    let (code, _, err) = deploy(&stand, ws.path(), &["PREVIEW"], PR_41);
    assert_eq!(code, 1, "{err}");
    assert_eq!(writes(&stand), Vec::<String>::new());
    let held: serde_json::Value = serde_json::from_str(&record(ws.path())).unwrap_or_default();
    assert_eq!(held["platforms"]["splunk"]["lab"], serde_json::Value::Null);
}

/// #4646: a saved search is written in several requests. The one that creates
/// it is accepted and the one that turns its schedule on refused: the rule
/// fails, and the record names the saved search the tenant holds. A failure
/// before anything is written records nothing.
#[test]
fn a_saved_search_written_in_part_is_recorded() {
    for (refuses_schedule, bound) in [
        (true, serde_json::json!(NEW)),
        (false, serde_json::Value::Null),
    ] {
        for strategies in ["[\"PREVIEW\"]", "[\"PREVIEW\", \"RELEASE\"]"] {
            let ws = workspace_as(strategies, OLD, "PRODUCTION");
            tip(ws.path());
            rule_file(ws.path(), "renamed.yaml", UUID, NEW, "STAGING");
            let stand = Stand::default();
            {
                let mut held = stand.0.lock().unwrap();
                held.refuses_schedule = refuses_schedule;
                held.refuses_create = !refuses_schedule;
            }
            let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], &pr_41_on_main());
            assert_eq!(code, 1, "{}\n{err}", document.to_compact());
            assert_eq!(row(&document), "failed", "{}", document.to_compact());
            assert_eq!(stand.names().len(), usize::from(refuses_schedule), "{err}");
            let held: serde_json::Value =
                serde_json::from_str(&record(ws.path())).unwrap_or_default();
            assert_eq!(held["platforms"]["splunk"]["lab"], bound, "{held}");
        }
    }
}

/// #4587 on a tenant that accepts `RELEASE`: a pull request renamed the rule
/// twice. Its first run staged the interim name, which only its record
/// binds; production still deploys the original name. The second run
/// deletes neither: the original is production's
/// (`deployment_state_shard_kept`), and the interim name moves to the
/// record's `duplicates`, which the staging cleanup deletes (splunk-1.0 1.10).
#[test]
fn a_pull_request_renaming_twice_moves_its_interim_name_to_duplicates() {
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", OLD, "PRODUCTION");
    tip(ws.path());
    rule_file(ws.path(), "renamed.yaml", UUID, NEW, "STAGING");
    recorded_as(ws.path(), MIDDLE, &[41]);
    let stand = Stand::holding(&[(OLD, marked()), (MIDDLE, marked())]);
    let place = pr_41_on_main();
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

/// Commits *ws* as the target branch's tip, `main`, as the pull request's
/// CI fetched it.
fn tip(ws: &Path) {
    git(ws, &["init", "-q"]);
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "tip"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
}

/// Pull request 41's CI with its target branch, `main`.
fn pr_41_on_main() -> Vec<(&'static str, &'static str)> {
    PR_41
        .iter()
        .copied()
        .chain([("GITHUB_BASE_REF", "main")])
        .collect()
}

/// S2 of #4589's review on a tenant that accepts `RELEASE`: production
/// deploys the rule as `OLD`, the pull request renamed it to `MIDDLE` (its
/// record binds that for pull request 41 alone) and back to `OLD`. The run
/// deletes nothing, and the interim name, which production never deployed,
/// moves to the record's `duplicates`: the binding goes, since `OLD` is
/// production's (splunk-1.0 1.10). The staging cleanup then deletes `MIDDLE`
/// and leaves production's `OLD` (a `duplicates` entry goes whatever the
/// change's state).
#[test]
fn a_pull_request_renaming_back_to_productions_name_hands_its_interim_name_to_the_cleanup() {
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", OLD, "PRODUCTION");
    tip(ws.path());
    recorded_as(ws.path(), MIDDLE, &[41]);
    let stand = Stand::holding(&[(OLD, marked()), (MIDDLE, marked())]);
    let place = pr_41_on_main();
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW", "RELEASE"], &place);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(row(&document), "deployed", "{}", document.to_compact());
    assert_eq!(
        stand.deletes(),
        Vec::<String>::new(),
        "{:?}\n{err}",
        stand.seen()
    );
    assert_eq!(stand.names(), [MIDDLE, OLD], "{err}");
    let record: serde_json::Value = serde_json::from_str(&record(ws.path())).unwrap();
    assert_eq!(record["platforms"], serde_json::json!({}), "{record}");
    assert_eq!(
        record["duplicates"]["splunk"]["lab"],
        serde_json::json!([MIDDLE]),
        "{record}"
    );

    let (code, document, err) = cli(
        &stand,
        ws.path(),
        &[
            "deploy",
            "retire-staging",
            "--forge",
            "github",
            "--closed-unmerged",
            "41",
        ],
        &[("OPENTIDE_DEFAULT_BRANCH", "main")],
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(stand.deletes(), [MIDDLE], "{:?}\n{err}", stand.seen());
    assert_eq!(stand.names(), [OLD], "{err}");
}

/// S2 of #4589's review: with the target branch's tip unread, the record
/// write keeps the interim name bound, so the cleanup does not say it moved
/// to `duplicates`: it leaves `MIDDLE` with `deployment_state_shard_kept`,
/// as an earlier name the production run deletes after merge.
#[test]
fn a_rename_with_the_tip_unread_does_not_say_the_interim_name_moved() {
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]");
    recorded_as(ws.path(), MIDDLE, &[41]);
    let before = record(ws.path());
    let stand = Stand::holding(&[(OLD, marked()), (MIDDLE, marked())]);
    let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW", "RELEASE"], PR_41);
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        stand.deletes(),
        Vec::<String>::new(),
        "{:?}\n{err}",
        stand.seen()
    );
    assert!(err.contains("derived_address_tip_unread"), "{err}");
    assert!(!err.contains("record's duplicates"), "{err}");
    assert!(
        err.lines()
            .any(|line| line.contains(MIDDLE) && line.contains("deployment_state_shard_kept")),
        "{err}"
    );
    assert_eq!(record(ws.path()), before);
}

/// S3 of #4589's review: pull request 41's branch deletes the rule file,
/// whose staging copy its record binds for it alone on a `PREVIEW`-only
/// tenant, and its `--prune` retires that copy. The retirement's cleanup is
/// limited as a `DELETION`'s is: another change's copy under an earlier
/// name is left with `splunk_renamed_search_kept`.
#[test]
fn a_pull_request_prune_leaves_another_changes_copy_on_a_preview_tenant() {
    let ws = workspace("[\"PREVIEW\"]");
    // A rule the run reads, so that it runs.
    rule_file(
        ws.path(),
        "other.yaml",
        "00000000-0000-4000-8099-000000004588",
        "Other rule",
        "STAGING",
    );
    git(ws.path(), &["init", "-q"]);
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "base"]);
    git(ws.path(), &["checkout", "-q", "-b", "feature"]);
    git(ws.path(), &["rm", "-q", "objects/rules/renamed.yaml"]);
    git(ws.path(), &["commit", "-q", "-m", "delete"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "main"],
    );
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/feature", "feature"],
    );
    recorded_as(ws.path(), NEW, &[41]);
    let stand = Stand::holding(&[(NEW, marked()), (OLD, marked())]);
    let place: Vec<(&str, &str)> = PR_41
        .iter()
        .copied()
        .chain([("GITHUB_HEAD_REF", "feature"), ("GITHUB_BASE_REF", "main")])
        .collect();
    let (code, document, err) = cli(
        &stand,
        ws.path(),
        &[
            "deploy",
            "--platform",
            "splunk",
            "--strategy",
            "RELEASE",
            "--keep-deprecated",
            "--prune",
        ],
        &place,
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(
        stand.deletes(),
        [NEW],
        "{:?}\n{}\n{err}",
        stand.seen(),
        document.to_compact()
    );
    assert_eq!(stand.names(), [OLD], "{err}");
    assert!(
        err.contains("splunk_renamed_search_kept"),
        "{:?}\n{}\n{err}",
        stand.seen(),
        document.to_compact()
    );
    // A copy left to clean up by hand is one of the run's warnings.
    assert!(
        document
            .to_compact()
            .contains("Some rules reported deployment warnings"),
        "{}",
        document.to_compact()
    );
    // The read-back holds the delete to the saved search it deleted, not to
    // the copy the run kept on purpose: no `deploy_unverified`, and no wait
    // out of its window (#4594).
    let json = document.to_compact();
    assert!(
        !err.contains("deploy_unverified") && !json.contains("deploy_unverified"),
        "{json}\n{err}"
    );
}

/// The rule's row is verified, with no re-read of the 30 s window (#4594).
fn verified_at_once(document: &Json, err: &str) {
    let text = document.to_compact();
    let Some(Json::Array(rows)) = document.get("results") else {
        panic!("no results: {text}")
    };
    let row = (rows.iter())
        .find(|row| row.get("id").and_then(Json::as_str) == Some(UUID))
        .unwrap_or_else(|| panic!("no row: {text}"));
    let said = |key: &str| row.get(key).and_then(Json::as_str);
    assert_eq!(said("action"), Some("delete"), "{text}");
    assert_eq!(said("verification"), Some("verified"), "{text}");
    assert!(!text.contains("deploy_unverified"), "{text}");
    assert!(!err.contains("reading again"), "{err}");
}

/// #4594 by the rule's status: `--wide` sends a `DELETION` to a
/// `PREVIEW`-only tenant too. The change's own copy goes, another change's
/// under an earlier name stays, and the read-back does not count it.
#[test]
fn a_wide_pull_request_deletion_verifies_beside_a_copy_it_kept() {
    let ws = workspace_as("[\"PREVIEW\"]", NEW, "REMOVED");
    recorded_as(ws.path(), NEW, &[41]);
    let stand = Stand::holding(&[(NEW, marked()), (OLD, marked())]);
    let (code, document, err) = cli(
        &stand,
        ws.path(),
        &[
            "deploy",
            "--platform",
            "splunk",
            "--strategy",
            "PREVIEW",
            "--wide",
            "--all",
            "--keep-deprecated",
        ],
        PR_41,
    );
    assert_eq!(code, 0, "{}\n{err}", document.to_compact());
    assert_eq!(stand.deletes(), [NEW], "{err}");
    assert_eq!(stand.names(), [OLD], "{err}");
    verified_at_once(&document, &err);
}

/// S1 of #4589's review: `--persist-state-externally` makes a pull request
/// run one that persists state, which reads no inflight id record and cleans
/// up every earlier name. Its bulk guard counts the rename it sends, so two
/// changed rules on a tenant whose `max_changed_rules` is 1 stop the run
/// before any call (`--uuid`: `--all` passes the guard).
#[test]
fn the_bulk_guard_counts_a_rename_a_run_that_persists_state_sends() {
    let ws = workspace("[\"PREVIEW\"]");
    bound_in_record(ws.path(), &[7]);
    rule_file(
        ws.path(),
        "other.yaml",
        "00000000-0000-4000-8099-000000004588",
        "Other rule",
        "STAGING",
    );
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        "[deployment]\nmax_changed_rules = 1\n",
    )
    .unwrap();
    let stand = Stand::holding(&[(OLD, marked())]);
    let (code, document, err) = cli(
        &stand,
        ws.path(),
        &[
            "deploy",
            "--platform",
            "splunk",
            "--strategy",
            "PREVIEW",
            "--uuid",
            UUID,
            "--uuid",
            "00000000-0000-4000-8099-000000004588",
            "--persist-state-externally",
        ],
        PR_41,
    );
    assert_ne!(code, 0, "{}\n{err}", document.to_compact());
    assert!(
        document.to_compact().contains("max_changed_rules") || err.contains("max_changed_rules"),
        "{}\n{err}",
        document.to_compact()
    );
    assert_eq!(writes(&stand), Vec::<String>::new(), "{err}");
}

/// The dry run reads `--persist-state-externally` as the run does: a
/// `DELETION` on a tenant that accepts `RELEASE` in a pull request run is
/// planned kept (the run cannot persist state), and planned sent with the
/// flag.
#[test]
fn a_dry_run_reads_persist_state_externally_for_a_kept_delete() {
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", NEW, "REMOVED");
    let stand = Stand::holding(&[(NEW, marked())]);
    let dry = |extra: &[&str]| {
        let mut args = vec![
            "deploy",
            "--platform",
            "splunk",
            "--strategy",
            "RELEASE",
            "--all",
            "--keep-deprecated",
            "--dry-run",
        ];
        args.extend_from_slice(extra);
        let (code, document, err) = cli(&stand, ws.path(), &args, PR_41);
        assert_eq!(code, 0, "{}\n{err}", document.to_compact());
        planned(&document).get("kept").cloned()
    };
    assert_eq!(dry(&[]), Some(Json::Bool(true)));
    assert_eq!(dry(&["--persist-state-externally"]), None);
    assert_eq!(stand.seen(), Vec::<String>::new());
}

/// #4606: `lab` takes `PREVIEW` alone, and `production`, of the same instance
/// and app, `RELEASE`. Pull request 41 staged the rule as `OLD` on `lab`,
/// which is the saved search production deploys, then renamed it: the run
/// writes `NEW` and leaves `OLD`. On another app the copy is its own, and
/// goes.
#[test]
fn a_pull_request_rename_leaves_productions_saved_search_on_a_shared_app() {
    for (app, deleted) in [("search", false), ("other", true)] {
        let ws = workspace_as("[\"PREVIEW\"]", OLD, "PRODUCTION");
        let config = ws
            .path()
            .join(".opentide/configurations/platforms/splunk.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        std::fs::write(
            &config,
            format!(
                "{text}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
                 [tenants.setup]\nurl = \"splunk.invalid\"\napp = \"{app}\"\n\
                 token = \"$SPLUNK_TOKEN\"\n"
            ),
        )
        .unwrap();
        tip(ws.path());
        rule_file(ws.path(), "renamed.yaml", UUID, NEW, "STAGING");
        bound_in_record(ws.path(), &[41]);
        let stand = Stand::holding(&[(OLD, marked())]);
        let (code, document, err) = deploy(&stand, ws.path(), &["PREVIEW"], &pr_41_on_main());
        assert_eq!(code, 0, "{}\n{err}", document.to_compact());
        assert_eq!(row(&document), "deployed", "{}", document.to_compact());
        let expected: &[&str] = if deleted { &[OLD] } else { &[] };
        assert_eq!(
            stand.deletes(),
            expected,
            "{app}: {:?}\n{err}",
            stand.seen()
        );
        assert_eq!(
            err.contains("deployment_state_shard_kept"),
            !deleted,
            "{app}: {err}"
        );
        assert_eq!(
            err.contains(
                "(tenant \\\"lab\\\" reaches the same backend as tenant \\\"production\\\", which \
                 accepts RELEASE)"
            ) || err.contains(
                "(tenant \"lab\" reaches the same backend as tenant \"production\", which accepts \
                 RELEASE)"
            ),
            !deleted,
            "{app}: {err}"
        );
    }
}

/// Runs the test *name* of this binary again, on the workspace *ws*, in a
/// process whose file size limit is zero: it reads every file and can write
/// none, as root too.
fn without_writes(name: &str, ws: &Path) {
    let child = std::process::Command::new("sh")
        .args(["-c", "trap '' XFSZ; ulimit -S -f 0; exec \"$0\" \"$@\""])
        .arg(std::env::current_exe().unwrap())
        .args(["--exact", name, "--nocapture"])
        .env(NO_WRITES, ws)
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&child.stdout);
    assert!(
        child.status.success() && said.contains("1 passed"),
        "{said}\n{}",
        String::from_utf8_lossy(&child.stderr)
    );
}

/// Takes the process's file size limit back off once it has been tested, so
/// that a coverage run can write its counts as the process ends. Where there
/// is no `prlimit` the counts are lost, not the test.
fn writes_again() {
    let pid = std::process::id().to_string();
    let _ = std::process::Command::new("prlimit")
        .args(["--pid", &pid, "--fsize=unlimited:"])
        .status();
}

/// The workspace of a process started by [`without_writes`].
const NO_WRITES: &str = "OPENTIDE_TEST_NO_WRITES";

/// What a process that can write nothing does with pull request 41's run of
/// *ws* against a tenant holding *saved*: the rule fails with the record's
/// write, which *says*, nothing is deleted and the record stays as it was.
fn unrecorded(ws: &Path, saved: &[(&str, String)], says: &str) {
    let before = record(ws);
    let stand = Stand::holding(saved);
    let (code, document, err) = deploy(&stand, ws, &["PREVIEW", "RELEASE"], &pr_41_on_main());
    let text = document.to_compact();
    assert_eq!(code, 1, "{text}\n{err}");
    assert_eq!(row(&document), "failed", "{text}");
    assert!(text.contains(says), "{text}");
    assert!(text.contains("File too large"), "{text}");
    assert_eq!(stand.deletes(), Vec::<String>::new(), "{err}");
    assert!(err.contains("deployment_state_write_failed"), "{err}");
    assert_eq!(record(ws), before);
}

/// The interim name a pull request's record holds moves to `duplicates` when
/// the rule is renamed back to production's name; a record that cannot be
/// written fails the rule.
#[test]
fn an_interim_name_that_cannot_be_handed_to_the_cleanup_fails_the_rule() {
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        let saved = [(OLD, marked()), (MIDDLE, marked())];
        unrecorded(Path::new(&ws), &saved, "could not move its former address");
        writes_again();
        return;
    }
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", OLD, "PRODUCTION");
    tip(ws.path());
    recorded_as(ws.path(), MIDDLE, &[41]);
    without_writes(
        "an_interim_name_that_cannot_be_handed_to_the_cleanup_fails_the_rule",
        ws.path(),
    );
}

/// The record binds the name production now deploys, and the change renamed
/// the rule: the binding is let go first, and a record that cannot be written
/// fails the rule.
#[test]
fn a_binding_to_productions_name_that_cannot_be_let_go_fails_the_rule() {
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        let saved = [(OLD, marked())];
        unrecorded(Path::new(&ws), &saved, "record could not be updated");
        writes_again();
        return;
    }
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", OLD, "PRODUCTION");
    tip(ws.path());
    rule_file(ws.path(), "renamed.yaml", UUID, NEW, "STAGING");
    recorded_as(ws.path(), OLD, &[41]);
    bound_elsewhere_too(ws.path());
    without_writes(
        "a_binding_to_productions_name_that_cannot_be_let_go_fails_the_rule",
        ws.path(),
    );
}

/// A new staging name that cannot be recorded fails the rule: the tenant
/// holds a saved search no record names.
#[test]
fn a_staging_name_that_cannot_be_recorded_fails_the_rule() {
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        unrecorded(Path::new(&ws), &[], "record could not be written");
        writes_again();
        return;
    }
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", OLD, "PRODUCTION");
    tip(ws.path());
    rule_file(ws.path(), "renamed.yaml", UUID, NEW, "STAGING");
    without_writes(
        "a_staging_name_that_cannot_be_recorded_fails_the_rule",
        ws.path(),
    );
}

/// Another platform's binding in the rule's record, so letting go of Splunk's
/// rewrites the file rather than removes it.
fn bound_elsewhere_too(ws: &Path) {
    let held = concat!(
        "\"changes\": {\"sentinel_one\": {\"other\": [{\"number\": 41, \"platform\": \"github\", ",
        "\"recorded_at\": \"2026-12-21T10:15:00+00:00\", ",
        "\"url\": \"https://github.com/o/r/pull/41\", \"version\": 1}]}, "
    );
    let both = record(ws).replace("\"changes\": {", held).replace(
        "\"platforms\": {",
        "\"platforms\": {\"sentinel_one\": {\"other\": \"123\"}, ",
    );
    let path = ws.join(format!(".opentide/inflight/deployment/{UUID}.json"));
    std::fs::write(path, both).unwrap();
}

/// The record binds the very name production deploys and the change still
/// uses: the binding goes, and a record that cannot be written fails the rule.
#[test]
fn a_binding_to_an_unchanged_production_name_that_cannot_be_let_go_fails_the_rule() {
    if let Some(ws) = std::env::var_os(NO_WRITES) {
        let saved = [(OLD, marked())];
        unrecorded(Path::new(&ws), &saved, "record could not be updated");
        writes_again();
        return;
    }
    let ws = workspace_as("[\"PREVIEW\", \"RELEASE\"]", OLD, "PRODUCTION");
    tip(ws.path());
    rule_file(ws.path(), "renamed.yaml", UUID, OLD, "STAGING");
    recorded_as(ws.path(), OLD, &[41]);
    bound_elsewhere_too(ws.path());
    without_writes(
        "a_binding_to_an_unchanged_production_name_that_cannot_be_let_go_fails_the_rule",
        ws.path(),
    );
}

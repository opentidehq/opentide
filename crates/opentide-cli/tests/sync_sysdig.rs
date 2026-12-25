//! `opentide sync sysdig` through the CLI against a stand-in Sysdig tenant
//! (wiremock, a synthetic catalogue): the files it writes, a second run that
//! writes nothing, `--check` and its exit code, a failed read that keeps the
//! snapshot, and `--tenant` (#3452). No golden case reaches a tenant here:
//! a cassette is recorded, and this client has none yet.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
use cli::Cli;

use std::path::Path;

use opentide_cli::json::Json;
use wiremock::matchers::{method, path, query_param};
use wiremock::{Mock, MockServer, ResponseTemplate};

const TOKEN: &str = "sysdig-stand-in-token-0123";

/// Runs `opentide <argv>` in `ws`: the exit code, stdout and stderr.
fn cli(ws: &Path, argv: &[&str]) -> (i32, String, String) {
    let ran = Cli::at(ws).env("SYSDIG_SECURE_API_TOKEN", TOKEN).run(argv);
    (ran.code, ran.stdout, ran.stderr)
}

/// A workspace whose Sysdig tenants are `tenants`, each at `url`.
fn workspace(tenants: &[&str], url: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    let mut text = "[platform]\nenabled = true\nname = \"Sysdig\"\n".to_owned();
    for tenant in tenants {
        text.push_str(&format!(
            "\n[[tenants]]\nname = \"{tenant}\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
             url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
        ));
    }
    std::fs::write(platforms.join("sysdig.toml"), text).unwrap();
    dir
}

async fn get(server: &MockServer, route: &str, body: serde_json::Value) {
    Mock::given(method("GET"))
        .and(path(route))
        .respond_with(ResponseTemplate::new(200).set_body_json(body))
        .mount(server)
        .await;
}

/// The id of each policy of the snapshot of `eu3`, and whether it is enabled.
fn policies_enabled(ws: &Path) -> Vec<(i64, bool)> {
    let policies: serde_json::Value =
        serde_json::from_str(&read(ws, "eu3", "policies.json")).unwrap();
    policies
        .as_array()
        .unwrap()
        .iter()
        .map(|policy| {
            (
                policy["id"].as_i64().unwrap(),
                policy["enabled"].as_bool().unwrap(),
            )
        })
        .collect()
}

/// A synthetic tenant; `enabled` is the custom policy's state, so a test
/// can change the tenant between runs.
async fn tenant(server: &MockServer, enabled: bool) {
    server.reset().await;
    get(
        server,
        "/api/v2/policies",
        serde_json::json!([
            {"id": 20, "name": "Custom", "type": "falco", "enabled": enabled,
             "origin": "Secure UI", "templateId": 0, "ruleNames": ["Shell in container"]},
            {"id": 10, "name": "Managed", "type": "okta", "enabled": true,
             "origin": "Sysdig", "templateId": 4, "ruleNames": []},
        ]),
    )
    .await;
    get(
        server,
        "/api/secure/rules/summaries",
        serde_json::json!([{"ids": [3], "name": "Shell in container", "source": "syscall",
             "publishedBys": [{"origin": "Secure UI", "versionId": ""}]}]),
    )
    .await;
    get(
        server,
        "/api/secure/falco/macros/summaries",
        serde_json::json!([{"ids": [4], "name": "container", "publishedBys": []}]),
    )
    .await;
    get(
        server,
        "/api/secure/falco/lists/summaries",
        serde_json::json!([{"ids": [5], "name": "shells", "publishedBys": []}]),
    )
    .await;
    Mock::given(method("GET"))
        .and(path("/api/secure/falco/macros/groups"))
        .and(query_param("name", "container"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!([
            {"id": 4, "name": "container", "origin": "Secure UI", "versionId": null,
             "append": false, "condition": {"condition": "container.id != host"}}
        ])))
        .mount(server)
        .await;
    Mock::given(method("GET"))
        .and(path("/api/secure/falco/lists/groups"))
        .and(query_param("name", "shells"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!([
            {"id": 5, "name": "shells", "origin": "Secure UI", "versionId": null,
             "append": false, "items": {"items": ["bash", "sh"]}}
        ])))
        .mount(server)
        .await;
}

fn folder(ws: &Path, tenant: &str) -> std::path::PathBuf {
    ws.join(".opentide/catalogs/sysdig").join(tenant)
}

fn read(ws: &Path, tenant: &str, file: &str) -> String {
    std::fs::read_to_string(folder(ws, tenant).join(file)).unwrap()
}

fn document(out: &str) -> Json {
    Json::parse(out).unwrap_or_else(|_| panic!("not JSON: {out}"))
}

fn row(document: &Json) -> &Json {
    let Some(Json::Array(rows)) = document.get("tenants") else {
        panic!("no tenants in {document:?}")
    };
    &rows[0]
}

#[test]
fn a_sync_writes_the_snapshot_and_a_second_writes_nothing() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());

    let (code, out, err) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}{err}");
    let first = document(&out);
    assert_eq!(
        first.get("command").and_then(Json::as_str),
        Some("sync sysdig")
    );
    let row1 = row(&first);
    assert_eq!(row1.get("status").and_then(Json::as_str), Some("changed"));
    assert_eq!(
        row1.get("folder").and_then(Json::as_str),
        Some(".opentide/catalogs/sysdig/eu3")
    );
    assert_eq!(
        row1.get("changed").unwrap().to_compact(),
        r#"["policies.json","rules.json","macros.json","lists.json","meta.json"]"#
    );
    assert_eq!(
        row1.get("counts").unwrap().to_compact(),
        r#"{"policies":2,"rules":1,"macros":1,"lists":1}"#
    );
    assert_eq!(row1.get("requests").and_then(Json::as_u64), Some(6));
    // Read-only: only GETs reached the tenant.
    let requests = rt.block_on(server.received_requests()).unwrap();
    assert!(
        requests
            .iter()
            .all(|request| request.method.as_str() == "GET")
    );
    assert!(!out.contains(TOKEN) && !err.contains(TOKEN));

    // The files (sysdig-1.1): policies by id, keys sorted, two spaces, one
    // newline.
    let policies = read(ws.path(), "eu3", "policies.json");
    assert!(
        policies.starts_with(
            "[\n  {\n    \"enabled\": true,\n    \"id\": 10,\n    \"managed\": true,\n"
        ),
        "{policies}"
    );
    assert!(policies.ends_with("}\n]\n"), "{policies}");
    let rules = read(ws.path(), "eu3", "rules.json");
    assert!(!rules.contains("condition"), "{rules}");
    assert!(read(ws.path(), "eu3", "lists.json").contains("\"bash\""));
    let meta = read(ws.path(), "eu3", "meta.json");
    assert!(
        meta.contains(&format!("\"url\": \"{}\"", server.uri())),
        "{meta}"
    );
    assert!(meta.contains("\"tenant\": \"eu3\""), "{meta}");
    assert!(meta.contains("\"taken\": \""), "{meta}");

    // The same tenant again: nothing changes, nothing is written.
    let before: Vec<_> = ["policies.json", "meta.json"]
        .iter()
        .map(|file| {
            std::fs::metadata(folder(ws.path(), "eu3").join(file))
                .unwrap()
                .modified()
                .unwrap()
        })
        .collect();
    std::thread::sleep(std::time::Duration::from_millis(20));
    let (code, out, err) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}{err}");
    let second = document(&out);
    assert_eq!(
        row(&second).get("status").and_then(Json::as_str),
        Some("unchanged")
    );
    assert_eq!(row(&second).get("changed").unwrap().to_compact(), "[]");
    assert_eq!(read(ws.path(), "eu3", "meta.json"), meta);
    let after: Vec<_> = ["policies.json", "meta.json"]
        .iter()
        .map(|file| {
            std::fs::metadata(folder(ws.path(), "eu3").join(file))
                .unwrap()
                .modified()
                .unwrap()
        })
        .collect();
    assert_eq!(before, after);
    assert_eq!(
        second.get("message").and_then(Json::as_str),
        Some("Synced 1 tenant: the snapshot is unchanged")
    );
}

#[test]
fn check_fails_on_drift_writes_nothing_and_passes_once_synced() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());

    // No snapshot yet: every file differs, and none is written.
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--check"]);
    assert_eq!(code, 1, "{out}");
    let checked = document(&out);
    assert_eq!(
        checked
            .get("failure")
            .and_then(|f| f.get("code"))
            .and_then(Json::as_str),
        Some("sysdig_snapshot_drift")
    );
    assert_eq!(checked.get("status").and_then(Json::as_str), Some("issues"));
    assert_eq!(
        row(&checked).get("status").and_then(Json::as_str),
        Some("drift")
    );
    assert!(!folder(ws.path(), "eu3").exists());

    let (code, _, _) = cli(ws.path(), &["sync", "sysdig"]);
    assert_eq!(code, 0);
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--check"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        document(&out).get("message").and_then(Json::as_str),
        Some("The Sysdig snapshot matches 1 tenant")
    );

    // The tenant disables its policy: the check names the file, the
    // snapshot stays as it was.
    rt.block_on(tenant(&server, false));
    let kept = read(ws.path(), "eu3", "policies.json");
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--check"]);
    assert_eq!(code, 1, "{out}");
    assert_eq!(
        row(&document(&out)).get("changed").unwrap().to_compact(),
        r#"["policies.json","meta.json"]"#
    );
    assert_eq!(read(ws.path(), "eu3", "policies.json"), kept);
    let (code, _, _) = cli(ws.path(), &["sync", "sysdig"]);
    assert_eq!(code, 0);
    assert_eq!(policies_enabled(ws.path()), [(10, true), (20, false)]);
}

#[test]
fn a_failed_read_keeps_the_snapshot_and_fails_the_run() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let kept = read(ws.path(), "eu3", "macros.json");

    rt.block_on(async {
        Mock::given(method("GET"))
            .and(path("/api/secure/falco/lists/groups"))
            .respond_with(ResponseTemplate::new(500).set_body_string("down"))
            .with_priority(1)
            .mount(&server)
            .await;
        tenant_changed_macro(&server).await;
    });
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 1, "{out}");
    let failed = document(&out);
    assert_eq!(
        failed
            .get("failure")
            .and_then(|f| f.get("code"))
            .and_then(Json::as_str),
        Some("sysdig_sync_failed")
    );
    assert_eq!(
        row(&failed).get("error").and_then(Json::as_str),
        Some("GET /api/secure/falco/lists/groups?name=shells: HTTP 500: down")
    );
    assert_eq!(
        row(&failed).get("status").and_then(Json::as_str),
        Some("failed")
    );
    // The macro changed on the tenant, but nothing of a failed read is
    // written.
    assert_eq!(read(ws.path(), "eu3", "macros.json"), kept);
}

/// The macro's condition changed on the tenant (a higher priority answer).
async fn tenant_changed_macro(server: &MockServer) {
    Mock::given(method("GET"))
        .and(path("/api/secure/falco/macros/groups"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!([
            {"id": 4, "name": "container", "origin": "Secure UI",
             "condition": {"condition": "container.id != host and changed"}}
        ])))
        .with_priority(1)
        .mount(server)
        .await;
}

#[test]
fn tenant_selects_and_an_unknown_one_is_a_usage_error() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3", "lab"], &server.uri());

    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--tenant", "lab"]);
    assert_eq!(code, 0, "{out}");
    assert!(folder(ws.path(), "lab").join("meta.json").is_file());
    assert!(!folder(ws.path(), "eu3").exists());

    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--tenant", "labb"]);
    assert_eq!(code, 2, "{out}");
    let refused = document(&out);
    let failure = refused.get("failure").unwrap();
    assert_eq!(
        failure.get("argument").and_then(Json::as_str),
        Some("--tenant")
    );
    assert_eq!(
        failure.get("suggestion").and_then(Json::as_str),
        Some("lab")
    );

    // Without --tenant, every tenant.
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        document(&out)
            .get("summary")
            .and_then(|summary| summary.get("tenants"))
            .and_then(Json::as_u64),
        Some(2)
    );
}

#[test]
fn the_text_output_has_a_line_per_tenant() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    let (code, out, err) = cli(ws.path(), &["sync", "sysdig"]);
    assert_eq!(code, 0, "{out}{err}");
    let line = out
        .lines()
        .find(|line| line.contains("eu3"))
        .unwrap_or_else(|| panic!("no tenant line in {out}"));
    assert!(
        line.contains(
            "2 policies · 1 rule name · 1 macro · 1 list · changed: policies.json, rules.json, \
             macros.json, lists.json, meta.json · "
        ),
        "{line}"
    );
}

#[test]
fn a_workspace_without_sysdig_tenants_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join(".opentide/configurations/platforms")).unwrap();
    std::fs::create_dir_all(dir.path().join("objects")).unwrap();
    let (code, out, _) = cli(dir.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 2, "{out}");
    assert!(out.contains("sysdig has no tenants configured"), "{out}");
}

/// A snapshot checked out with CRLF line endings (`core.autocrlf`) is the
/// same snapshot: nothing is written, and `--check` passes.
#[test]
fn crlf_line_endings_are_no_change() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    for file in [
        "policies.json",
        "macros.json",
        "lists.json",
        "rules.json",
        "meta.json",
    ] {
        let path = folder(ws.path(), "eu3").join(file);
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::write(&path, text.replace('\n', "\r\n")).unwrap();
    }
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--check"]);
    assert_eq!(code, 0, "{out}");
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        row(&document(&out)).get("changed").unwrap().to_compact(),
        "[]"
    );
    assert!(read(ws.path(), "eu3", "meta.json").contains("\r\n"));
}

/// Two tenants whose names differ only by case would share a folder on
/// macOS and Windows: the second fails, the first is synced.
#[test]
fn tenants_whose_names_differ_only_by_case_do_not_share_a_folder() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["Prod", "prod"], &server.uri());
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 1, "{out}");
    let document = document(&out);
    let Some(Json::Array(rows)) = document.get("tenants") else {
        panic!("{out}")
    };
    assert_eq!(
        rows[0].get("status").and_then(Json::as_str),
        Some("changed")
    );
    assert_eq!(rows[1].get("status").and_then(Json::as_str), Some("failed"));
    assert!(
        rows[1]
            .get("error")
            .and_then(Json::as_str)
            .unwrap()
            .contains("only by case"),
        "{out}"
    );
    assert!(folder(ws.path(), "Prod").join("meta.json").is_file());
}

/// `meta.json` is rewritten when its tenant or URL is not the run's, even
/// when the data is the same (and `--check` reports it), and a deleted one
/// is written back, as without it the workspace has no snapshot.
#[test]
fn meta_follows_the_tenants_url_and_is_written_back_when_missing() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);

    // The same tenant reached by another URL: the data is the same, the
    // meta is not.
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let text = std::fs::read_to_string(&config).unwrap();
    let moved = server.uri().replace("127.0.0.1", "localhost");
    std::fs::write(&config, text.replace(&server.uri(), &moved)).unwrap();
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--check"]);
    assert_eq!(code, 1, "{out}");
    assert_eq!(
        row(&document(&out)).get("changed").unwrap().to_compact(),
        r#"["meta.json"]"#
    );
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        row(&document(&out)).get("changed").unwrap().to_compact(),
        r#"["meta.json"]"#
    );
    assert!(read(ws.path(), "eu3", "meta.json").contains(&moved));

    std::fs::remove_file(folder(ws.path(), "eu3").join("meta.json")).unwrap();
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        row(&document(&out)).get("changed").unwrap().to_compact(),
        r#"["meta.json"]"#
    );
}

/// The URL a snapshot records holds no credential: the user and password
/// of the tenant's `url` stay out of `meta.json`, which users commit.
#[test]
fn meta_records_the_url_without_its_credentials() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let with_password = server.uri().replace("http://", "http://admin:hunter2@");
    let ws = workspace(&["eu3"], &with_password);
    let (code, out, err) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}{err}");
    let meta = read(ws.path(), "eu3", "meta.json");
    assert!(
        meta.contains(&format!("\"url\": \"{}\"", server.uri())),
        "{meta}"
    );
    assert!(
        !meta.contains("hunter2") && !meta.contains("admin"),
        "{meta}"
    );
    assert!(!out.contains("hunter2") && !err.contains("hunter2"));
}

/// A tenant whose name is no folder name (`../x`) fails and writes nothing
/// anywhere: not beside the snapshots, not outside them.
#[test]
fn a_tenant_name_that_leaves_the_folder_is_refused_and_writes_nothing() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["../x"], &server.uri());
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 1, "{out}");
    let failed = document(&out);
    assert_eq!(
        failed
            .get("failure")
            .and_then(|f| f.get("code"))
            .and_then(Json::as_str),
        Some("sysdig_sync_failed")
    );
    assert!(
        row(&failed)
            .get("error")
            .and_then(Json::as_str)
            .unwrap()
            .contains("cannot name a snapshot folder"),
        "{out}"
    );
    assert!(!ws.path().join(".opentide/catalogs").exists());
    // No request reached the tenant either.
    assert!(rt.block_on(server.received_requests()).unwrap().is_empty());
}

/// What a write that did not finish left beside the snapshot (its staged
/// or old folder) is cleared by the next one, and is never a tenant. Only
/// those go: another tenant whose name looks like one, and a file that is
/// not one, stay.
#[test]
fn a_sync_clears_what_an_unfinished_one_left() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    let base = ws.path().join(".opentide/catalogs/sysdig");
    for left in [".eu3.staging-1", ".eu3.old-2"] {
        std::fs::create_dir_all(base.join(left)).unwrap();
        std::fs::write(base.join(left).join("meta.json"), "{}").unwrap();
    }
    std::fs::create_dir_all(base.join("lab.old-1")).unwrap();
    std::fs::write(base.join("lab.old-1").join("meta.json"), "{}").unwrap();
    std::fs::write(base.join(".eu3.notes"), "mine").unwrap();
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let mut names: Vec<String> = std::fs::read_dir(&base)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, [".eu3.notes", "eu3", "lab.old-1"]);
    std::fs::remove_dir_all(base.join("lab.old-1")).unwrap();
    std::fs::remove_file(base.join(".eu3.notes")).unwrap();
    // A second sync that changes a file leaves nothing beside it either.
    rt.block_on(tenant(&server, false));
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let names: Vec<String> = std::fs::read_dir(&base)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, ["eu3"]);
    assert_eq!(policies_enabled(ws.path()), [(10, true), (20, false)]);
}

/// A write stopped between its two renames leaves the snapshot only in
/// `.<tenant>.old-<pid>`: --check reads it there, and the next sync puts
/// it back (its files keep their times) instead of clearing it.
#[test]
fn a_snapshot_left_aside_by_a_stopped_write_is_put_back() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let base = ws.path().join(".opentide/catalogs/sysdig");
    let policies = base.join("eu3").join("policies.json");
    let earlier = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
    std::fs::File::options()
        .write(true)
        .open(&policies)
        .unwrap()
        .set_modified(earlier)
        .unwrap();
    std::fs::rename(base.join("eu3"), base.join(".eu3.old-41")).unwrap();
    std::fs::create_dir_all(base.join(".eu3.staging-41")).unwrap();

    // --check reads the snapshot where the stopped write left it.
    let (code, _, _) = cli(ws.path(), &["sync", "sysdig", "--check"]);
    assert_eq!(code, 0);
    assert!(!base.join("eu3").exists());

    // The sync puts it back: nothing changed, nothing written.
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let names: Vec<String> = std::fs::read_dir(&base)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, ["eu3"]);
    assert_eq!(
        std::fs::metadata(&policies).unwrap().modified().unwrap(),
        earlier
    );
}

/// A sync of tenant `a` clears only `a`'s leftovers: tenant `a.b`'s are
/// its own.
#[test]
fn a_sync_leaves_another_tenants_leftovers() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["a"], &server.uri());
    let base = ws.path().join(".opentide/catalogs/sysdig");
    for left in [".a.staging-1", ".a.b.staging-1", ".a.b.old-2"] {
        std::fs::create_dir_all(base.join(left)).unwrap();
    }
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let mut names: Vec<String> = std::fs::read_dir(&base)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, [".a.b.old-2", ".a.b.staging-1", "a"]);
}

/// A sync writes only the files that changed: the others keep their bytes
/// and their times.
#[test]
fn a_sync_writes_only_the_files_that_changed() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    let time = |file: &str| {
        std::fs::metadata(folder(ws.path(), "eu3").join(file))
            .unwrap()
            .modified()
            .unwrap()
    };
    let kept = ["rules.json", "macros.json", "lists.json"].map(time);
    let policies = time("policies.json");
    std::thread::sleep(std::time::Duration::from_millis(20));
    rt.block_on(tenant(&server, false));
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        row(&document(&out)).get("changed").unwrap().to_compact(),
        r#"["policies.json","meta.json"]"#
    );
    assert_eq!(["rules.json", "macros.json", "lists.json"].map(time), kept);
    assert_ne!(time("policies.json"), policies);
}

/// `--check` over two tenants, one of which drifted: the failure and the
/// next step name that one only.
#[test]
fn check_names_only_the_tenants_that_drifted() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let (prod, lab) = rt.block_on(async {
        let prod = MockServer::start().await;
        let lab = MockServer::start().await;
        tenant(&prod, true).await;
        tenant(&lab, true).await;
        (prod, lab)
    });
    let ws = workspace(&["prod"], &prod.uri());
    let config = ws
        .path()
        .join(".opentide/configurations/platforms/sysdig.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    text.push_str(&format!(
        "\n[[tenants]]\nname = \"lab\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\n\
         url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
        lab.uri()
    ));
    std::fs::write(&config, text).unwrap();
    assert_eq!(cli(ws.path(), &["sync", "sysdig"]).0, 0);
    rt.block_on(tenant(&lab, false));
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig", "--check"]);
    assert_eq!(code, 1, "{out}");
    let checked = document(&out);
    assert_eq!(
        checked.get("message").and_then(Json::as_str),
        Some("The Sysdig snapshot of lab differs from the tenant: run opentide sync sysdig")
    );
    let Some(Json::Array(next)) = checked.get("next_actions") else {
        panic!("{out}")
    };
    let commands: Vec<Option<&str>> = next
        .iter()
        .map(|action| action.get("command").and_then(Json::as_str))
        .collect();
    assert_eq!(commands, [Some("opentide --json sync sysdig --tenant lab")]);
}

/// A snapshot a stopped write moved aside cannot be put back over a link that
/// leads nowhere: the tenant fails and the old copy stays.
#[test]
fn a_snapshot_that_cannot_be_put_back_fails_the_tenant() {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(MockServer::start());
    rt.block_on(tenant(&server, true));
    let ws = workspace(&["eu3"], &server.uri());
    let base = ws.path().join(".opentide/catalogs/sysdig");
    std::fs::create_dir_all(base.join(".eu3.old-1")).unwrap();
    std::fs::write(base.join(".eu3.old-1/rules.json"), "kept").unwrap();
    std::os::unix::fs::symlink("nowhere", base.join("eu3")).unwrap();
    let (code, out, _) = cli(ws.path(), &["--json", "sync", "sysdig"]);
    assert_eq!(code, 1, "{out}");
    let failed = document(&out);
    let error = row(&failed).get("error").and_then(Json::as_str).unwrap();
    assert!(
        error.starts_with("cannot restore the snapshot of .opentide/catalogs/sysdig/eu3: "),
        "{error}"
    );
    assert_eq!(
        std::fs::read_to_string(base.join(".eu3.old-1/rules.json")).unwrap(),
        "kept"
    );
}

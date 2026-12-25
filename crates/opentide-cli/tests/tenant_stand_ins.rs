//! What `opentide sync splunk` and `opentide generate extract defender` say
//! when a tenant cannot be read or written, through the command line against a
//! stand-in tenant installed as the run's transport. A test binary of its own:
//! the transport is the process's while installed.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use cli::Cli;

use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::json::Json;
use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use serde_json::Value;
use tokio_util::sync::CancellationToken;

const TOKEN: &str = "splunk-stand-in-token-0123";

/// The stand-in tenant: it has no macros, keeps the requests it saw, and
/// refuses the listing when told to.
#[derive(Clone, Debug, Default)]
struct Stand(Arc<Mutex<Held>>);

#[derive(Debug, Default)]
struct Held {
    seen: Vec<String>,
    refuse_list: bool,
}

impl Transport for Stand {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let mut held = self.0.lock().unwrap();
        held.seen
            .push(format!("{} {}", request.method(), request.url().path()));
        let (status, body) = if held.refuse_list {
            (
                400,
                r#"{"messages": [{"type": "ERROR", "text": "Bad listing"}]}"#,
            )
        } else {
            (200, r#"{"entry": []}"#)
        };
        let url = request.url().clone();
        Box::pin(async move {
            let mut headers = HeaderMap::new();
            headers.insert("content-type", "application/json".parse().unwrap());
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                headers,
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body.as_bytes().to_vec()),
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

/// Runs `opentide --json sync splunk` in `ws` against *stand*: the exit
/// code and the document.
fn sync(stand: &Stand, ws: &Path) -> (i32, Json) {
    let _installed = transport::install(Arc::new(stand.clone()));
    let ran = Cli::at(ws)
        .env("SPLUNK_TOKEN", TOKEN)
        .run(&["--json", "sync", "splunk"]);
    let out = output_schema::checked_stdout(ran.stdout);
    let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{}", ran.stderr));
    (ran.code, document)
}

/// A workspace whose Splunk tenant is `prod`, with *setup* added to its setup
/// and *rest* after it.
fn workspace(setup: &str, rest: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    std::fs::write(
        platforms.join("splunk.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Splunk\"\n\n[[tenants]]\nname = \"prod\"\n\
             [tenants.setup]\nurl = \"splunk.invalid\"\napp = \"search\"\n\
             token = \"$SPLUNK_TOKEN\"\n{setup}{rest}"
        ),
    )
    .unwrap();
    dir
}

/// A further tenant `name` whose token is `token`.
fn tenant(name: &str, token: &str) -> String {
    format!(
        "\n[[tenants]]\nname = \"{name}\"\n[tenants.setup]\nurl = \"splunk.invalid\"\n\
         token = \"{token}\"\n"
    )
}

/// Each tenant row's name, status and error.
fn rows(document: &Json) -> Vec<(String, String, String)> {
    let Some(Json::Array(rows)) = document.get("tenants") else {
        panic!("{}", document.to_compact())
    };
    let text = |row: &Json, key: &str| {
        row.get(key)
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    rows.iter()
        .map(|row| (text(row, "tenant"), text(row, "status"), text(row, "error")))
        .collect()
}

#[test]
fn a_sync_records_the_management_port_the_setup_names() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let ws = workspace("port = \"9000\"\n", "");
    let (code, document) = sync(&Stand::default(), ws.path());
    assert_eq!(code, 0, "{}", document.to_compact());
    let meta = std::fs::read_to_string(ws.path().join(".opentide/catalogs/splunk/prod/meta.json"))
        .unwrap();
    let meta: Value = serde_json::from_str(&meta).unwrap();
    assert_eq!(meta["url"], "https://splunk.invalid:9000");
}

#[test]
fn a_refused_listing_fails_the_run_and_keeps_the_snapshot() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let ws = workspace("", "");
    assert_eq!(sync(&stand, ws.path()).0, 0);
    let folder = ws.path().join(".opentide/catalogs/splunk/prod");
    let files = || {
        ["macros.json", "meta.json"].map(|file| std::fs::read_to_string(folder.join(file)).unwrap())
    };
    let before = files();
    stand.0.lock().unwrap().refuse_list = true;
    let (code, document) = sync(&stand, ws.path());
    assert_eq!(code, 1, "{}", document.to_compact());
    let (name, status, error) = rows(&document).remove(0);
    assert_eq!((name.as_str(), status.as_str()), ("prod", "failed"));
    assert!(error.contains("Bad listing"), "{error}");
    let said = format!("Splunk sync failed on prod: {error}");
    let text = |key: &str| document.get(key).and_then(Json::as_str);
    assert_eq!(text("message"), Some(said.as_str()));
    assert_eq!(text("error"), Some(said.as_str()));
    assert_eq!(
        document
            .get("failure")
            .and_then(|failure| failure.get("code"))
            .and_then(Json::as_str),
        Some("splunk_sync_failed")
    );
    assert_eq!(files(), before);
}

#[test]
fn a_tenant_that_cannot_be_synced_says_why_and_the_others_are_synced() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let stand = Stand::default();
    let others = [
        tenant("../x", "$SPLUNK_TOKEN"),
        tenant("Prod", "$SPLUNK_TOKEN"),
        tenant("lab", "$SPLUNK_LAB_TOKEN"),
    ]
    .concat();
    let ws = workspace("", &others);
    let (code, document) = sync(&stand, ws.path());
    assert_eq!(code, 1, "{}", document.to_compact());
    let row = |name: &str, status: &str, error: &str| {
        (name.to_owned(), status.to_owned(), error.to_owned())
    };
    assert_eq!(
        rows(&document),
        [
            row("prod", "changed", ""),
            row(
                "../x",
                "failed",
                "the tenant name \"../x\" cannot name a snapshot folder: rename the tenant"
            ),
            row(
                "Prod",
                "failed",
                "another tenant's name differs from \"Prod\" only by case, so their \
                 snapshots would share a folder: rename one of them"
            ),
            row(
                "lab",
                "failed",
                "Splunk credentials are unset ($SPLUNK_LAB_TOKEN). Set those environment \
                 variables, then run the command again."
            ),
        ]
    );
    // Only `prod` was asked, and only it has a snapshot.
    assert_eq!(
        stand.0.lock().unwrap().seen,
        ["GET /servicesNS/-/-/configs/conf-macros"]
    );
    let folders: Vec<String> = std::fs::read_dir(ws.path().join(".opentide/catalogs/splunk"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(folders, ["prod"]);
}

/// A snapshot a stopped write moved aside cannot be put back over a link that
/// leads nowhere: the tenant fails and the old copy stays.
#[test]
fn a_snapshot_that_cannot_be_put_back_fails_the_tenant() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let ws = workspace("", "");
    let base = ws.path().join(".opentide/catalogs/splunk");
    std::fs::create_dir_all(base.join(".prod.old-1")).unwrap();
    std::fs::write(base.join(".prod.old-1/macros.json"), "kept").unwrap();
    std::os::unix::fs::symlink("nowhere", base.join("prod")).unwrap();
    let (code, document) = sync(&Stand::default(), ws.path());
    assert_eq!(code, 1, "{}", document.to_compact());
    let (_, status, error) = rows(&document).remove(0);
    assert_eq!(status, "failed");
    assert!(
        error.starts_with("cannot restore the snapshot of .opentide/catalogs/splunk/prod: "),
        "{error}"
    );
    assert_eq!(
        std::fs::read_to_string(base.join(".prod.old-1/macros.json")).unwrap(),
        "kept"
    );
}

/// A Microsoft tenant whose sign-in answers `token` and whose rule listing
/// answers `rules`.
#[derive(Clone, Debug)]
struct Graph {
    token: u16,
    rules: u16,
}

impl Transport for Graph {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let url = request.url().clone();
        let (status, body) = if url.host_str() == Some("login.microsoftonline.com") {
            (
                self.token,
                if self.token == 200 {
                    r#"{"access_token": "t", "token_type": "Bearer", "expires_in": 3600}"#
                } else {
                    r#"{"error": "invalid_client", "error_description": "AADSTS7000215"}"#
                },
            )
        } else {
            (self.rules, r#"{"value": []}"#)
        };
        Box::pin(async move {
            let mut headers = HeaderMap::new();
            headers.insert("content-type", "application/json".parse().unwrap());
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                headers,
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body.as_bytes().to_vec()),
            ))
        })
    }
}

impl TransportFactory for Graph {
    fn make(&self, _spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, transport::SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

/// A Defender tenant that does not let the import in ends it, named, with
/// nothing written.
#[test]
fn a_defender_tenant_that_refuses_the_import_ends_it_with_its_name() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    for (graph, said) in [
        (
            Graph {
                token: 401,
                rules: 200,
            },
            "cannot authenticate against Microsoft Defender tenant 'lab' with its configuration",
        ),
        (
            Graph {
                token: 200,
                rules: 403,
            },
            "Listing Microsoft Defender detection rules on tenant lab failed with HTTP 403 \
             Forbidden",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let platforms = dir.path().join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("microsoft_defender.toml"),
            "[platform]\nenabled = true\nname = \"Microsoft Defender\"\n\n[[tenants]]\n\
             name = \"lab\"\n[tenants.setup]\n\
             tenant_id = \"00000000-0000-4000-8000-00000000de1d\"\n\
             client_id = \"00000000-0000-4000-8000-00000000c11d\"\n\
             client_secret = \"$DEFENDER_CLIENT_SECRET\"\n",
        )
        .unwrap();
        let _installed = transport::install(Arc::new(graph));
        let ran = Cli::at(dir.path())
            .env("DEFENDER_CLIENT_SECRET", TOKEN)
            .run(&["--json", "generate", "extract", "defender"]);
        let out = output_schema::checked_stdout(ran.stdout);
        let document = Json::parse(&out).unwrap_or_else(|_| panic!("{out}\n{}", ran.stderr));
        assert_eq!(ran.code, 1, "{out}");
        assert_eq!(
            document.get("message").and_then(Json::as_str),
            Some(said),
            "{out}"
        );
        let written = std::fs::read_dir(dir.path().join("Imported"))
            .unwrap()
            .count();
        assert_eq!(written, 0);
    }
}

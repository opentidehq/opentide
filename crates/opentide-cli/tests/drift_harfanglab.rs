//! `opentide drift` of a HarfangLab YARA rule through the CLI flow, over a stand-in tenant
//! (wiremock): a change of kind leaves a Sigma rule of the same uuid live, which drift notes
//! `harfanglab_rule_leftover` beside the YARA rule's own state (drift 1.18, harfanglab-1.0
//! 1.20, #4224). The stand-in is synthetic, not a recorded tenant.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::env::Env;
use serde_json::{Value, json};
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// `tests/fixtures/harfanglab/harfanglab-yara.yaml`'s uuid.
const UUID: &str = "00000000-0000-4000-8003-000000000018";

/// The id the tenant gave the YARA file, which deployment state records.
const ID: &str = "41";

/// A workspace with one HarfangLab tenant at `url`, whose Sigma source is `sigma-src`, and
/// one YARA rule, whose id the deployment state records.
fn workspace(url: &str) -> tempfile::TempDir {
    workspace_with(url, Some(ID), true, "STAGING")
}

/// [`workspace`], its YARA rule's id recorded when *recorded* names one, the tenant's YARA
/// source `yara-src` when *yara_source*, and the rule's HarfangLab block at *status*.
fn workspace_with(
    url: &str,
    recorded: Option<&str>,
    yara_source: bool,
    status: &str,
) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let yara_source = if yara_source {
        "yara_source_id = \"yara-src\"\n"
    } else {
        ""
    };
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("harfanglab.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \"soc\"\n\
             strategies = [\"PREVIEW\", \"RELEASE\"]\n[tenants.setup]\nssl = true\n\
             url = \"{url}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
             sigma_source_id = \"sigma-src\"\n{yara_source}"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    let rule = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/harfanglab/harfanglab-yara.yaml"),
    )
    .unwrap()
    .replace("    status: STAGING", &format!("    status: {status}"));
    std::fs::write(rules.join("loader.yaml"), rule).unwrap();
    let Some(id) = recorded else {
        return dir;
    };
    let state_dir = dir.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&state_dir).unwrap();
    std::fs::write(
        state_dir.join(format!("{UUID}.json")),
        format!(
            "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"harfanglab\": {{\"soc\": \
             \"{id}\"}}}}, \"schema\": \"deployment.state::1.0\"}}\n"
        ),
    )
    .unwrap();
    dir
}

/// The tenant's complete list of YARA files, one page: each `(id, marker, source)`.
async fn lists(server: &MockServer, files: &[(&str, &str, &str)]) {
    let results: Vec<Value> = files
        .iter()
        .map(|(id, marker, source)| {
            json!({
                "id": id,
                "content": format!("rule r {{ meta: id = \"{marker}\" condition: true }}"),
                "source_id": source,
            })
        })
        .collect();
    Mock::given(method("GET"))
        .and(path("/api/data/threat_intelligence/YaraFile/"))
        .respond_with(
            ResponseTemplate::new(200)
                .set_body_json(json!({"count": results.len(), "next": null, "results": results})),
        )
        .mount(server)
        .await;
}

/// A tenant that holds no YARA file at the recorded id nor any in its list, and answers its
/// Sigma rule with `sigma`. The list proves the file gone (harfanglab-1.0, "Drift read-back").
fn tenant(runtime: &tokio::runtime::Runtime, sigma: (u16, Value)) -> MockServer {
    runtime.block_on(async {
        let server = MockServer::start().await;
        lists(&server, &[]).await;
        Mock::given(method("GET"))
            .and(path(format!(
                "/api/data/threat_intelligence/YaraFile/{ID}/"
            )))
            .respond_with(ResponseTemplate::new(404).set_body_json(json!({"detail": "Not found."})))
            .mount(&server)
            .await;
        Mock::given(method("GET"))
            .and(path(format!(
                "/api/data/threat_intelligence/SigmaRule/{UUID}/"
            )))
            .respond_with(ResponseTemplate::new(sigma.0).set_body_json(sigma.1))
            .mount(&server)
            .await;
        server
    })
}

/// The one finding's state and notes.
fn finding(sigma: (u16, Value)) -> (String, Value) {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let server = tenant(&runtime, sigma);
    let ws = workspace(&server.uri());
    drift(&ws)
}

/// `opentide drift` of `ws`: the one finding's state and notes.
fn drift(ws: &tempfile::TempDir) -> (String, Value) {
    let findings = findings(ws);
    let [row] = findings.as_slice() else {
        panic!("one finding: {findings:?}");
    };
    (
        row.get("state").unwrap().as_str().unwrap().to_owned(),
        serde_json::to_value(row.get("notes").unwrap()).unwrap(),
    )
}

/// `opentide drift` of `ws`: its listed findings.
fn findings(ws: &tempfile::TempDir) -> Vec<Value> {
    report(ws)["findings"].as_array().unwrap().clone()
}

/// `opentide drift` of `ws`: its document.
fn report(ws: &tempfile::TempDir) -> Value {
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN", "hl-test-token-only")]);
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = run_with(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &opentide_connectors::builtin(),
    );
    serde_json::to_value(&report.outcome.data).unwrap()
}

/// The YARA rule's state is its own (here `missing`); the Sigma rule of its uuid in the
/// tenant's Sigma source adds the note, never changing the state.
#[test]
fn a_sigma_rule_left_beside_a_yara_rule_is_noted() {
    let held = json!({"id": UUID, "name": "Loader", "source_id": "sigma-src"});
    assert_eq!(
        finding((200, held)),
        ("missing".to_owned(), json!(["harfanglab_rule_leftover"]))
    );
}

/// A Sigma rule of another source, or none on the tenant, notes nothing.
#[test]
fn no_sigma_rule_of_the_tenant_s_source_notes_nothing() {
    for sigma in [
        (
            200,
            json!({"id": UUID, "name": "Loader", "source_id": "another-src"}),
        ),
        (404, json!({"detail": "Not found."})),
    ] {
        assert_eq!(
            finding(sigma.clone()),
            ("missing".to_owned(), json!([])),
            "{sigma:?}"
        );
    }
}

/// The YARA file deploy writes to a stand-in tenant from `ws`, as HarfangLab holds it: the
/// `PUT`'s body without its `overwrite`.
fn deployed(
    ws: &tempfile::TempDir,
    runtime: &tokio::runtime::Runtime,
    server: &MockServer,
) -> Value {
    use opentide_cli::commands::deploy_send::{
        Args as Deploy, Context as DeployContext, Lines, run,
    };
    use opentide_cli::render::outcome::Console;
    use opentide_cli::render::text::Colour;
    runtime.block_on(async {
        Mock::given(method("PUT"))
            .and(path(format!(
                "/api/data/threat_intelligence/YaraFile/{ID}/"
            )))
            .respond_with(
                ResponseTemplate::new(200).set_body_json(json!({"status": [{"status": true}]})),
            )
            .expect(1)
            .mount(server)
            .await;
    });
    let env = Env::from_pairs([("HARFANGLAB_API_TOKEN", "hl-test-token-only")]);
    let never = || false;
    let sent = run(
        &Deploy {
            strategies: vec!["PREVIEW".into(), "RELEASE".into()],
            uuids: vec![UUID.to_owned()],
            platform: Some("harfanglab".to_owned()),
            keep_deprecated: Some(true),
            ..Deploy::default()
        },
        &DeployContext {
            repo: Some(ws.path().to_str().unwrap()),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry: &opentide_connectors::builtin(),
            lines: Lines {
                sink: std::sync::Arc::new(std::sync::Mutex::new(std::io::sink())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: true,
                quiet: true,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
    );
    assert_eq!(
        sent.result.exit,
        opentide_cli::commands::result::ExitCode::Success
    );
    let requests = runtime.block_on(server.received_requests()).unwrap();
    let put = requests
        .iter()
        .find(|request| request.method.as_str() == "PUT")
        .unwrap();
    let mut held: Value = serde_json::from_slice(&put.body).unwrap();
    held.as_object_mut().unwrap().remove("overwrite");
    held
}

/// A YARA rule the tenant holds as deployed is `in_sync`, and drift still lists it, with the
/// note, when the Sigma rule of its uuid is left in the tenant's Sigma source.
#[test]
fn an_in_sync_yara_rule_is_listed_with_the_note() {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let server = runtime.block_on(MockServer::start());
    let ws = workspace(&server.uri());
    let held = deployed(&ws, &runtime, &server);
    runtime.block_on(async {
        server.reset().await;
        Mock::given(method("GET"))
            .and(path(format!(
                "/api/data/threat_intelligence/YaraFile/{ID}/"
            )))
            .respond_with(ResponseTemplate::new(200).set_body_json(held))
            .mount(&server)
            .await;
        Mock::given(method("GET"))
            .and(path(format!(
                "/api/data/threat_intelligence/SigmaRule/{UUID}/"
            )))
            .respond_with(
                ResponseTemplate::new(200)
                    .set_body_json(json!({"id": UUID, "name": "Loader", "source_id": "sigma-src"})),
            )
            .mount(&server)
            .await;
    });
    assert_eq!(
        drift(&ws),
        ("in_sync".to_owned(), json!(["harfanglab_rule_leftover"]))
    );
}

/// #4389: a YARA rule with no recorded id is no longer `not_deployed`. Drift finds its file by
/// the marker in the tenant's YARA source, reads it, and names it by the id the tenant gave it;
/// with no file found it is `missing`, and named by no id (drift.md, "Remote id").
#[test]
fn an_unbound_yara_rule_is_found_by_its_marker_and_named_by_the_tenant_s_id() {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let found = |files: &[(&str, &str, &str)]| {
        let server = runtime.block_on(async {
            let server = MockServer::start().await;
            lists(&server, files).await;
            Mock::given(method("GET"))
                .and(path("/api/data/threat_intelligence/YaraFile/42/"))
                .respond_with(ResponseTemplate::new(200).set_body_json(json!({
                    "id": "42",
                    "name": "Another name",
                    "content": "rule r { condition: true }",
                    "source_id": "yara-src",
                })))
                .mount(&server)
                .await;
            server
        });
        let ws = workspace_with(&server.uri(), None, true, "STAGING");
        let findings = findings(&ws);
        let [row] = findings.as_slice() else {
            panic!("one finding: {findings:?}");
        };
        (row["state"].clone(), row["remote_id"].clone())
    };
    assert_eq!(
        found(&[("42", UUID, "yara-src"), ("43", UUID, "another-src")]),
        (json!("drifted"), json!("42"))
    );
    assert_eq!(
        found(&[("43", UUID, "another-src")]),
        (json!("missing"), Value::Null)
    );
}

/// #4389: deploy sends nothing for a YARA rule to delete with no recorded id on a tenant that
/// names no YARA source (#4194), so drift skips it as before: no object, and nothing asked.
/// With a source, a rule to delete or disable is read by the lookup (none found: `in_sync`).
/// A rule deploy would write, with no source, stays `unreadable`: it does not compile (the
/// file's `source_id`), as before this change, and neither does one to disable.
#[test]
fn a_yara_rule_to_delete_with_no_binding_and_no_yara_source_is_skipped() {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    // (objects, in sync, the listed findings' state and reason, the YARA requests made)
    let run = |yara_source: bool, status: &str| {
        let server = runtime.block_on(async {
            let server = MockServer::start().await;
            lists(&server, &[]).await;
            server
        });
        let ws = workspace_with(&server.uri(), None, yara_source, status);
        let report = report(&ws);
        let rows: Vec<(Value, Value)> = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| (row["state"].clone(), row["reason"].clone()))
            .collect();
        let asked = runtime
            .block_on(server.received_requests())
            .unwrap()
            .iter()
            .filter(|request| request.url.path().contains("YaraFile"))
            .count();
        (
            report["summary"]["objects"].clone(),
            report["summary"]["in_sync"].clone(),
            rows,
            asked,
        )
    };
    assert_eq!(run(false, "REMOVED"), (json!(0), json!(0), vec![], 0));
    assert_eq!(run(true, "REMOVED"), (json!(1), json!(1), vec![], 1));
    assert_eq!(run(true, "DISABLED"), (json!(1), json!(1), vec![], 1));
    assert_eq!(
        run(false, "STAGING"),
        (
            json!(1),
            json!(0),
            vec![(
                json!("unreadable"),
                json!("rule not compiled (compile_missing_field)")
            )],
            0
        )
    );
}

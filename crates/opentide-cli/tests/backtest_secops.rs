//! `opentide backtest` on a Google SecOps tenant (#3647): a YARA-L rule holds
//! no search, so the command plans it natively, as the SDK does (`plan_rule`),
//! and measures it through the tenant's `legacyRunTestRule` only, never a
//! UDM search or a retrohunt. The tenant is a stand-in (wiremock) that answers
//! the test rule and the access token; anything else it is asked is a 404.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_cli::commands::backtest::{Args, Context, run};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

const NOW: &str = "2026-12-04T05:00:00Z";
const INSTANCE: &str = "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6";
const RUN: &str = "/v1alpha/projects/acme-secops/locations/eu/instances/3f0ac524-5ae1-4bfd-b86d-53afc953e7e6/legacy:legacyRunTestRule";

/// The 0.28.0 fixture rule, `process`, released.
fn process_rule() -> String {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml");
    std::fs::read_to_string(file)
        .unwrap()
        .replace("status: STAGING", "status: PRODUCTION")
}

/// A workspace whose one tenant, `secops-eu`, is the stand-in at `endpoint`,
/// and the environment whose Application Default Credentials take their token
/// there.
fn workspace(endpoint: &str) -> (tempfile::TempDir, Env) {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("google_secops.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"secops-eu\"\nstrategies = \
             [\"RELEASE\"]\n[tenants.setup]\nssl = false\nproject = \"acme-secops\"\nlocation = \
             \"eu\"\ninstance = \"{INSTANCE}\"\nendpoint = \"{endpoint}\"\ndeletion = \
             \"archive\"\n"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(rules.join("process.yaml"), process_rule()).unwrap();
    let adc = dir.path().join("adc.json");
    std::fs::write(
        &adc,
        format!(
            r#"{{"type": "authorized_user", "client_id": "cid", "client_secret": "cs",
                "refresh_token": "rt", "token_uri": "{endpoint}/token"}}"#
        ),
    )
    .unwrap();
    let env = Env::from_pairs([(
        "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
        adc.to_str().unwrap().to_owned(),
    )]);
    (dir, env)
}

#[test]
fn a_yara_l_rule_is_planned_natively_and_measured_through_the_test_rule_only() {
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();
    let server = runtime.block_on(MockServer::start());
    runtime.block_on(async {
        Mock::given(method("POST"))
            .and(path("/token"))
            .respond_with(ResponseTemplate::new(200).set_body_json(
                serde_json::json!({"access_token": "ya29.test", "expires_in": 3600}),
            ))
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .and(path(RUN))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "detections": [{"id": "de_0001", "detectionTime": "2026-12-01T10:00:00Z"}],
                "progressPercent": 100
            })))
            .mount(&server)
            .await;
    });
    let (ws, env) = workspace(&server.uri());
    let stop = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = run(
        &Args {
            all: true,
            tenants: vec!["secops-eu".into()],
            ..Args::default()
        },
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &stop,
            now: NOW.parse().unwrap(),
        },
    );

    let results = report.outcome.data["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{:?}", report.outcome);
    let result = &results[0];
    assert_eq!(
        result.get("plan").and_then(Json::as_str),
        Some("native"),
        "{result:?}"
    );
    assert_eq!(
        result.get("fidelity").and_then(Json::as_str),
        Some("native")
    );
    // The one detection the tenant answered, in one call of the test rule.
    assert_eq!(result.get("alerts"), Some(&Json::Int(1)), "{result:?}");
    assert_eq!(
        result.get("queries_sent"),
        Some(&Json::Int(1)),
        "{result:?}"
    );

    // Only the token and the test rule were asked: no search, no retrohunt.
    let asked: Vec<String> = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| request.url.path().to_owned())
        .collect();
    assert!(asked.iter().any(|asked| asked == RUN), "{asked:?}");
    for asked in &asked {
        assert!(
            asked == "/token" || asked == RUN,
            "unexpected request to {asked}"
        );
    }
}

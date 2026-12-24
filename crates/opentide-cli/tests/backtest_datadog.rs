//! `opentide backtest` on a Datadog tenant that allows its historical job
//! (`[tenants.backtest] native_jobs = true`, #3667): the command tells the
//! backtester what the tenant allows (`Backtester::configure`), so the job
//! runs; a press of Ctrl-C does not drop the run: the job's cancel and delete
//! are sent before the command answers. The tenant is a stand-in (wiremock)
//! on the connectors' synthetic fixtures.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use opentide_cli::commands::backtest::{Args, Context, run_with};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use wiremock::matchers::{method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

const NOW: &str = "2026-12-04T05:00:00Z";
const INDEXES: &str = "/api/v1/logs/config/indexes";
const JOBS: &str = "/api/v2/siem-historical-detections/jobs";
const JOB: &str = "/api/v2/siem-historical-detections/jobs/job-1";
const CANCEL: &str = "/api/v2/siem-historical-detections/jobs/job-1/cancel";
const SIGNALS: &str = "/api/v2/siem-historical-detections/jobs/job-1/histsignals";

const RULE: &str = "name: Impossible logins\nmetadata:\n  uuid: 00000000-0000-4000-8051-000000000001\n  \
    schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
    description: Impossible logins.\nresponse:\n  alert_severity: High\nconfigurations:\n  datadog:\n    \
    schema: platform::datadog::1.0\n    status: PRODUCTION\n    queries:\n      - query: \
    source:cloudtrail @evt.name:ConsoleLogin\n    cases:\n      - condition: a > 5\n";

fn fixture(name: &str) -> serde_json::Value {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../opentide-connectors/tests/fixtures/backtest/datadog_jobs")
        .join(format!("{name}.json"));
    let whole: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    whole["body"].clone()
}

/// A workspace whose one tenant is `tenant`. Each test names its own: a
/// process keeps one pace per tenant name, so under `cargo test`, which runs
/// this file in one process, a shared name makes a test wait out the requests
/// of the others.
fn workspace(tenant: &str, url: &str, native_jobs: bool) -> (tempfile::TempDir, Env) {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    let backtest = if native_jobs {
        "[tenants.backtest]\nnative_jobs = true\n"
    } else {
        ""
    };
    std::fs::write(
        platforms.join("datadog.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"{tenant}\"\nstrategies = [\"RELEASE\"]\n\
             [tenants.setup]\nssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API\"\n\
             app_key = \"$DD_APP\"\napi_url = \"{url}/\"\n{backtest}"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(rules.join("logins.yaml"), RULE).unwrap();
    let env = Env::from_pairs([
        ("DD_API".to_owned(), "api-key".to_owned()),
        ("DD_APP".to_owned(), "app-key".to_owned()),
    ]);
    (dir, env)
}

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap()
}

async fn mount(server: &MockServer, verb: &str, at: &str, answer: ResponseTemplate) {
    Mock::given(method(verb))
        .and(path(at))
        .respond_with(answer)
        .mount(server)
        .await;
}

async fn received(server: &MockServer) -> Vec<String> {
    server
        .received_requests()
        .await
        .unwrap()
        .iter()
        .map(|request| format!("{} {}", request.method, request.url.path()))
        .collect()
}

fn run_in(
    ws: &Path,
    env: &Env,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> opentide_cli::commands::Report {
    run_with_registry(ws, env, interrupted, &opentide_connectors::builtin(), None)
}

fn run_with_registry(
    ws: &Path,
    env: &Env,
    interrupted: &(dyn Fn() -> bool + Sync),
    registry: &opentide_connectors::Registry,
    window: Option<&str>,
) -> opentide_cli::commands::Report {
    let repo = ws.to_string_lossy().into_owned();
    run_with(
        &Args {
            all: true,
            window: window.map(str::to_owned),
            ..Args::default()
        },
        &Context {
            repo: Some(&repo),
            env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted,
            now: NOW.parse().unwrap(),
        },
        registry,
    )
}

/// A tenant whose `native_jobs` is set gets its historical job on the command:
/// the job is created, polled, read and deleted, and the result is native.
#[test]
fn a_tenant_with_native_jobs_runs_its_job_on_the_command() {
    let runtime = runtime();
    let server = runtime.block_on(MockServer::start());
    runtime.block_on(async {
        mount(
            &server,
            "GET",
            INDEXES,
            ResponseTemplate::new(200).set_body_json(fixture("indexes")),
        )
        .await;
        mount(
            &server,
            "POST",
            JOBS,
            ResponseTemplate::new(201).set_body_json(fixture("job_created")),
        )
        .await;
        mount(
            &server,
            "GET",
            JOB,
            ResponseTemplate::new(200).set_body_json(fixture("job_completed")),
        )
        .await;
        mount(
            &server,
            "GET",
            SIGNALS,
            ResponseTemplate::new(200).set_body_json(fixture("signals_three")),
        )
        .await;
        mount(&server, "DELETE", JOB, ResponseTemplate::new(204)).await;
    });
    let (ws, env) = workspace("native", &server.uri(), true);
    let report = run_in(ws.path(), &env, &|| false);
    let results = report.outcome.data["results"].as_array().unwrap();
    assert_eq!(results.len(), 1, "{:?}", report.outcome);
    assert_eq!(
        results[0].get("plan").and_then(Json::as_str),
        Some("native"),
        "{:?}",
        results[0]
    );
    let seen = runtime.block_on(received(&server));
    assert!(seen.contains(&format!("POST {JOBS}")), "{seen:?}");
    assert!(seen.contains(&format!("DELETE {JOB}")), "{seen:?}");
}

/// The opt-in is withdrawn when the tenant no longer gives it: one registry (so
/// one backtester, whose list of allowed tenants lives as long as it) runs the
/// tenant with `native_jobs`, which is sent its job, and then without it, which
/// is not, and whose result is not native.
#[test]
fn a_tenant_that_stops_opting_in_is_never_sent_a_job_again() {
    let runtime = runtime();
    let server = std::sync::Arc::new(runtime.block_on(MockServer::start()));
    runtime.block_on(async {
        mount(
            &server,
            "GET",
            INDEXES,
            ResponseTemplate::new(200).set_body_json(fixture("indexes")),
        )
        .await;
        mount(
            &server,
            "POST",
            JOBS,
            ResponseTemplate::new(201).set_body_json(fixture("job_created")),
        )
        .await;
        mount(
            &server,
            "GET",
            JOB,
            ResponseTemplate::new(200).set_body_json(fixture("job_completed")),
        )
        .await;
        mount(
            &server,
            "GET",
            SIGNALS,
            ResponseTemplate::new(200).set_body_json(fixture("signals_three")),
        )
        .await;
        mount(&server, "DELETE", JOB, ResponseTemplate::new(204)).await;
        // The search the opted-out tenant falls back to: refused, at once.
        mount(
            &server,
            "POST",
            "/api/v2/logs/analytics/aggregate",
            ResponseTemplate::new(400),
        )
        .await;
    });
    let registry = opentide_connectors::builtin();
    let jobs_sent = |runtime: &tokio::runtime::Runtime| {
        runtime
            .block_on(received(&server))
            .iter()
            .filter(|line| **line == format!("POST {JOBS}"))
            .count()
    };

    let (opted_in, env) = workspace("opting-out", &server.uri(), true);
    let first = run_with_registry(opted_in.path(), &env, &|| false, &registry, Some("1d"));
    let results = first.outcome.data["results"].as_array().unwrap();
    assert_eq!(
        results[0].get("plan").and_then(Json::as_str),
        Some("native")
    );
    // One job for the one chunk of the one-day window.
    let after_the_first = jobs_sent(&runtime);
    assert_eq!(after_the_first, 1);

    let aggregate = "POST /api/v2/logs/analytics/aggregate".to_owned();
    let search_line = aggregate.clone();
    let searches = |runtime: &tokio::runtime::Runtime| {
        runtime
            .block_on(received(&server))
            .iter()
            .filter(|line| **line == search_line)
            .count()
    };
    let searches_before = searches(&runtime);

    // The tenant no longer opts in: the run falls back to searching. Its
    // search waits out the pace of the first run's, so the run is stopped once
    // its first search arrives or after five seconds: a backtester that kept
    // the opt-in would have sent its job in the first milliseconds.
    let stop = std::sync::Arc::new(AtomicBool::new(false));
    let handle = runtime.handle().clone();
    let uri = server.uri();
    let watcher = {
        let (server, stop) = (std::sync::Arc::clone(&server), std::sync::Arc::clone(&stop));
        std::thread::spawn(move || {
            for _ in 0..250 {
                let seen = handle.block_on(received(&server));
                if seen.iter().filter(|line| **line == aggregate).count() > searches_before {
                    break;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            stop.store(true, Ordering::SeqCst);
        })
    };
    let (opted_out, env) = workspace("opting-out", &uri, false);
    let _second = run_with_registry(
        opted_out.path(),
        &env,
        &|| stop.load(Ordering::SeqCst),
        &registry,
        Some("1d"),
    );
    watcher.join().unwrap();
    assert_eq!(
        jobs_sent(&runtime),
        after_the_first,
        "no job was sent after the opt-out"
    );
}

/// Ctrl-C does not drop the run: the job's cancel and delete are sent before
/// the command answers (a drop would leave them to a background task that a
/// process exit abandons).
#[test]
fn ctrl_c_cancels_and_deletes_the_job_before_the_command_answers() {
    let runtime = runtime();
    let server = runtime.block_on(MockServer::start());
    runtime.block_on(async {
        mount(
            &server,
            "GET",
            INDEXES,
            ResponseTemplate::new(200).set_body_json(fixture("indexes")),
        )
        .await;
        mount(
            &server,
            "POST",
            JOBS,
            ResponseTemplate::new(201).set_body_json(fixture("job_created")),
        )
        .await;
        mount(
            &server,
            "GET",
            JOB,
            ResponseTemplate::new(200)
                .set_body_json(fixture("job_running"))
                .set_delay(Duration::from_secs(8)),
        )
        .await;
        // The cancel takes a moment, so the delete comes after the press by
        // longer than a run that was dropped would stay.
        mount(
            &server,
            "PATCH",
            CANCEL,
            ResponseTemplate::new(204).set_delay(Duration::from_millis(500)),
        )
        .await;
        mount(&server, "DELETE", JOB, ResponseTemplate::new(204)).await;
    });
    let (ws, env) = workspace("interrupted", &server.uri(), true);
    // The press comes once the job is being polled.
    let server = std::sync::Arc::new(server);
    let pressed = std::sync::Arc::new(AtomicBool::new(false));
    let handle = runtime.handle().clone();
    let key_press = {
        let (pressed, server) = (
            std::sync::Arc::clone(&pressed),
            std::sync::Arc::clone(&server),
        );
        std::thread::spawn(move || {
            let poll = format!("GET {JOB}");
            // A job that is never polled presses anyway, so the run ends and
            // the assertions below fail at once, not after the run's timeout.
            for _ in 0..250 {
                if handle.block_on(received(&server)).contains(&poll) {
                    break;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            pressed.store(true, Ordering::SeqCst);
        })
    };
    let report = run_in(ws.path(), &env, &|| pressed.load(Ordering::SeqCst));
    key_press.join().unwrap();
    // The run reports the interruption, and by then the tenant had been sent
    // the cancel and the delete.
    assert!(report.outcome.failure.is_some(), "{:?}", report.outcome);
    let seen = runtime.block_on(received(&server));
    assert!(seen.contains(&format!("PATCH {CANCEL}")), "{seen:?}");
    assert!(seen.contains(&format!("DELETE {JOB}")), "{seen:?}");
}

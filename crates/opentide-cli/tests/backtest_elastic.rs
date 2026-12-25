//! `opentide backtest` on an Elastic tenant whose preview the credential may not
//! run (spec 1.9). The tenant is a stand-in (wiremock): its rule preview answers
//! `403` or `401`, and its searches answer a row. A `[tenants.backtest]`
//! credential is not assumed read-only, so the preview is tried first; a `403`
//! falls back to the replay where the rule has one, and is `unsupported`, with
//! the reason, where it has none; a `401` is `unreachable`. `--calibrate` reads
//! the real count from the tenant's alerts index (#3874).

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
use isolate::git_dated as git;

use opentide_cli::commands::backtest::{Args, Context, run};
use opentide_cli::commands::result::ExitCode;
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use wiremock::matchers::{body_partial_json, method, path_regex};
use wiremock::{Mock, MockServer, ResponseTemplate};

const NOW: &str = "2026-12-04T05:00:00Z";

fn rule(block: &str) -> String {
    format!(
        "name: Rule\n\nmetadata:\n  uuid: 00000000-0000-4000-8000-000000000001\n  schema: rule::1.1\n  \
         version: 1\n  created: 2026-12-01\n  modified: 2026-12-01\n  tlp: amber\n  author: a\n  \
         organisation:\n    uuid: 18eb6434-1a5d-48a1-bd0b-0f1bd3593239\n    name: Org\n\n\
         description: |\n  A rule.\ndetection_model: 2b265e32-6d08-48c6-9119-04a026a5d01c\n\
         response:\n  alert_severity: Medium\nconfigurations:\n  elastic:\n    status: PRODUCTION\n\
         {block}"
    )
}

const LUCENE: &str = "    type: query\n    language: lucene\n    query: 'process.name:cmd.exe'\n    index: [logs-x]\n";
const KQL: &str = "    type: query\n    query: 'process.name : \"cmd.exe\"'\n    index: [logs-x]\n";

fn workspace(url: &str, rule_yaml: &str) -> (tempfile::TempDir, Env) {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("elastic.toml"),
        format!(
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"siem\"\nstrategies = [\"RELEASE\"]\n\
             [tenants.setup]\nssl = false\nurl = \"{url}\"\nelasticsearch_url = \"{url}\"\n\
             api_key = \"$ELASTIC_DEPLOY_KEY\"\n[tenants.backtest]\napi_key = \"$ELASTIC_BACKTEST_KEY\"\n"
        ),
    )
    .unwrap();
    let rules = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules).unwrap();
    std::fs::write(rules.join("rule.yaml"), rule_yaml).unwrap();
    let env = Env::from_pairs([
        ("ELASTIC_DEPLOY_KEY".to_owned(), "deploy".to_owned()),
        ("ELASTIC_BACKTEST_KEY".to_owned(), "backtest".to_owned()),
    ]);
    (dir, env)
}

/// The result of `opentide backtest --all` of `block` on a tenant whose preview
/// answers `status`, and the paths it was asked.
fn measure(block: &str, status: u16) -> (Json, Vec<String>) {
    let (result, requests) = measured(block, status);
    let paths = requests
        .iter()
        .map(|request| request.url.path().to_owned())
        .collect();
    (result, paths)
}

/// [`measure`], with the requests whole.
fn measured(block: &str, status: u16) -> (Json, Vec<wiremock::Request>) {
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();
    let server = runtime.block_on(MockServer::start());
    runtime.block_on(async {
        // First mounted, first matched: the preview is refused, every search is
        // answered with one row and a count of one.
        Mock::given(method("POST"))
            .and(path_regex("rules/preview$"))
            .respond_with(ResponseTemplate::new(status).set_body_json(
                serde_json::json!({"statusCode": status, "message": "vendor words"}),
            ))
            .mount(&server)
            .await;
        // Where the data starts is before the window: nothing is clipped.
        Mock::given(method("POST"))
            .and(body_partial_json(serde_json::json!({
                "size": 1,
                "sort": [{"@timestamp": {"order": "asc", "unmapped_type": "date"}}]
            })))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "hits": {"hits": [{"_source": {"@timestamp": "2026-11-01T00:00:00Z"}}]}
            })))
            .mount(&server)
            .await;
        Mock::given(method("POST"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
                "hits": {"total": {"value": 1, "relation": "eq"}, "hits": [
                    {"_id": "d1", "_source": {"@timestamp": "2026-12-02T10:00:00Z"}}
                ]},
                "count": 1
            })))
            .mount(&server)
            .await;
        Mock::given(method("GET"))
            .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"count": 1})))
            .mount(&server)
            .await;
    });
    let (ws, env) = workspace(&server.uri(), &rule(block));
    let stop = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = run(
        &Args {
            all: true,
            window: Some("3d".into()),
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
    let asked = runtime.block_on(server.received_requests()).unwrap();
    (results[0].clone(), asked)
}

fn text<'a>(result: &'a Json, key: &str) -> Option<&'a str> {
    result.get(key).and_then(Json::as_str)
}

#[test]
fn a_forbidden_preview_of_a_lucene_rule_is_replayed() {
    let (result, asked) = measure(LUCENE, 403);
    // The preview was tried first, with the table's credential, then the replay.
    assert!(
        asked.iter().any(|path| path.ends_with("rules/preview")),
        "{asked:?}"
    );
    assert!(
        asked.iter().any(|path| path.ends_with("/logs-x/_search")),
        "{asked:?}"
    );
    assert_ne!(text(&result, "status"), Some("unreachable"), "{result:?}");
    assert_eq!(text(&result, "fidelity"), Some("replayed"), "{result:?}");
    assert_eq!(result.get("alerts"), Some(&Json::Int(1)), "{result:?}");
}

#[test]
fn a_forbidden_preview_of_a_kql_rule_is_unsupported_with_the_reason() {
    let (result, asked) = measure(KQL, 403);
    assert!(
        asked.iter().any(|path| path.ends_with("rules/preview")),
        "{asked:?}"
    );
    assert_eq!(text(&result, "status"), Some("unsupported"), "{result:?}");
    let reason = text(&result, "cause").unwrap_or_default();
    assert!(reason.contains("has no replay"), "{result:?}");
    assert!(reason.contains("Kibana KQL"), "{result:?}");
    // Never the words of the tenant, never a rejected query.
    assert!(!reason.contains("vendor words"), "{result:?}");
    assert_ne!(reason, "query_rejected", "{result:?}");
}

const EXCLUDED: &str = "    exclusions:\n      - name: lab\n        reason: r\n        owner: o\n        \
                        expires: 2026-12-10\n        match: [{field: host.name, is: lab-host}]\n";

/// Issue 5029: the preview applies a rule's exclusions and `filters`; a replay
/// of the query would count the alerts they remove, so there is none.
#[test]
fn a_forbidden_preview_of_a_rule_with_exclusions_or_filters_is_unsupported() {
    let filters = "    filters: [{field: host.name, value: lab-host}]\n";
    for extra in [EXCLUDED, filters] {
        let (result, asked) = measure(&format!("{LUCENE}{extra}"), 403);
        assert!(
            asked.iter().any(|path| path.ends_with("rules/preview")),
            "{asked:?}"
        );
        assert_eq!(text(&result, "status"), Some("unsupported"), "{result:?}");
        let reason = text(&result, "cause").unwrap_or_default();
        assert!(reason.contains("filters and exclusions"), "{result:?}");
    }
}

/// The compiled rule holds the exclusions of the run's date, not the
/// machine's: this one expired after the run and before today.
#[test]
fn the_preview_holds_the_exclusions_of_the_runs_date() {
    let (_, requests) = measured(&format!("{LUCENE}{EXCLUDED}"), 403);
    let preview = requests
        .iter()
        .find(|request| request.url.path().ends_with("rules/preview"))
        .unwrap();
    let body = String::from_utf8_lossy(&preview.body);
    assert!(body.contains("lab-host"), "{body}");
}

/// A preview the tenant refuses with a `400` is `unreachable` with the cause
/// `query_rejected`, which names the refused request, its status and Kibana's
/// reason, and no key (#3877).
#[test]
fn a_preview_refused_with_a_400_names_the_refused_call_in_its_cause() {
    let (result, asked) = measure(KQL, 400);
    assert!(
        asked.iter().any(|path| path.ends_with("rules/preview")),
        "{asked:?}"
    );
    assert_eq!(text(&result, "status"), Some("unreachable"), "{result:?}");
    assert_eq!(
        text(&result, "cause"),
        Some(
            "query_rejected: Elastic refused the rule preview on siem: \
             POST /api/detection_engine/rules/preview answered HTTP 400: \
             {\"message\":\"vendor words\",\"statusCode\":400}"
        ),
        "{result:?}"
    );
}

#[test]
fn an_unaccepted_credential_is_unreachable_whatever_the_rule() {
    for block in [LUCENE, KQL] {
        let (result, asked) = measure(block, 401);
        assert_eq!(text(&result, "status"), Some("unreachable"), "{result:?}");
        assert_eq!(text(&result, "cause"), Some("credentials"), "{result:?}");
        // Nothing falls back from a credential the tenant does not accept: the data-start
        // search (Lucene) and the preview go out together, a replay would be a second search.
        assert!(
            asked.iter().any(|path| path.ends_with("rules/preview")),
            "{asked:?}"
        );
        assert!(
            asked
                .iter()
                .filter(|path| path.ends_with("/_search"))
                .count()
                <= 1,
            "{asked:?}"
        );
    }
}

// ---- `--calibrate`: the alerts the tenant really raised ----

/// A tenant for `--calibrate`: the preview is refused (the replay measures),
/// the data starts well before the window, every other search answers one row on
/// the 3rd, and the alerts index answers a `_count` with `count`.
async fn calibrate_tenant(
    server: &MockServer,
    count: ResponseTemplate,
    closings: ResponseTemplate,
) {
    Mock::given(method("POST"))
        .and(path_regex(r"/\.alerts-security\.alerts-default/_count$"))
        .respond_with(count)
        .mount(server)
        .await;
    // How the alerts were closed: a search with no hits on the same index.
    Mock::given(method("POST"))
        .and(path_regex(r"/\.alerts-security\.alerts-default/_search$"))
        .respond_with(closings)
        .mount(server)
        .await;
    Mock::given(method("POST"))
        .and(path_regex("rules/preview$"))
        .respond_with(
            ResponseTemplate::new(403)
                .set_body_json(serde_json::json!({"statusCode": 403, "message": "vendor words"})),
        )
        .mount(server)
        .await;
    // Where the data starts: well before the window.
    Mock::given(method("POST"))
        .and(body_partial_json(
            serde_json::json!({"track_total_hits": false}),
        ))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "hits": {"hits": [{"_id": "d0", "_source": {"@timestamp": "2026-11-01T00:00:00Z"}}]}
        })))
        .mount(server)
        .await;
    Mock::given(method("POST"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "hits": {"total": {"value": 1, "relation": "eq"}, "hits": [
                {"_id": "d1", "_source": {"@timestamp": "2026-12-03T10:00:00Z"}}
            ]},
            "count": 1
        })))
        .mount(server)
        .await;
    Mock::given(method("GET"))
        .respond_with(ResponseTemplate::new(200).set_body_json(serde_json::json!({"count": 1})))
        .mount(server)
        .await;
}

/// `--calibrate --window 3d` of a Lucene rule on an Elastic tenant whose preview
/// is refused (so the replay measures it) and whose alerts index answers `count`:
/// the report, and the requests the tenant took.
fn calibrate(count: ResponseTemplate) -> (opentide_cli::commands::Report, Vec<wiremock::Request>) {
    calibrate_closed(count, closings(30, serde_json::json!(null)))
}

/// What the alerts index answers the read of how the alerts were closed: the
/// alerts the rule raised, and the most closed together (`null`: none closed).
fn closings(total: u64, peak: serde_json::Value) -> ResponseTemplate {
    let histogram = |peak: &serde_json::Value| serde_json::json!({"doc_count": 0, "when": {"buckets": []}, "peak": {"value": peak}});
    ResponseTemplate::new(200).set_body_json(serde_json::json!({
        "_shards": {"total": 1, "successful": 1, "skipped": 0, "failed": 0},
        "hits": {"total": {"value": total, "relation": "eq"}, "hits": []},
        "aggregations": {"even": histogram(&peak), "shifted": histogram(&serde_json::json!(null))},
    }))
}

/// [`calibrate`] with the alerts index's answer to the closing read.
fn calibrate_closed(
    count: ResponseTemplate,
    closings: ResponseTemplate,
) -> (opentide_cli::commands::Report, Vec<wiremock::Request>) {
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap();
    let server = runtime.block_on(MockServer::start());
    runtime.block_on(calibrate_tenant(&server, count, closings));
    let (ws, env) = workspace(&server.uri(), &rule(LUCENE));
    git(ws.path(), &["init", "-q"], None);
    git(ws.path(), &["add", "-A"], None);
    git(
        ws.path(),
        &["commit", "-q", "-m", "rule"],
        Some("2026-11-01T00:00:00Z"),
    );
    let stop = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = run(
        &Args {
            calibrate: true,
            // A window under three whole days is `incomplete`, never compared.
            window: Some("3d".into()),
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
    let requests = runtime.block_on(server.received_requests()).unwrap();
    (report, requests)
}

fn store_count(requests: &[wiremock::Request]) -> Vec<&wiremock::Request> {
    requests
        .iter()
        .filter(|request| request.url.path() == "/.alerts-security.alerts-default/_count")
        .collect()
}

/// The real count the alerts index gives: 3 of the 1 the replay measured.
#[test]
fn calibrate_counts_the_real_alerts_in_the_spaces_alerts_index() {
    let (report, requests) =
        calibrate(ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "count": 3,
            "_shards": {"total": 1, "successful": 1, "skipped": 0, "failed": 0}
        })));
    let rules = report.outcome.data["rules"].as_array().unwrap();
    assert_eq!(rules.len(), 1, "{:?}", report.outcome);
    assert_eq!(
        rules[0].get("status"),
        Some(&Json::Str("calibrated".into())),
        "{:?}",
        rules[0]
    );
    assert_eq!(
        rules[0].get("backtest"),
        Some(&Json::Int(1)),
        "{:?}",
        rules[0]
    );
    assert_eq!(rules[0].get("real"), Some(&Json::Int(3)), "{:?}", rules[0]);
    assert!(
        !report.outcome.data["calibration"]
            .as_array()
            .unwrap()
            .is_empty(),
        "{:?}",
        report.outcome
    );
    // Asked once, by the rule's UUID, over the window, with the backtest
    // credential; building-block alerts are left out, as the backtest leaves them.
    let counts = store_count(&requests);
    assert_eq!(counts.len(), 1, "one count of the store");
    assert_eq!(
        counts[0]
            .headers
            .get("authorization")
            .unwrap()
            .to_str()
            .unwrap(),
        "ApiKey backtest"
    );
    let body: serde_json::Value = serde_json::from_slice(&counts[0].body).unwrap();
    assert_eq!(
        body.pointer("/query/bool/filter/0/term/kibana.alert.rule.rule_id"),
        Some(&serde_json::json!("00000000-0000-4000-8000-000000000001"))
    );
    assert_eq!(
        body.pointer("/query/bool/filter/1/range/@timestamp/gte"),
        Some(&serde_json::json!("2026-12-01T00:00:00.000Z"))
    );
    assert_eq!(
        body.pointer("/query/bool/must_not/0/exists/field"),
        Some(&serde_json::json!("kibana.alert.building_block_type"))
    );
}

/// A credential that may not read the alerts index (`403`), and a space whose
/// alerts index does not exist yet (`404`), are `no_alert_store`, never a real 0
/// and never `unreachable`; the tenant's words are in no part of the report.
#[test]
fn a_refused_or_missing_alerts_index_is_no_alert_store_and_prints_no_vendor_words() {
    for (status, body) in [
        (
            403,
            serde_json::json!({"error": {"type": "security_exception", "reason": "vendor words"}}),
        ),
        (
            404,
            serde_json::json!({"error": {"type": "index_not_found_exception", "reason": "vendor words"}}),
        ),
    ] {
        let (report, requests) = calibrate(ResponseTemplate::new(status).set_body_json(body));
        let rules = report.outcome.data["rules"].as_array().unwrap();
        assert_eq!(rules.len(), 1, "{status}: {:?}", report.outcome);
        assert_eq!(
            rules[0].get("status"),
            Some(&Json::Str("unsupported".into())),
            "{status}: {:?}",
            rules[0]
        );
        assert_eq!(
            rules[0].get("cause"),
            Some(&Json::Str("no_alert_store".into())),
            "{status}: {:?}",
            rules[0]
        );
        assert_eq!(rules[0].get("real"), Some(&Json::Null), "{status}");
        assert_eq!(store_count(&requests).len(), 1, "{status}: asked once");
        let printed =
            opentide_cli::json::document_text(&Json::Object(report.outcome.data.clone()), true);
        assert!(!printed.contains("vendor words"), "{status}: {printed}");
    }
}

/// How the alerts were closed is read from the same index, once, after the
/// count: 25 of 30 closed together is a bulk close, so the rule is left out as
/// `closed_in_bulk` and is in no statistic; 9 of 9 closed is not (below ten), and
/// the rule is compared as before.
#[test]
fn calibrate_leaves_out_a_rule_whose_alerts_the_index_shows_were_closed_in_bulk() {
    let count = || {
        ResponseTemplate::new(200).set_body_json(serde_json::json!({
            "count": 30,
            "_shards": {"total": 1, "successful": 1, "skipped": 0, "failed": 0}
        }))
    };
    let (report, requests) = calibrate_closed(count(), closings(30, serde_json::json!(25.0)));
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        report.outcome.data["rules"].as_array().unwrap().len(),
        0,
        "{:?}",
        report.outcome
    );
    let excluded = report.outcome.data["excluded"].as_array().unwrap();
    assert_eq!(excluded.len(), 1, "{:?}", report.outcome);
    assert_eq!(
        excluded[0].get("reason"),
        Some(&Json::Str("closed_in_bulk".into()))
    );
    assert_eq!(
        excluded[0].get("platform"),
        Some(&Json::Str("elastic".into()))
    );
    assert!(
        report.outcome.data["calibration"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let reads = requests
        .iter()
        .filter(|request| request.url.path() == "/.alerts-security.alerts-default/_search")
        .count();
    assert_eq!((store_count(&requests).len(), reads), (1, 1));
    let (report, _) = calibrate_closed(count(), closings(9, serde_json::json!(9.0)));
    assert_eq!(
        report.outcome.data["excluded"].as_array().unwrap().len(),
        0,
        "{:?}",
        report.outcome
    );
    assert_eq!(
        report.outcome.data["rules"].as_array().unwrap()[0].get("status"),
        Some(&Json::Str("calibrated".into()))
    );
}

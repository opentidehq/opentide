//! `opentide backtest` on an Elastic tenant whose preview the credential may not
//! run (spec 1.9). The tenant is a stand-in (wiremock): its rule preview answers
//! `403` or `401`, and its searches answer a row. A `[tenants.backtest]`
//! credential is not assumed read-only, so the preview is tried first; a `403`
//! falls back to the replay where the rule has one, and is `unsupported`, with
//! the reason, where it has none; a `401` is `unreachable`.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use opentide_cli::commands::backtest::{Args, Context, run};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use wiremock::matchers::{method, path_regex};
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
    let asked = runtime
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| request.url.path().to_owned())
        .collect();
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

#[test]
fn an_unaccepted_credential_is_unreachable_whatever_the_rule() {
    for block in [LUCENE, KQL] {
        let (result, asked) = measure(block, 401);
        assert_eq!(text(&result, "status"), Some("unreachable"), "{result:?}");
        assert_eq!(text(&result, "cause"), Some("credentials"), "{result:?}");
        // Nothing falls back from a credential the tenant does not accept: the preview
        // is the last request (the data-start search before it is not a replay).
        assert!(
            asked
                .last()
                .is_some_and(|path| path.ends_with("rules/preview")),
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

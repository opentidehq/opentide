//! A `DELETE` sent again after a copy the tenant may have taken, then
//! answered "no such rule", deleted the rule in this run (#5153); the same
//! answer to the only `DELETE` found it gone already. One table for every
//! platform whose delete reads that answer, on a scripted transport: a deploy's
//! delete and a staging copy's retire. Bitdefender and Exabeam send a `DELETE`
//! again only after a `429`, which executed nothing, and Splunk's deploy says
//! deleted either way, so they have no row (Splunk's retire has one). Sysdig's
//! rules say deleted either way; its definitions are tested beside them
//! (`sysdig/definitions.rs`). The transport is installed for the process, so
//! every test here reads its script by the tenant's name.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Once};
use std::time::Duration;

use opentide_connectors::connector::{
    BoxFuture, DeployOutcome, DeployRequest, Deployer, Operation, RULE_GONE, Retired, StagedDelete,
    TenantContext,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::transport::{
    HeaderMap, Method, Request, Response, SetupError, StatusCode, Transport, TransportFactory,
    TransportFailure, TransportSpec,
};
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const UUID: &str = "00000000-0000-4000-8003-0000000000ab";
const GRAYLOG_ID: &str = "5f0000000000000000000001";
const S1_ID: &str = "1900000000000000001";
const GOOGLE_ID: &str = "ru_00000000-0000-4000-8000-000000000001";

/// What happens to the first `DELETE` of a run; every later one is answered
/// "no such rule".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum First {
    /// Nothing: it is the one answered "no such rule".
    Lone,
    /// A gateway answers this status.
    Gateway(u16),
    /// The connection is dropped once it was sent.
    Dropped,
    /// The connection is never made.
    NeverMade,
}

impl First {
    fn name(self) -> String {
        match self {
            Self::Lone => "lone".to_owned(),
            Self::Gateway(status) => status.to_string(),
            Self::Dropped => "dropped".to_owned(),
            Self::NeverMade => "never".to_owned(),
        }
    }

    fn of(name: &str) -> Self {
        match name {
            "lone" => Self::Lone,
            "dropped" => Self::Dropped,
            "never" => Self::NeverMade,
            status => Self::Gateway(status.parse().unwrap()),
        }
    }
}

#[derive(Debug)]
struct Scripted {
    platform: String,
    first: First,
    deletes: AtomicUsize,
}

/// The platform's answer for a rule it does not hold, to its `DELETE`.
fn missing(platform: &str) -> (u16, String) {
    let said = |status: u16, body: Value| (status, body.to_string());
    match platform {
        "microsoft_defender" => said(
            404,
            json!({"error": {"code": "NotFound",
                "message": format!("Rule opentide-{UUID} was not found.")}}),
        ),
        "crowdstrike" => said(404, json!({"errors": [{"code": 404}]})),
        "sentinel_one" => said(
            400,
            json!({"errors": [{"title": "Could not find rule with id"}]}),
        ),
        "sentinel" => said(
            404,
            json!({"error": {"code": "NotFound",
                "message": format!("Alert rule with id '{UUID}' was not found.")}}),
        ),
        "splunk" => (
            404,
            format!(
                "<response><messages><msg type=\"ERROR\">Could not find object id={UUID}\
                 </msg></messages></response>"
            ),
        ),
        "harfanglab" => said(404, json!({"detail": "Not found."})),
        "carbon_black_cloud" => said(404, json!({"message": "Report r1 not found"})),
        "elastic" => said(
            404,
            json!({"status_code": 404, "message": format!("rule_id: \"{UUID}\" not found")}),
        ),
        "graylog" => said(
            404,
            json!({"type": "ApiError",
                "message": format!("Event definition <{GRAYLOG_ID}> doesn't exist")}),
        ),
        "google_secops" => said(
            404,
            json!({"error": {"code": 404, "status": "NOT_FOUND", "message": "not found"}}),
        ),
        "datadog" => said(404, json!({"errors": ["Not Found"]})),
        other => panic!("no script for {other}"),
    }
}

/// The answer to any request but the `DELETE`: what the platform reads before
/// it, or after it to confirm the rule gone.
fn read(platform: &str, method: &Method, path: &str) -> (u16, Value) {
    let report = |held: bool| {
        if held {
            json!({"id": "r1", "title": "Rule", "iocs_v2": [{"id": UUID}]})
        } else {
            json!({})
        }
    };
    let body = match platform {
        "crowdstrike" => json!({"resources": [], "errors": []}),
        "sentinel_one" => json!({"data": [], "pagination": {"nextCursor": null}}),
        "sentinel" => json!({"name": UUID, "kind": "Scheduled", "properties": {}}),
        "splunk" => json!({"entry": [{"name": UUID,
            "content": {"description": format!("opentide rule {UUID}")}}]}),
        "harfanglab" if path.contains("Yara") || path.contains("yara") => {
            json!({"count": 0, "results": []})
        }
        "harfanglab" => json!({"id": UUID, "source_id": "src-0001"}),
        "carbon_black_cloud" if path.ends_with("/watchlists") => {
            json!({"results": [{"name": "opentide", "report_ids": ["r1"]}]})
        }
        "carbon_black_cloud" => report(true),
        "elastic" => json!({"rule_id": UUID, "tags": ["opentide"]}),
        "graylog" => json!({"id": GRAYLOG_ID, "title": "Rule", "_scope": "DEFAULT"}),
        "google_secops" => json!({"rules": []}),
        "datadog" if path.ends_with("/rules") => {
            json!({"data": [], "meta": {"page": {"total_count": 0}}})
        }
        "datadog" => json!({"id": "abc-123", "name": "Rule", "tags": [], "isDefault": false}),
        other => panic!("no script for {other}: {method} {path}"),
    };
    (200, body)
}

impl Transport for Scripted {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        Box::pin(async move {
            let url = request.url().clone();
            let (status, body) = if url.path().ends_with("/token") {
                // CrowdStrike answers its token `201`, the others `200`.
                let status = if self.platform == "crowdstrike" {
                    201
                } else {
                    200
                };
                let token = json!({"access_token": "token", "token_type": "Bearer",
                    "expires_in": 3600});
                (status, token.to_string())
            } else if *request.method() == Method::DELETE {
                let earlier = self.deletes.fetch_add(1, Ordering::SeqCst);
                match self.first {
                    First::Gateway(status) if earlier == 0 => (status, "{}".to_owned()),
                    First::Dropped if earlier == 0 => {
                        return Err(TransportFailure::Unreachable {
                            reason: "dropped".to_owned(),
                        });
                    }
                    First::NeverMade if earlier == 0 => {
                        return Err(TransportFailure::Connect {
                            reason: "refused".to_owned(),
                        });
                    }
                    _ => missing(&self.platform),
                }
            } else {
                let (status, body) = read(&self.platform, request.method(), url.path());
                (status, body.to_string())
            };
            let mut headers = HeaderMap::new();
            headers.insert("content-type", "application/json".parse().unwrap());
            // Google waits what a `503` asks: none here.
            headers.insert("retry-after", "0".parse().unwrap());
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                headers,
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body.into_bytes()),
            ))
        })
    }
}

/// Reads the script from the tenant: its platform, and its name.
struct Factory;

impl TransportFactory for Factory {
    fn make(&self, spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError> {
        Ok(Arc::new(Scripted {
            platform: spec.label.platform.clone(),
            first: First::of(&spec.label.tenant),
            deletes: AtomicUsize::new(0),
        }))
    }
}

/// What a platform's run is made of.
struct Row {
    platform: &'static str,
    setup: &'static str,
    /// The deploy's delete, where the platform's `Deployer` sends one.
    deploy: Option<&'static str>,
    /// The staging copy's id, and whether its ownership is taken as checked.
    staged: (&'static str, bool),
}

fn settings(platform: &str) -> HttpSettings {
    opentide_connectors::http_settings(platform, Duration::from_secs(60))
}

fn rows() -> Vec<Row> {
    let row = |platform, setup, deploy, staged| Row {
        platform,
        setup,
        deploy,
        staged,
    };
    vec![
        row(
            "microsoft_defender",
            "tenant_id = \"t\"\nclient_id = \"c\"\nclient_secret = \"$SECRET\"\n",
            Some(UUID),
            ("opentide-00000000-0000-4000-8003-0000000000ab", false),
        ),
        row(
            "crowdstrike",
            "api = \"EU-1\"\nclient_id = \"c\"\nclient_secret = \"$SECRET\"\n\
             customer_id = \"0123456789ABCDEF-12\"\n",
            Some("rule-1"),
            ("rule-1", true),
        ),
        row(
            "sentinel_one",
            "url = \"https://s1.invalid\"\napi_token = \"$SECRET\"\naccount_id = 4242\n",
            Some(S1_ID),
            (S1_ID, true),
        ),
        row(
            "sentinel",
            "resource_group = \"rg\"\nworkspace_name = \"ws\"\nazure_tenant_id = \"t\"\n\
             azure_subscription_id = \"s\"\nazure_client_id = \"c\"\n\
             azure_client_secret = \"$SECRET\"\n",
            // ARM answers a `DELETE` of a rule it does not hold `204`: a
            // deploy reads first, and only this script answers it `404`.
            None,
            (UUID, false),
        ),
        row(
            "splunk",
            "url = \"splunk.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SECRET\"\n",
            None,
            (UUID, false),
        ),
        row(
            "harfanglab",
            "url = \"https://hl.invalid/\"\napi_token = \"$SECRET\"\nsource_id = \"src-0001\"\n",
            Some(UUID),
            (UUID, true),
        ),
        row(
            "carbon_black_cloud",
            "url = \"https://cbc.invalid\"\norg_key = \"ORG\"\ntoken = \"$SECRET\"\n\
             watchlist = \"opentide\"\n",
            None,
            (UUID, true),
        ),
        row(
            "elastic",
            "url = \"https://kibana.invalid\"\nelasticsearch_url = \"https://es.invalid\"\n\
             api_key = \"$SECRET\"\n",
            None,
            (UUID, false),
        ),
        row(
            "graylog",
            "url = \"https://graylog.invalid\"\ntoken = \"$SECRET\"\n",
            None,
            (GRAYLOG_ID, true),
        ),
        row(
            "google_secops",
            "project = \"p\"\nlocation = \"eu\"\n\
             instance = \"3f0ac524-5ae1-4bfd-b86d-53afc953e7e6\"\n\
             endpoint = \"https://chronicle.invalid\"\ndeletion = \"delete\"\n",
            Some(GOOGLE_ID),
            (GOOGLE_ID, true),
        ),
        row(
            "datadog",
            "site = \"datadoghq.eu\"\napi_key = \"$SECRET\"\napp_key = \"$SECRET\"\n",
            Some("abc-123"),
            ("abc-123", true),
        ),
    ]
}

/// Runs *with* on the tenant of *row* whose first `DELETE` meets *first*.
fn on<T>(row: &Row, first: First, with: impl FnOnce(&dyn Deployer, TenantContext<'_>) -> T) -> T {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        // For the process: every test of this binary reads its own script.
        std::mem::forget(opentide_connectors::transport::install(Arc::new(Factory)));
    });
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    let credentials = json!({"type": "authorized_user", "client_id": "c", "client_secret": "s",
        "refresh_token": "r", "token_uri": "https://oauth.invalid/token"});
    std::fs::write(&adc, credentials.to_string()).unwrap();
    let env = Environment::from_pairs([
        ("SECRET".to_owned(), "secret-value".to_owned()),
        (
            "GOOGLE_APPLICATION_CREDENTIALS".to_owned(),
            adc.to_str().unwrap().to_owned(),
        ),
    ]);
    let setup: opentide_core::json::Object = toml::from_str(row.setup).unwrap();
    let tenant = Tenant::from_setup(
        row.platform,
        &first.name(),
        &setup,
        &env,
        Mode::Required,
        &settings(row.platform),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let registry = opentide_connectors::builtin_with(&env);
    let deployer = registry.get(row.platform).unwrap().deployer().unwrap();
    with(
        deployer,
        TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        },
    )
}

fn deletion(row: &Row, id: &str) -> DeployRequest {
    // HarfangLab reads the rule's kind off the body to know where to delete.
    let body: &[u8] = if row.platform == "harfanglab" {
        br#"{"kind": "Sigma", "rule": {}}"#
    } else {
        b"{}"
    };
    DeployRequest::new(id, Operation::Delete, body.to_vec())
}

fn deployed(row: &Row, id: &str, first: First) -> DeployOutcome {
    on(row, first, |deployer, cx| {
        let request = deletion(row, id);
        block_on(async {
            deployer.open(cx).await.unwrap();
            deployer.deploy(cx, &request).await
        })
        .unwrap()
        .unwrap_or_else(|error| panic!("{} {first:?}: {error:?}", row.platform))
    })
}

fn retired(row: &Row, first: First) -> Retired {
    on(row, first, |deployer, cx| {
        let (id, checked) = row.staged;
        let uuid = match row.platform {
            "carbon_black_cloud" | "elastic" | "sentinel" | "splunk" | "microsoft_defender" => UUID,
            "harfanglab" => id,
            _ => UUID,
        };
        let request = if checked && row.platform != "carbon_black_cloud" {
            StagedDelete::displaced(id, uuid)
        } else {
            StagedDelete::new(id, uuid)
        };
        block_on(async {
            deployer.open(cx).await.unwrap();
            deployer.retire_staged(cx, &request).await
        })
        .unwrap()
        .unwrap_or_else(|error| panic!("{} {first:?}: {error:?}", row.platform))
    })
}

/// The status of a first `DELETE` the platform sends again: Google's client
/// repeats a `503`, never a `504`.
fn gateway(platform: &str) -> First {
    First::Gateway(if platform == "google_secops" {
        503
    } else {
        504
    })
}

/// Whether the outcome says nothing was deleted.
fn found_gone(done: &DeployOutcome) -> bool {
    done.events.iter().any(|event| event.name == RULE_GONE)
        || done
            .warnings
            .iter()
            .any(|warning| warning.code.ends_with("_rule_missing"))
}

#[test]
fn a_delete_gone_after_a_gateways_answer_deleted_the_rule() {
    for row in rows() {
        let platform = row.platform;
        let first = gateway(platform);
        if let Some(id) = row.deploy {
            let done = deployed(&row, id, first);
            assert!(!found_gone(&done), "{platform}: {done:?}");
        }
        assert_eq!(retired(&row, first), Retired::Deleted, "{platform}");
    }
}

#[test]
fn a_lone_not_found_is_a_rule_gone_already() {
    for row in rows() {
        let platform = row.platform;
        if let Some(id) = row.deploy {
            // Defender fails its delete `404`, which `opentide deploy` skips.
            if platform == "microsoft_defender" {
                continue;
            }
            let done = deployed(&row, id, First::Lone);
            assert!(found_gone(&done), "{platform}: {done:?}");
        }
        assert_eq!(retired(&row, First::Lone), Retired::Gone, "{platform}");
    }
}

/// Defender's lone not-found stays the `404` failure `opentide deploy` skips.
#[test]
fn a_lone_defender_not_found_fails_with_its_status() {
    let rows = rows();
    let row = &rows[0];
    on(row, First::Lone, |deployer, cx| {
        let request = DeployRequest::new(UUID, Operation::Delete, b"{}".to_vec());
        let error = block_on(async {
            deployer.open(cx).await.unwrap();
            deployer.deploy(cx, &request).await
        })
        .unwrap()
        .unwrap_err();
        assert_eq!(error.failure.status, Some(404), "{error:?}");
    });
    assert_eq!(retired(row, First::Lone), Retired::Gone);
}

/// Datadog sends a `DELETE` again after a connection that failed: once sent,
/// the first copy may have been taken; never made, it was not.
#[test]
fn datadog_tells_a_dropped_connection_from_one_never_made() {
    let rows = rows();
    let row = rows.iter().find(|row| row.platform == "datadog").unwrap();
    let id = row.deploy.unwrap();
    let dropped = deployed(row, id, First::Dropped);
    assert!(!found_gone(&dropped), "{dropped:?}");
    assert_eq!(retired(row, First::Dropped), Retired::Deleted);
    let never = deployed(row, id, First::NeverMade);
    assert!(found_gone(&never), "{never:?}");
    assert_eq!(retired(row, First::NeverMade), Retired::Gone);
}

/// A platform that sends a `DELETE` again after a `429`, or after a
/// connection never made, did not have it taken.
#[test]
fn a_copy_never_taken_leaves_a_not_found_as_gone_already() {
    for row in rows() {
        // Google's client never sends again a connection that failed.
        let first = match row.platform {
            "datadog" | "google_secops" => First::Gateway(429),
            _ => First::NeverMade,
        };
        assert_eq!(retired(&row, first), Retired::Gone, "{}", row.platform);
    }
}

//! The failed read-backs of the platforms whose hosts are fixed (Sentinel,
//! Defender, CrowdStrike, SentinelOne, Splunk), on a scripted transport: it
//! answers each request by its URL, so a sign-in succeeds or fails apart
//! from the read. The same table as `drift_reason_status.rs`: the class and
//! the HTTP status, never the vendor's text, for 401, 403, 429 and 503, on
//! the data endpoint and, for a platform that signs in, on the token
//! endpoint. The transport is installed for the process, so every test here
//! reads its script by the tenant's name.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::sync::{Arc, Once};
use std::time::Duration;

use opentide_compile::Json;
use opentide_connectors::connector::{AuditRequest, Expect, TenantContext, audit_with_status};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::runtime::block_on;
use opentide_connectors::transport::{
    HeaderMap, Request, Response, SetupError, StatusCode, Transport, TransportFactory,
    TransportFailure, TransportSpec,
};
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use tokio_util::sync::CancellationToken;

const CANARY: &str = "secret-vendor-text";

const STATUSES: [(u16, &str); 4] = [
    (401, "credentials refused (HTTP 401)"),
    (403, "credentials refused (HTTP 403)"),
    (429, "tenant unavailable (HTTP 429)"),
    (503, "tenant unavailable (HTTP 503)"),
];

/// Answers every request: a sign-in with a token unless the script fails it,
/// anything else with the script's status and a body of the vendor's words.
#[derive(Debug)]
struct Scripted {
    /// `token` or `data`: where the status is answered.
    endpoint: String,
    status: u16,
}

impl Transport for Scripted {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<Response, TransportFailure>> {
        Box::pin(async move {
            let url = request.url().clone();
            let signing_in = url.path().ends_with("/token");
            let (status, body) = if signing_in && self.endpoint == "data" {
                (
                    // CrowdStrike answers its token `201`, the others `200`.
                    if url
                        .host_str()
                        .is_some_and(|host| host.contains("crowdstrike"))
                    {
                        201
                    } else {
                        200
                    },
                    serde_json::json!({
                        "access_token": "token", "token_type": "Bearer", "expires_in": 3600
                    }),
                )
            } else if self.endpoint == "missing" {
                // Splunk's own "no such saved search".
                (404, serde_json::Value::Null)
            } else {
                (
                    self.status,
                    serde_json::json!({
                        "errors": [CANARY], "message": CANARY,
                        "error": "invalid_client", "error_description": CANARY,
                    }),
                )
            };
            let mut headers = HeaderMap::new();
            headers.insert("content-type", "application/json".parse().unwrap());
            // No test waits on the real clock: a retry waits no time.
            headers.insert("retry-after", "0".parse().unwrap());
            let body = if body.is_null() {
                "<response><messages><msg type=\"ERROR\">Could not find object id=Rule</msg>\
                 </messages></response>"
                    .to_owned()
            } else {
                body.to_string()
            };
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

/// Reads the script from the tenant's name: `<endpoint>-<status>`.
struct Factory;

impl TransportFactory for Factory {
    fn make(&self, spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError> {
        let (endpoint, status) = spec.label.tenant.split_once('-').unwrap();
        Ok(Arc::new(Scripted {
            endpoint: endpoint.to_owned(),
            status: status.parse().unwrap(),
        }))
    }
}

fn install() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        // For the process: every test of this binary reads its own script.
        std::mem::forget(opentide_connectors::transport::install(Arc::new(Factory)));
    });
}

fn compiled(platform: &str) -> Json {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift")
        .join(platform)
        .join("compiled.json");
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

struct Row {
    id: &'static str,
    setup: &'static str,
    env: &'static [(&'static str, &'static str)],
    settings: fn() -> HttpSettings,
    rule_id: &'static str,
    signs_in: bool,
    /// The body the audit reads: the fixture's, except Splunk's, which is the
    /// dry run's writes.
    body: fn() -> Json,
}

fn fixture_of(id: &'static str) -> fn() -> Json {
    match id {
        "sentinel" => || compiled("sentinel"),
        "microsoft_defender" => || compiled("microsoft_defender"),
        "crowdstrike" => || compiled("crowdstrike"),
        "sentinel_one" => || compiled("sentinel_one"),
        _ => || compiled("splunk"),
    }
}

fn rows() -> Vec<Row> {
    use opentide_connectors::{crowdstrike, microsoft_defender, sentinel, sentinel_one, splunk};
    vec![
        Row {
            id: "sentinel",
            setup: "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc workspace\"\n\
                    workspace_id = \"11111111-2222-4333-8444-555555555555\"\n\
                    azure_tenant_id = \"contoso-tenant-id\"\nazure_subscription_id = \"sub-0001\"\n\
                    azure_client_id = \"opentide-app-id\"\n\
                    azure_client_secret = \"$AZURE_CLIENT_SECRET\"\n",
            env: &[("AZURE_CLIENT_SECRET", "secret")],
            settings: || sentinel::http_settings(Duration::from_secs(60)),
            rule_id: "00000000-0000-4000-8000-000000000001",
            signs_in: true,
            body: fixture_of("sentinel"),
        },
        Row {
            id: "microsoft_defender",
            setup: "tenant_id = \"contoso-tenant-id\"\nclient_id = \"opentide-app-id\"\n\
                    client_secret = \"$DEFENDER_CLIENT_SECRET\"\n",
            env: &[("DEFENDER_CLIENT_SECRET", "secret")],
            settings: microsoft_defender::http_settings,
            rule_id: "00000000-0000-4000-8000-000000000001",
            signs_in: true,
            body: fixture_of("microsoft_defender"),
        },
        Row {
            id: "crowdstrike",
            setup: "ssl = true\napi = \"EU-1\"\nclient_id = \"opentide-client\"\n\
                    client_secret = \"$CROWDSTRIKE_CLIENT_SECRET\"\n\
                    customer_id = \"0123456789ABCDEF-12\"\n",
            env: &[("CROWDSTRIKE_CLIENT_SECRET", "secret")],
            settings: crowdstrike::http_defaults,
            rule_id: "rule-1",
            signs_in: true,
            body: fixture_of("crowdstrike"),
        },
        Row {
            id: "sentinel_one",
            setup: "url = \"https://s1.invalid\"\napi_token = \"$S1_API_TOKEN\"\n\
                    account_id = 4242\nsite_id = 77\n",
            env: &[("S1_API_TOKEN", "secret")],
            settings: sentinel_one::http_settings,
            rule_id: "1900000000000000001",
            signs_in: false,
            body: fixture_of("sentinel_one"),
        },
        Row {
            id: "splunk",
            setup: "ssl = true\nurl = \"splunk.invalid\"\nport = 8089\napp = \"search\"\n\
                    token = \"$SPLUNK_TOKEN\"\n",
            env: &[("SPLUNK_TOKEN", "secret")],
            settings: || splunk::http_settings(Duration::from_secs(120)),
            rule_id: "00000000-0000-4000-8000-000000000001",
            signs_in: false,
            body: || {
                serde_json::from_str(
                    r#"[{"body": {"name": "Rule", "search": "index=main"}},
                        {"body": {"search": "index=main"}}]"#,
                )
                .unwrap()
            },
        },
    ]
}

fn reason(row: &Row, endpoint: &str, status: u16) -> String {
    install();
    let setup: opentide_core::json::Object = toml::from_str(row.setup).unwrap();
    let env = Environment::from_pairs(
        row.env
            .iter()
            .map(|(key, value)| ((*key).to_owned(), (*value).to_owned())),
    );
    let name = format!("{endpoint}-{status}");
    let tenant = Tenant::from_setup(
        row.id,
        &name,
        &setup,
        &env,
        Resolve::Required,
        &(row.settings)(),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let registry = opentide_connectors::builtin_with(&env);
    let auditor = registry.get(row.id).unwrap().auditor().unwrap();
    let body = (row.body)();
    let request = AuditRequest {
        rule_id: row.rule_id.into(),
        expect: Expect::Present,
        disabled: false,
        compiled: Some(body.clone()),
        body,
    };
    match block_on(audit_with_status(auditor, cx, &request)).unwrap() {
        Err(error) => error.reason(),
        Ok(audit) => format!("read: {:?}", audit.state),
    }
}

fn check(id: &str) {
    let rows = rows();
    let row = rows.iter().find(|row| row.id == id).unwrap();
    let endpoints: &[&str] = if row.signs_in {
        &["data", "token"]
    } else {
        &["data"]
    };
    for endpoint in endpoints {
        for (status, expected) in STATUSES {
            let got = reason(row, endpoint, status);
            assert_eq!(got, expected, "{id} {endpoint} HTTP {status}");
            assert!(!got.contains(CANARY));
        }
    }
}

/// The rows here are the ones the shared list names.
#[test]
fn the_scripted_rows_are_the_listed_ones() {
    let ids: Vec<&str> = rows().iter().map(|row| row.id).collect();
    assert_eq!(ids, support::SCRIPTED_STATUS_ROWS);
}

macro_rules! platforms {
    ($($name:ident: $id:literal),* $(,)?) => {
        $(
            #[test]
            fn $name() {
                check($id);
            }
        )*
    };
}

platforms! {
    a_failed_sentinel_read_is_its_class_and_status: "sentinel",
    a_failed_defender_read_is_its_class_and_status: "microsoft_defender",
    a_failed_crowdstrike_read_is_its_class_and_status: "crowdstrike",
    a_failed_sentinel_one_read_is_its_class_and_status: "sentinel_one",
    a_failed_splunk_read_is_its_class_and_status: "splunk",
}

/// A `404` the platform does not take for the rule's own "no such rule" is
/// the read's route (a wrong app answers `Action forbidden.`), not a
/// missing rule: `not_reached`, `tenant route not found (HTTP 404)`; Splunk's
/// own `Could not find object` is a missing saved search.
#[test]
fn a_splunk_404_is_a_missing_saved_search_only_when_splunk_says_so() {
    let rows = rows();
    let row = rows.iter().find(|row| row.id == "splunk").unwrap();
    assert_eq!(
        reason(row, "data", 404),
        "tenant route not found (HTTP 404)"
    );
    assert_eq!(reason(row, "missing", 404), "read: Missing");
}

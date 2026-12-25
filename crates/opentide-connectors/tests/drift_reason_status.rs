//! A failed drift read-back is an error class and the HTTP status the tenant
//! answered (`credentials refused (HTTP 403)`, `tenant unavailable (HTTP
//! 503)`), never the vendor's text (specifications `specs/drift.md`,
//! *Output*). One table over every platform of the registry, on the data
//! endpoint and, for a platform that signs in, on the token endpoint, for the
//! statuses 401, 403, 429 and 503: a platform added to
//! `opentide_schema::platforms::PLATFORMS` without a row fails
//! `every_platform_has_a_row`.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use opentide_compile::Json;
use opentide_connectors::connector::{AuditError, AuditRequest, Expect, TenantContext};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::runtime::block_on;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::{any, method, path};
use wiremock::{Mock, MockServer, ResponseTemplate};

/// What the tenant answers, and what a report prints for it. The vendor's
/// own words in the body must never reach the reason.
const STATUSES: [(u16, &str); 4] = [
    (401, "credentials refused (HTTP 401)"),
    (403, "credentials refused (HTTP 403)"),
    (429, "tenant unavailable (HTTP 429)"),
    (503, "tenant unavailable (HTTP 503)"),
];

const CANARY: &str = "secret-vendor-text";

/// A clock that never waits: a sleep only moves its time on. Datadog and
/// Sysdig wait out a rate limit on the clock they are given.
#[derive(Default)]
struct NoWait {
    elapsed: std::sync::Mutex<Duration>,
}

impl opentide_connectors::pace::Clock for NoWait {
    fn now(&self) -> Duration {
        *self.elapsed.lock().unwrap()
    }

    fn sleep<'a>(
        &'a self,
        duration: Duration,
        _cancel: &'a CancellationToken,
    ) -> opentide_connectors::connector::BoxFuture<
        'a,
        Result<(), opentide_connectors::ConnectorError>,
    > {
        Box::pin(async move {
            *self.elapsed.lock().unwrap() += duration;
            Ok(())
        })
    }
}

/// Where the status is answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Endpoint {
    /// The rule's read.
    Data,
    /// The sign-in.
    Token,
}

/// A tenant on a stand-in server: its setup (TOML), environment, settings,
/// the answer that signs in (when the platform signs in) and what to read.
struct Wire {
    setup: String,
    env: Vec<(&'static str, String)>,
    settings: HttpSettings,
    /// The sign-in: method, path and the JSON a successful one answers.
    token: Option<(&'static str, &'static str, serde_json::Value)>,
    rule_id: &'static str,
    /// Keeps a temporary file or directory alive.
    keep: Option<tempfile::TempDir>,
}

fn compiled(platform: &str) -> Json {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/drift")
        .join(platform)
        .join("compiled.json");
    serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap()
}

fn request(platform: &str, rule_id: &str) -> AuditRequest {
    let body = compiled(platform);
    AuditRequest {
        uuid: None,
        rule_id: rule_id.into(),
        expect: Expect::Present,
        disabled: false,
        compiled: Some(body.clone()),
        body,
    }
}

/// The reason of reading *id*'s rule from a tenant that answers *status* at
/// *endpoint*; `Ok` is what the read answered when it did not fail.
fn reason(id: &str, make: fn(&str) -> Wire, endpoint: Endpoint, status: u16) -> String {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let server = runtime.block_on(MockServer::start());
    let wire = make(&server.uri());
    // `Retry-After: 0`: a platform that waits out a rate limit or a failing
    // tenant (Bitdefender, Exabeam, Google SecOps, the shared retries) is
    // told to wait no time, so no test waits on the real clock.
    let refusal = ResponseTemplate::new(status)
        .insert_header("Retry-After", "0")
        .set_body_json(serde_json::json!({
            "errors": [CANARY], "message": CANARY,
            "error": "invalid_client", "error_description": CANARY,
        }));
    runtime.block_on(async {
        if let (Some((verb, at, body)), Endpoint::Data) = (&wire.token, endpoint) {
            Mock::given(method(*verb))
                .and(path(*at))
                .respond_with(ResponseTemplate::new(200).set_body_json(body))
                .with_priority(1)
                .mount(&server)
                .await;
        }
        Mock::given(any())
            .respond_with(refusal)
            .with_priority(5)
            .mount(&server)
            .await;
    });
    let env = Environment::from_pairs(
        wire.env
            .iter()
            .map(|(key, value)| ((*key).to_owned(), value.clone())),
    );
    let setup: opentide_core::json::Object = toml::from_str(&wire.setup).unwrap();
    let tenant = Tenant::from_setup(
        id,
        "tenant",
        &setup,
        &env,
        Resolve::Required,
        &wire.settings,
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
    let datadog =
        opentide_connectors::datadog::Datadog::with_clock(std::sync::Arc::new(NoWait::default()));
    let sysdig =
        opentide_connectors::sysdig::Sysdig::with_clock(std::sync::Arc::new(NoWait::default()));
    let platform: &dyn opentide_connectors::Platform = match id {
        "datadog" => &datadog,
        "sysdig" => &sysdig,
        _ => registry.get(id).unwrap(),
    };
    let auditor = platform.auditor().unwrap();
    let audited: Result<_, AuditError> =
        block_on(auditor.audit(cx, &request(id, wire.rule_id))).unwrap();
    match audited {
        Err(error) => error.reason(),
        Ok(audit) => format!("read: {:?}", audit.state),
    }
}

fn http_defaults_for(id: &str) -> HttpSettings {
    use opentide_connectors::*;
    match id {
        "datadog" => datadog::http_defaults(),
        "elastic" => elastic::http_settings(Duration::from_secs(30)),
        "graylog" => graylog::http_defaults(),
        "harfanglab" => harfanglab::http_defaults(),
        "carbon_black_cloud" => carbon_black::http_settings(Duration::from_secs(30)),
        "exabeam" => exabeam::http_defaults(),
        "bitdefender" => bitdefender::http_defaults(),
        "sysdig" => sysdig::http_defaults(),
        "google_secops" => google_secops::http_defaults(),
        other => panic!("no settings for {other}"),
    }
}

fn plain(setup: String, env: Vec<(&'static str, String)>, id: &str, rule_id: &'static str) -> Wire {
    Wire {
        setup,
        env,
        settings: http_defaults_for(id),
        token: None,
        rule_id,
        keep: None,
    }
}

fn datadog(uri: &str) -> Wire {
    plain(
        format!(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\napi_url = \"{uri}/\"\n"
        ),
        vec![("DD_API_KEY", "k".into()), ("DD_APP_KEY", "a".into())],
        "datadog",
        "abc-123",
    )
}

fn elastic(uri: &str) -> Wire {
    plain(
        format!(
            "ssl = true\nurl = \"{uri}\"\nelasticsearch_url = \"{uri}\"\n\
             api_key = \"$ELASTIC_API_KEY\"\nindex = [\"logs-*\"]\n"
        ),
        vec![("ELASTIC_API_KEY", "k".into())],
        "elastic",
        "r1",
    )
}

fn graylog(uri: &str) -> Wire {
    plain(
        format!("ssl = true\nurl = \"{uri}\"\ntoken = \"$GRAYLOG_TOKEN\"\n"),
        vec![("GRAYLOG_TOKEN", "t".into())],
        "graylog",
        "5f0000000000000000000001",
    )
}

fn harfanglab(uri: &str) -> Wire {
    plain(
        format!(
            "ssl = true\nurl = \"{uri}/\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
             source_id = \"src-0001\"\n"
        ),
        vec![("HARFANGLAB_API_TOKEN", "t".into())],
        "harfanglab",
        "11111111-2222-4333-8444-555555555555",
    )
}

fn carbon_black(uri: &str) -> Wire {
    plain(
        format!(
            "ssl = true\nurl = \"{uri}\"\norg_key = \"ORGKEY01\"\ntoken = \"$CBC_TOKEN\"\n\
             watchlist = \"opentide\"\n"
        ),
        vec![("CBC_TOKEN", "t".into())],
        "carbon_black_cloud",
        "id",
    )
}

fn bitdefender(uri: &str) -> Wire {
    plain(
        format!("ssl = false\nurl = \"{uri}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n"),
        vec![
            ("GRAVITYZONE_API_KEY", "key".into()),
            ("NO_PROXY", "*".into()),
        ],
        "bitdefender",
        "rule-1",
    )
}

fn sysdig(uri: &str) -> Wire {
    plain(
        format!("ssl = true\nurl = \"{uri}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"),
        vec![("SYSDIG_SECURE_API_TOKEN", "t".into())],
        "sysdig",
        "42",
    )
}

fn exabeam(uri: &str) -> Wire {
    let mut wire = plain(
        format!(
            "ssl = true\nregion = \"eu\"\nclient_id = \"$EXABEAM_CLIENT_ID\"\n\
             client_secret = \"$EXABEAM_CLIENT_SECRET\"\napi_url = \"{uri}/\"\n"
        ),
        vec![
            ("EXABEAM_CLIENT_ID", "client-id".into()),
            ("EXABEAM_CLIENT_SECRET", "client-secret".into()),
        ],
        "exabeam",
        "rule-1",
    );
    wire.token = Some((
        "POST",
        opentide_connectors::exabeam::TOKEN_PATH,
        serde_json::json!({"access_token": "t1", "token_type": "Bearer", "expires_in": 14400}),
    ));
    wire
}

fn google_secops(uri: &str) -> Wire {
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    std::fs::write(
        &adc,
        serde_json::json!({
            "type": "authorized_user", "client_id": "cid", "client_secret": "cs",
            "refresh_token": "rt", "token_uri": format!("{uri}/token"),
        })
        .to_string(),
    )
    .unwrap();
    let mut wire = plain(
        format!(
            "project = \"acme-secops\"\nlocation = \"eu\"\n\
             instance = \"3f0ac524-5ae1-4bfd-b86d-53afc953e7e6\"\nendpoint = \"{uri}\"\n\
             deletion = \"archive\"\n"
        ),
        vec![(
            "GOOGLE_APPLICATION_CREDENTIALS",
            adc.to_str().unwrap().to_owned(),
        )],
        "google_secops",
        "ru_00000000-0000-4000-8000-000000000001",
    );
    wire.token = Some((
        "POST",
        "/token",
        serde_json::json!({"access_token": "ya29.test", "expires_in": 3600}),
    ));
    wire.keep = Some(directory);
    wire
}

/// One platform's stand-in and whether it signs in.
struct Row {
    id: &'static str,
    make: fn(&str) -> Wire,
    signs_in: bool,
}

const ROWS: &[Row] = &[
    Row {
        id: "datadog",
        make: datadog,
        signs_in: false,
    },
    Row {
        id: "elastic",
        make: elastic,
        signs_in: false,
    },
    Row {
        id: "graylog",
        make: graylog,
        signs_in: false,
    },
    Row {
        id: "harfanglab",
        make: harfanglab,
        signs_in: false,
    },
    Row {
        id: "carbon_black_cloud",
        make: carbon_black,
        signs_in: false,
    },
    Row {
        id: "bitdefender",
        make: bitdefender,
        signs_in: false,
    },
    Row {
        id: "sysdig",
        make: sysdig,
        signs_in: false,
    },
    Row {
        id: "google_secops",
        make: google_secops,
        signs_in: true,
    },
    Row {
        id: "exabeam",
        make: exabeam,
        signs_in: true,
    },
];

/// A platform added to the registry has a row in the table, or this fails.
#[test]
fn every_platform_has_a_row() {
    let missing: Vec<&str> = opentide_schema::platforms::PLATFORMS
        .iter()
        // A platform opentide does not deploy to has no drift to read.
        .filter(|platform| platform.deploys)
        .map(|platform| platform.id)
        .filter(|id| {
            !ROWS.iter().any(|row| row.id == *id) && !support::SCRIPTED_STATUS_ROWS.contains(id)
        })
        .collect();
    assert_eq!(missing, Vec::<&str>::new(), "add a row for each");
}

/// One platform's table: every status at every endpoint it has.
fn check(id: &str) {
    let row = ROWS.iter().find(|row| row.id == id).unwrap();
    let endpoints: &[Endpoint] = if row.signs_in {
        &[Endpoint::Data, Endpoint::Token]
    } else {
        &[Endpoint::Data]
    };
    for endpoint in endpoints {
        for (status, expected) in STATUSES {
            let got = reason(row.id, row.make, *endpoint, status);
            assert_eq!(got, expected, "{} {endpoint:?} HTTP {status}", row.id);
            assert!(!got.contains(CANARY));
        }
    }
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
    a_failed_datadog_read_is_its_class_and_status: "datadog",
    a_failed_elastic_read_is_its_class_and_status: "elastic",
    a_failed_graylog_read_is_its_class_and_status: "graylog",
    a_failed_harfanglab_read_is_its_class_and_status: "harfanglab",
    a_failed_carbon_black_read_is_its_class_and_status: "carbon_black_cloud",
    a_failed_bitdefender_read_is_its_class_and_status: "bitdefender",
    a_failed_sysdig_read_is_its_class_and_status: "sysdig",
    a_failed_exabeam_read_is_its_class_and_status: "exabeam",
    a_failed_google_secops_read_is_its_class_and_status: "google_secops",
}

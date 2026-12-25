//! Every platform with a query runner says whether its answer is complete
//! (#4683): for a whole answer, one the vendor marks as partial, a `200` of
//! another shape, and rows cut at the limit. A new query platform fails here
//! until it has a row. And with the same rows, how each live check and query
//! reads a `401` and a `403` (#4777). A test binary of its own: the transport
//! it installs is the process's.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_connectors::connector::{
    BoxFuture, QueryOutcome, QueryRequest, TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::runtime::block_on;
use opentide_connectors::transport::{
    self, HeaderMap, Request, Response, StatusCode, Transport, TransportFactory, TransportFailure,
    TransportSpec,
};
use opentide_connectors::{ConnectorError, Environment, HttpClient, Platform, Tenant};
use tokio_util::sync::CancellationToken;

/// A tenant that answers every search with `answer`, and the requests around
/// a search (sign-in, version, validation, job start) as its vendor does.
#[derive(Clone, Debug)]
struct Wire {
    platform: &'static str,
    answer: String,
    /// Under a live check, Carbon Black's validation is the call under test,
    /// not a step before the search.
    live: bool,
    /// The HTTP status of the search's answer.
    status: u16,
    /// What Kibana's rule preview answers.
    preview: String,
    /// What Carbon Black's job says of its progress.
    progress: String,
    /// The answer of the first search only, when it differs from the rest.
    first: Arc<Mutex<Option<String>>>,
}

/// What a search is answered with.
#[derive(Clone, Debug)]
struct Script<'a> {
    answer: &'a str,
    status: u16,
    preview: &'a str,
    progress: &'a str,
    first: Option<&'a str>,
}

impl<'a> Script<'a> {
    fn of(answer: &'a str) -> Self {
        Self {
            answer,
            status: 200,
            preview: r#"{"previewId":"p","logs":[]}"#,
            progress: r#"{"contacted":1,"completed":1}"#,
            first: None,
        }
    }
}

impl Transport for Wire {
    fn execute<'a>(
        &'a self,
        request: Request,
        _cancel: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        let url = request.url().clone();
        let path = url.path();
        let post = request.method().as_str() == "POST";
        let around = if path.contains("token") {
            Some(r#"{"access_token":"stand-in","expires_in":3600,"token_type":"Bearer"}"#)
        } else {
            match self.platform {
                "splunk" if path.contains("server/info") => Some(
                    r#"<feed xmlns:s="http://dev.splunk.com/ns/rest"><entry><content type="text/xml"><s:dict><s:key name="version">9.4.0</s:key></s:dict></content></entry></feed>"#,
                ),
                "graylog" if path.trim_end_matches('/') == "/api" => {
                    Some(r#"{"version":"7.0.0+abc"}"#)
                }
                "carbon_black_cloud" if !self.live && path.ends_with("search_validation") => {
                    Some(r#"{"valid":true}"#)
                }
                "carbon_black_cloud" if path.ends_with("search_jobs") => Some(r#"{"job_id":"j"}"#),
                "carbon_black_cloud" if url.query() == Some("start=0&rows=0") => {
                    Some(self.progress.as_str())
                }
                "elastic" if path.ends_with("rules/preview") => Some(self.preview.as_str()),
                "crowdstrike" if post && path.ends_with("queryjobs") => Some(r#"{"id":"j"}"#),
                _ => None,
            }
        };
        let status = if self.platform == "crowdstrike" && path.contains("token") {
            201
        } else if around.is_none() {
            self.status
        } else {
            200
        };
        let body = around.map_or_else(
            || {
                let first = self.first.lock().unwrap().take();
                first.unwrap_or_else(|| self.answer.clone())
            },
            str::to_owned,
        );
        Box::pin(async move {
            Ok(Response::new(
                StatusCode::from_u16(status).unwrap(),
                HeaderMap::new(),
                url,
                (Duration::ZERO, Duration::ZERO),
                Ok(body.into_bytes()),
            ))
        })
    }
}

impl TransportFactory for Wire {
    fn make(&self, _spec: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, transport::SetupError> {
        Ok(Arc::new(self.clone()))
    }
}

/// One platform's answers: two rows in all, so that a limit of 1 cuts them.
struct Vendor {
    platform: &'static str,
    language: &'static str,
    setup: &'static str,
    /// Two rows and nothing wrong.
    whole: &'static str,
    /// Fewer rows, with each of the vendor's own signs that rows are missing;
    /// none where it has no such sign that opentide knows.
    partial: &'static [&'static str],
}

const AZURE: &str = "azure_tenant_id = \"t\"\nazure_client_id = \"c\"\n\
     azure_client_secret = \"$SECRET\"\nazure_subscription_id = \"s\"\nresource_group = \"r\"\n\
     workspace_name = \"w\"\nworkspace_id = \"11111111-2222-4333-8444-555555555555\"\n";
const ELASTIC: &str = "url = \"https://kibana.invalid\"\n\
     elasticsearch_url = \"https://es.invalid\"\napi_key = \"$SECRET\"\nindex = [\"logs-*\"]\n";

const VENDORS: &[Vendor] = &[
    Vendor {
        platform: "sentinel",
        language: "kql",
        setup: AZURE,
        whole: r#"{"tables":[{"columns":[{"name":"a","type":"string"}],"rows":[["1"],["2"]]}]}"#,
        partial: &[
            r#"{"tables":[{"columns":[{"name":"a","type":"string"}],"rows":[["1"]]}],"error":{"message":"cut"}}"#,
        ],
    },
    Vendor {
        platform: "microsoft_defender",
        language: "kql",
        setup: "tenant_id = \"t\"\nclient_id = \"c\"\nclient_secret = \"$SECRET\"\n",
        whole: r#"{"schema":[{"name":"a"}],"results":[{"a":1},{"a":2}]}"#,
        partial: &[r#"{"schema":[{"name":"a"}],"results":[{"a":1}],"error":{"message":"cut"}}"#],
    },
    Vendor {
        platform: "splunk",
        language: "spl",
        setup: "url = \"splunk.invalid\"\nport = 8089\napp = \"search\"\ntoken = \"$SECRET\"\n",
        whole: r#"{"fields":[{"name":"a"}],"results":[{"a":"1"},{"a":"2"}]}"#,
        partial: &[r#"{"results":[{"a":"1"}],"messages":[{"type":"WARN","text":"cut"}]}"#],
    },
    Vendor {
        platform: "sentinel_one",
        language: "powerquery",
        setup: "url = \"https://s1.invalid\"\napi_token = \"$SECRET\"\naccount_id = 1\n",
        whole: r#"{"data":{"status":"FINISHED","columns":[{"name":"a"}],"data":[["1"],["2"]]}}"#,
        partial: &[],
    },
    Vendor {
        platform: "crowdstrike",
        language: "cql",
        setup: "api = \"EU-1\"\nclient_id = \"c\"\nclient_secret = \"$SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
        whole: r#"{"done":true,"events":[{"a":1},{"a":2}]}"#,
        partial: &[
            r#"{"done":true,"events":[{"a":1}],"warnings":[{"category":"c","code":"c","message":"cut"}]}"#,
            r#"{"done":true,"events":[{"a":1}],"messages":[{"message":"cut"}]}"#,
        ],
    },
    Vendor {
        platform: "harfanglab",
        language: "telemetry",
        setup: "url = \"https://hl.invalid/\"\napi_token = \"$SECRET\"\nsource_id = \"s\"\n",
        whole: r#"{"results":[{"a":1},{"a":2}],"count":2}"#,
        partial: &[],
    },
    Vendor {
        platform: "carbon_black_cloud",
        language: "lucene",
        setup: "url = \"https://cbc.invalid\"\norg_key = \"ORGKEY01\"\ntoken = \"$SECRET\"\n",
        whole: r#"{"num_found":2,"num_available":2,"results":[{"process_guid":"a"},{"process_guid":"b"}]}"#,
        partial: &[
            r#"{"num_found":2,"results":[{"process_guid":"a"}]}"#,
            r#"{"num_available":1,"results":[{"process_guid":"a"}]}"#,
        ],
    },
    Vendor {
        platform: "elastic",
        language: "esql",
        setup: ELASTIC,
        whole: r#"{"columns":[{"name":"a"}],"values":[[1],[2]]}"#,
        partial: &[r#"{"columns":[{"name":"a"}],"values":[[1]],"is_partial":true}"#],
    },
    Vendor {
        platform: "elastic",
        language: "eql",
        setup: ELASTIC,
        whole: r#"{"hits":{"events":[{"_source":{"a":1}},{"_source":{"a":2}}]}}"#,
        partial: &[r#"{"hits":{"events":[{"_source":{"a":1}}]},"is_partial":true}"#],
    },
    Vendor {
        platform: "elastic",
        language: "lucene",
        setup: ELASTIC,
        whole: r#"{"hits":{"hits":[{"_source":{"a":1}},{"_source":{"a":2}}]}}"#,
        partial: &[
            r#"{"hits":{"hits":[{"_source":{"a":1}}]},"_clusters":{"partial":1}}"#,
            r#"{"hits":{"hits":[{"_source":{"a":1}}]},"timed_out":true}"#,
        ],
    },
    Vendor {
        platform: "elastic",
        language: "kuery",
        setup: ELASTIC,
        whole: r#"{"hits":{"hits":[{"_source":{"a":1}},{"_source":{"a":2}}]}}"#,
        partial: &[r#"{"hits":{"hits":[{"_source":{"a":1}}]},"_shards":{"failed":1}}"#],
    },
    Vendor {
        platform: "graylog",
        language: "lucene",
        setup: "url = \"https://graylog.invalid\"\ntoken = \"$SECRET\"\nstreams = [\"000000000000000000000001\"]\n",
        whole: r#"{"schema":[{"field":"a"}],"datarows":[["1"],["2"]]}"#,
        partial: &[r#"{"schema":[{"field":"a"}],"datarows":[["1"]],"errors":["cut"]}"#],
    },
    Vendor {
        platform: "exabeam",
        language: "exabeam",
        setup: "api_url = \"https://exabeam.invalid\"\nclient_id = \"c\"\nclient_secret = \"$SECRET\"\n",
        whole: r#"{"rows":[{"a":1},{"a":2}],"totalRows":2}"#,
        partial: &[r#"{"rows":[{"a":1}],"errors":[{"message":"cut"}]}"#],
    },
    Vendor {
        platform: "google_secops",
        language: "yaral",
        setup: "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\n",
        whole: r#"{"events":{"events":[{"udm":{"a":1}},{"udm":{"a":2}}]}}"#,
        partial: &[],
    },
    Vendor {
        platform: "datadog",
        language: "datadog",
        setup: "site = \"datadoghq.eu\"\napi_key = \"$SECRET\"\napp_key = \"$SECRET\"\n",
        whole: r#"{"data":[{"id":"1","attributes":{"a":1}},{"id":"2","attributes":{"a":2}}],"meta":{"status":"done"}}"#,
        partial: &[
            r#"{"data":[{"id":"1","attributes":{"a":1}}],"meta":{"status":"timeout"}}"#,
            r#"{"data":[{"id":"1","attributes":{"a":1}}],"meta":{"status":"done","warnings":[{"code":"c"}]}}"#,
        ],
    },
];

/// One tenant call at a time: the installed transport is the process's, and two
/// tests at once would swap it, so that a request left for the real vendor.
static ONE_TRANSPORT: Mutex<()> = Mutex::new(());

/// *call* with a tenant of *vendor* that answers *answer*, and the request.
fn with_tenant<T>(
    vendor: &Vendor,
    script: &Script<'_>,
    live: bool,
    call: impl FnOnce(&dyn Platform, TenantContext<'_>, QueryRequest) -> T,
) -> T {
    let _one = ONE_TRANSPORT
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    std::fs::write(
        &adc,
        r#"{"type":"authorized_user","client_id":"c","client_secret":"s","refresh_token":"r","token_uri":"https://google.invalid/token"}"#,
    )
    .unwrap();
    let env = Environment::default()
        .with("SECRET", "stand-in")
        .with("GOOGLE_APPLICATION_CREDENTIALS", adc.to_str().unwrap());
    let _installed = transport::install(Arc::new(Wire {
        platform: vendor.platform,
        answer: script.answer.to_owned(),
        live,
        status: script.status,
        preview: script.preview.to_owned(),
        progress: script.progress.to_owned(),
        first: Arc::new(Mutex::new(script.first.map(str::to_owned))),
    }));
    let registry = opentide_connectors::builtin_with(&env);
    let platform = registry.get(vendor.platform).unwrap();
    let setup: opentide_core::json::Object = toml::from_str(vendor.setup).unwrap();
    let tenant = Tenant::from_setup(
        vendor.platform,
        "lab",
        &setup,
        &env,
        Mode::Required,
        &opentide_connectors::http_settings(vendor.platform, Duration::from_secs(5)),
    )
    .unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let text = match (vendor.platform, live) {
        // HarfangLab's live check takes a Sigma document, not a telemetry search.
        ("harfanglab", true) => {
            "title: T\nlogsource:\n  product: windows\ndetection:\n  a:\n    B: c\n  condition: a\n"
        }
        ("harfanglab", false) => "processes",
        _ => "a",
    };
    let window = TimeWindow::check(jiff::Timestamp::now());
    let mut request = QueryRequest::new(text, vendor.language, window);
    request.timeout = Duration::from_secs(5);
    call(platform, cx, request)
}

fn run(vendor: &Vendor, answer: &str, limit: usize) -> Result<QueryOutcome, ConnectorError> {
    run_script(vendor, &Script::of(answer), limit)
}

fn run_script(
    vendor: &Vendor,
    script: &Script<'_>,
    limit: usize,
) -> Result<QueryOutcome, ConnectorError> {
    with_tenant(vendor, script, false, |platform, cx, mut request| {
        request.limit = limit;
        block_on(async { platform.query_runner().unwrap().run(cx, &request).await }).unwrap()
    })
}

fn partial(outcome: &QueryOutcome) -> bool {
    !outcome.completeness.is_complete()
}

#[test]
fn every_query_platform_has_a_row() {
    let registry = opentide_connectors::builtin();
    let missing: Vec<&str> = registry
        .ids()
        .into_iter()
        .filter(|id| registry.get(id).and_then(|p| p.query_runner()).is_some())
        .filter(|id| !VENDORS.iter().any(|vendor| vendor.platform == *id))
        .collect();
    assert!(missing.is_empty(), "no row for {missing:?}");
}

#[test]
fn every_runner_says_whether_its_answer_is_complete() {
    let mut wrong = live_checks_answered_another_shape();
    for vendor in VENDORS {
        let name = format!("{} {}", vendor.platform, vendor.language);
        match run(vendor, vendor.whole, 10) {
            Ok(found) if !partial(&found) && !found.truncated && found.rows.len() == 2 => {}
            found => wrong.push(format!("{name}, whole: {found:?}")),
        }
        match run(vendor, vendor.whole, 1) {
            Ok(found) if found.truncated && found.rows.len() == 1 => {}
            found => wrong.push(format!("{name}, cut at the limit: {found:?}")),
        }
        for answer in vendor.partial {
            match run(vendor, answer, 10) {
                Ok(found) if partial(&found) && !found.warnings.is_empty() => {}
                found => wrong.push(format!("{name}, the vendor's partial: {found:?}")),
            }
        }
        for other in ["{}", r#"{"message":"slow down"}"#] {
            // Google leaves empty fields out of its JSON: `{}` is no rows.
            let empty = vendor.platform == "google_secops" && other == "{}";
            match run(vendor, other, 10) {
                Ok(found) if empty && found.rows.is_empty() => {}
                // Not understood: neither a refusal of the query nor proof.
                Err(ConnectorError::Inconclusive { .. }) if !empty => {}
                found => wrong.push(format!("{name}, {other}: {found:?}")),
            }
        }
        let refusal = Script {
            status: 400,
            ..Script::of(r#"{"error":{"reason":"Unknown index [nope]"}}"#)
        };
        match run_script(vendor, &refusal, 10) {
            Err(ConnectorError::Refused {
                status: Some(400), ..
            }) => {}
            found => wrong.push(format!("{name}, a 400: {found:?}")),
        }
    }
    wrong.extend(special_answers());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `validate query --live`: an answer that is not the vendor's never says the
/// query is valid. Not a `#[test]` of its own: two tests at once would swap
/// the process's transport, and a request would leave for the real vendor.
fn live_checks_answered_another_shape() -> Vec<String> {
    let mut wrong = Vec::new();
    let registry = opentide_connectors::builtin();
    for vendor in VENDORS {
        let platform = registry.get(vendor.platform).unwrap();
        if platform.live_validator().is_none() {
            continue;
        }
        for other in ["{}", r#"{"message":"slow down"}"#] {
            // Google's `{}` is a search that found nothing.
            if vendor.platform == "google_secops" && other == "{}" {
                continue;
            }
            let script = Script::of(other);
            let checked = with_tenant(vendor, &script, true, |platform, cx, request| {
                let validator = platform.live_validator().unwrap();
                block_on(async { validator.validate(cx, &request).await }).unwrap()
            });
            if !matches!(checked, Err(ConnectorError::Inconclusive { .. })) {
                wrong.push(format!(
                    "{} {}, live, {other}: {checked:?}",
                    vendor.platform, vendor.language
                ));
            }
        }
    }
    wrong
}

fn vendor(platform: &str, language: &str) -> &'static Vendor {
    VENDORS
        .iter()
        .find(|vendor| vendor.platform == platform && vendor.language == language)
        .unwrap()
}

/// The answers one vendor alone can give. Not a `#[test]` of its own, as
/// [`live_checks_answered_another_shape`].
fn special_answers() -> Vec<String> {
    let mut wrong = Vec::new();
    // Rows that are not the vendor's shape are an error, never 0 rows.
    for (platform, language, answer) in [
        ("splunk", "spl", r#"{"results":["x"]}"#),
        (
            "datadog",
            "datadog",
            r#"{"data":["x"],"meta":{"status":"done"}}"#,
        ),
        ("exabeam", "exabeam", r#"{"rows":["x"]}"#),
        ("microsoft_defender", "kql", r#"{"results":["x"]}"#),
        ("harfanglab", "telemetry", r#"{"results":["x"]}"#),
        ("carbon_black_cloud", "lucene", r#"{"results":["x"]}"#),
        ("elastic", "esql", r#"{"columns":[],"values":["x"]}"#),
        ("elastic", "eql", r#"{"hits":{"events":["x"]}}"#),
        ("elastic", "lucene", r#"{"hits":{"hits":["x"]}}"#),
        (
            "graylog",
            "lucene",
            r#"{"schema":[{"field":"a"}],"datarows":["x"]}"#,
        ),
        (
            "sentinel",
            "kql",
            r#"{"tables":[{"columns":[],"rows":["x"]}]}"#,
        ),
        (
            "sentinel_one",
            "powerquery",
            r#"{"data":{"status":"FINISHED","columns":[],"data":["x"]}}"#,
        ),
        ("crowdstrike", "cql", r#"{"done":true,"events":["x"]}"#),
        ("google_secops", "yaral", r#"{"events":"x"}"#),
        ("google_secops", "yaral", r#"{"events":{"events":["x"]}}"#),
    ] {
        match run(vendor(platform, language), answer, 10) {
            Err(ConnectorError::Inconclusive { .. }) => {}
            found => wrong.push(format!("{platform} {language}, {answer}: {found:?}")),
        }
    }
    // Some events read and some not: the rows are partial.
    match run(
        vendor("crowdstrike", "cql"),
        r#"{"done":true,"events":[{"a":1},"x"]}"#,
        10,
    ) {
        Ok(found) if partial(&found) && found.rows.len() == 1 => {}
        found => wrong.push(format!(
            "crowdstrike, one event of another shape: {found:?}"
        )),
    }
    // The schema does not require `meta.status`: absent is not partial.
    let datadog = vendor("datadog", "datadog");
    match run(datadog, r#"{"data":[],"meta":{}}"#, 10) {
        Ok(found) if !partial(&found) => {}
        found => wrong.push(format!("datadog, no meta.status: {found:?}")),
    }
    // A cursor that can't be read is no last page (#4803).
    match run(
        datadog,
        r#"{"data":[{"id":"1","attributes":{}}],"meta":{"status":"done","page":{"after":7}}}"#,
        10,
    ) {
        Err(ConnectorError::Inconclusive { .. }) => {}
        found => wrong.push(format!("datadog, an unreadable cursor: {found:?}")),
    }
    // A partial first page stays partial after a page that is done.
    let paged = Script {
        first: Some(
            r#"{"data":[{"id":"1","attributes":{}}],"meta":{"status":"timeout","page":{"after":"n"}}}"#,
        ),
        ..Script::of(r#"{"data":[{"id":"2","attributes":{}}],"meta":{"status":"done"}}"#)
    };
    match run_script(datadog, &paged, 10) {
        Ok(found) if partial(&found) && found.rows.len() == 2 => {}
        found => wrong.push(format!("datadog, a partial first page: {found:?}")),
    }
    // "No data available" with sensors still to answer is not a finished
    // search.
    let carbon = vendor("carbon_black_cloud", "lucene");
    let unfinished = Script {
        progress: r#"{"contacted":4,"completed":1,"message":"No data available"}"#,
        ..Script::of(carbon.whole)
    };
    match run_script(carbon, &unfinished, 10) {
        Err(ConnectorError::QueryTimedOut { .. }) => {}
        found => wrong.push(format!("carbon black, unfinished: {found:?}")),
    }
    // Kibana's preview warnings keep their words.
    let kuery = vendor("elastic", "kuery");
    let warned = Script {
        preview: r#"{"previewId":"p","logs":[{"warnings":["the rule matched no index yet"]}]}"#,
        ..Script::of(kuery.whole)
    };
    match run_script(kuery, &warned, 10) {
        Ok(found)
            if found
                .warnings
                .iter()
                .any(|said| said.contains("the rule matched no index yet")) => {}
        found => wrong.push(format!("kuery, a preview warning: {found:?}")),
    }
    wrong
}

/// The platforms whose `403` can be about one query (a table, a stream the
/// role cannot read), so that it fails that query with the vendor's reason and
/// leaves the tenant's others to be checked (docs/cli/validate-query.md, "A `403`
/// from Log Analytics or Graylog"). Every other `403`, and every `401`, is the
/// credential's.
const SCOPED_403: &[&str] = &["sentinel", "graylog"];

/// Every live check and query runner of [`VENDORS`], against a tenant that
/// answers `401` (again after a new token, where the platform asks for one)
/// and `403`. A platform with no live validator (CrowdStrike) has
/// no live row; a platform with neither (Bitdefender, Sysdig) has no row, and
/// [`every_query_platform_has_a_row`] and the live validators below hold that
/// none is left out.
#[test]
fn a_refused_credential_is_never_a_refused_query() {
    let registry = opentide_connectors::builtin();
    let unlisted: Vec<&str> = registry
        .ids()
        .into_iter()
        .filter(|id| registry.get(id).and_then(|p| p.live_validator()).is_some())
        .filter(|id| !VENDORS.iter().any(|vendor| vendor.platform == *id))
        .collect();
    assert!(unlisted.is_empty(), "no row for {unlisted:?}");
    let mut wrong = Vec::new();
    for vendor in VENDORS {
        let platform = registry.get(vendor.platform).unwrap();
        for status in [401, 403] {
            // Exabeam renews a token only when the `401` says it expired.
            let script = Script {
                status,
                ..Script::of(
                    r#"{"error":{"code":"Denied","message":"token expired: no role"},"message":"token expired: no role"}"#,
                )
            };
            let mut entries = vec![("query", run_script(vendor, &script, 10).map(|_| ()))];
            if platform.live_validator().is_some() {
                let checked = with_tenant(vendor, &script, true, |platform, cx, request| {
                    let validator = platform.live_validator().unwrap();
                    block_on(async { validator.validate(cx, &request).await }).unwrap()
                });
                entries.push(("live", checked.map(|_| ())));
            }
            for (entry, found) in entries {
                let right = match &found {
                    Err(error) if status == 403 && SCOPED_403.contains(&vendor.platform) => {
                        matches!(error, ConnectorError::Refused { .. })
                            && error.status() == Some(403)
                            && error.text().contains("no role")
                    }
                    Err(error) => error.refused_credential() && error.status() == Some(status),
                    Ok(()) => false,
                };
                if !right {
                    wrong.push(format!(
                        "{} {} {entry}, {status}: {found:?}",
                        vendor.platform, vendor.language
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

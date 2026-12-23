//! One listing per tenant per run (deployment-state, "The listing"; #4305),
//! for every platform whose registry row has `adopts_by_marker`: several
//! rules with no recorded id deployed at once on two tenants, each tenant a
//! stand-in (wiremock) that counts the listings asked of it.
//!
//! The rules are deletes, which send a tenant nothing but the lookup: one
//! whose marker two rules of the tenant carry fails naming both ids, which
//! shows that the listing read was that tenant's; the others find nothing.
//!
//! A platform that starts to adopt fails `every_adopting_platform_has_a_row`
//! until it has a row here.
//! Every answer is synthetic, written from the shapes the connectors read.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use opentide_connectors::connector::{
    DeployRequest, Deployer, Operation, TenantContext, TenantState,
};
use opentide_connectors::credentials::Mode;
use opentide_connectors::deploy::adopt::MISSING;
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;
use wiremock::matchers::any;
use wiremock::{Mock, MockServer, Request, Respond, ResponseTemplate};

/// The rules deployed at once on each tenant: the first is on it twice, the
/// others are not on it.
const RULES: [&str; 5] = [
    "00000000-0000-4000-8003-000000000001",
    "00000000-0000-4000-8003-000000000002",
    "00000000-0000-4000-8003-000000000003",
    "00000000-0000-4000-8003-000000000004",
    "00000000-0000-4000-8003-000000000005",
];

const TENANTS: [&str; 2] = ["one", "two"];

/// The adopting platforms that do not list a tenant once per run, and why.
const NOT_LISTED_WHOLE: [(&str, &str); 1] = [(
    "sysdig",
    "it has no listing of a tenant's rules by marker: it asks for each rule by name \
     (`GET /api/secure/rules/groups?name=`) and adopts by tag (sysdig-1.1, \"Pull-request \
     staging\")",
)];

/// What a stand-in answers a request.
enum Answer {
    /// The whole listing of the tenant, in one page.
    Listing(Value),
    /// Anything else a deploy asks on the way (a sign-in, a version), and its
    /// status.
    Other(u16, Value),
}

struct Row {
    id: &'static str,
    /// The connector, given the address of the first tenant's stand-in.
    deployer: fn(&str, &Environment) -> Box<dyn Deployer>,
    /// The tenant's `setup` (TOML), at an address. `$SECRET` is the tenant's
    /// name.
    setup: fn(&str) -> String,
    /// The answer to a request on the tenant that holds a rule under each of
    /// the ids, all carrying the marker of the UUID.
    answer: fn(&Request, &[String; 2], &str) -> Answer,
    /// The body of a delete.
    body: &'static str,
}

static ROWS: [Row; 8] = [
    Row {
        id: "bitdefender",
        deployer: |_, _| Box::new(opentide_connectors::bitdefender::Bitdefender::default()),
        setup: |url| format!("url = \"{url}/api\"\napi_key = \"$SECRET\"\n"),
        answer: |request, ids, uuid| {
            let call = body(request);
            assert_eq!(call["method"], "getCustomRulesList");
            let items = ids
                .each_ref()
                .map(|id| json!({"id": id, "name": id, "tags": [format!("opentide:{uuid}")]}));
            Answer::Listing(json!({"jsonrpc": "2.0", "id": call["id"], "result": {
                "items": items, "page": 1, "pagesCount": 1, "perPage": 100, "total": 2,
            }}))
        },
        body: "",
    },
    Row {
        id: "crowdstrike",
        // Its address is not a setting: the first stand-in answers for both
        // tenants, told apart by the token it gave each ([`Fake`]).
        deployer: |url, _| {
            let url: &'static str = Box::leak(url.to_owned().into_boxed_str());
            Box::new(opentide_connectors::crowdstrike::Crowdstrike::at(url))
        },
        setup: |_| {
            "api = \"EU-1\"\nclient_id = \"$SECRET\"\nclient_secret = \"$SECRET\"\n".to_owned()
        },
        answer: |request, ids, uuid| match request.url.path() {
            "/oauth2/token" => {
                let asked = String::from_utf8(request.body.clone()).unwrap();
                let tenant = TENANTS
                    .into_iter()
                    .find(|tenant| asked.contains(&format!("client_id={tenant}")))
                    .unwrap();
                Answer::Other(201, json!({"access_token": tenant, "expires_in": 1799}))
            }
            "/correlation-rules/queries/rules/v1" => Answer::Listing(json!({
                "resources": ids, "meta": {"pagination": {"total": 2}},
            })),
            path => {
                assert_eq!(path, "/correlation-rules/entities/rules/v1");
                let rules = ids.each_ref().map(|id| {
                    json!({"id": id, "rule_id": id, "description": format!("opentide: {uuid}")})
                });
                Answer::Other(200, json!({"resources": rules}))
            }
        },
        body: "",
    },
    Row {
        id: "datadog",
        deployer: |_, _| Box::new(opentide_connectors::datadog::Datadog::new()),
        setup: |url| {
            format!(
                "site = \"datadoghq.eu\"\napi_key = \"$SECRET\"\napp_key = \"$SECRET\"\n\
                 api_url = \"{url}/\"\n"
            )
        },
        answer: |request, ids, uuid| {
            assert_eq!(request.url.path(), "/api/v2/security_monitoring/rules");
            let data = ids
                .each_ref()
                .map(|id| json!({"id": id, "tags": [format!("opentide_uuid:{uuid}")]}));
            Answer::Listing(json!({"data": data, "meta": {"page": {"total_count": 2}}}))
        },
        body: "",
    },
    Row {
        id: "exabeam",
        deployer: |_, _| Box::new(opentide_connectors::exabeam::Exabeam::new()),
        setup: |url| {
            format!(
                "region = \"eu\"\nclient_id = \"$SECRET\"\nclient_secret = \"$SECRET\"\n\
                 api_url = \"{url}/\"\n"
            )
        },
        answer: |request, ids, uuid| {
            if request.url.path() == opentide_connectors::exabeam::TOKEN_PATH {
                return Answer::Other(
                    200,
                    json!({
                        "access_token": "t", "token_type": "Bearer", "expires_in": 14400,
                    }),
                );
            }
            assert_eq!(request.url.path(), "/correlation-rules/v2/rules");
            let rules = ids
                .each_ref()
                .map(|id| json!({"id": id, "description": format!("opentide: {uuid}")}));
            Answer::Listing(json!(rules))
        },
        body: "",
    },
    Row {
        id: "google_secops",
        deployer: |_, env| {
            Box::new(opentide_connectors::google_secops::GoogleSecops::new(
                env.clone(),
            ))
        },
        setup: |url| {
            format!(
                "project = \"acme\"\nlocation = \"eu\"\ninstance = \"i-1\"\nendpoint = \"{url}\"\n"
            )
        },
        answer: |request, ids, uuid| {
            if request.url.path() == "/token" {
                return Answer::Other(200, json!({"access_token": "t", "expires_in": 3600}));
            }
            assert!(request.url.path().ends_with("/instances/i-1/rules"));
            let rules = ids.each_ref().map(|id| {
                json!({
                    "name": format!("projects/acme/locations/eu/instances/i-1/rules/{id}"),
                    "text": format!(
                        "rule r {{\n  meta:\n    opentide_uuid = \"{uuid}\"\n  events:\n    \
                         $e.metadata.event_type = \"X\"\n  condition:\n    $e\n}}\n"
                    ),
                })
            });
            Answer::Listing(json!({"rules": rules}))
        },
        body: "",
    },
    Row {
        id: "graylog",
        deployer: |_, _| Box::new(opentide_connectors::graylog::Graylog::new()),
        setup: |url| format!("url = \"{url}\"\ntoken = \"$SECRET\"\nstreams = []\n"),
        answer: |request, ids, uuid| {
            // The read of an id no definition has, which shows that the token
            // reads them all (#4494): Graylog's own 404.
            const NO_DEFINITION: &str = "000000000000000000000000";
            if request.url.path() == format!("/api/events/definitions/{NO_DEFINITION}") {
                return Answer::Other(
                    404,
                    json!({
                        "type": "ApiError",
                        "message": format!("Event definition <{NO_DEFINITION}> doesn't exist"),
                    }),
                );
            }
            if request.url.path() != "/api/events/definitions/paginated" {
                return Answer::Other(200, json!({"version": "7.2.0"}));
            }
            let definitions = ids.each_ref().map(|id| {
                json!({"id": id, "title": id, "tags": [format!("opentide.{uuid}")],
                       "description": ""})
            });
            Answer::Listing(json!({
                "pagination": {"total": 2, "count": 2, "page": 1, "per_page": 100},
                "total": 0, "elements": definitions,
            }))
        },
        body: "",
    },
    Row {
        id: "harfanglab",
        deployer: |_, _| Box::new(opentide_connectors::harfanglab::HarfangLab::default()),
        setup: |url| {
            format!("url = \"{url}/\"\napi_token = \"$SECRET\"\nyara_source_id = \"source\"\n")
        },
        answer: |request, ids, uuid| {
            assert_eq!(
                request.url.path(),
                "/api/data/threat_intelligence/YaraFile/"
            );
            let files = ids.each_ref().map(|id| {
                json!({"id": id, "source_id": "source", "content": format!(
                    "rule r {{ meta: id = \"{uuid}\" condition: true }}"
                )})
            });
            Answer::Listing(json!({"count": 2, "next": null, "results": files}))
        },
        // A delete names its kind: only YARA files are found by marker.
        body: "{\"kind\": \"YARA\"}",
    },
    Row {
        id: "sentinel_one",
        deployer: |_, _| Box::new(opentide_connectors::sentinel_one::SentinelOne::default()),
        setup: |url| {
            format!("url = \"{url}\"\napi_token = \"$SECRET\"\naccount_id = 4242\nsite_id = 77\n")
        },
        answer: |request, ids, uuid| {
            assert_eq!(request.url.path(), "/web/api/v2.1/cloud-detection/rules");
            let rules = ids.each_ref().map(|id| {
                json!({"id": id, "siteId": "77", "accountId": "4242",
                       "description": format!("opentide: {uuid}")})
            });
            Answer::Listing(json!({
                "data": rules, "errors": [], "pagination": {"nextCursor": null},
            }))
        },
        body: "",
    },
];

fn body(request: &Request) -> Value {
    serde_json::from_slice(&request.body).unwrap()
}

/// The ids of the two rules *tenant* holds, in the shape every platform
/// takes but Google SecOps, whose own is `ru_<uuid>`.
fn held(platform: &str, tenant: usize) -> [String; 2] {
    [1, 2].map(|number| {
        let number = 10 * (tenant + 1) + number;
        if platform == "google_secops" {
            format!("ru_00000000-0000-4000-8000-{number:012}")
        } else {
            format!("{number:024}")
        }
    })
}

/// The stand-in of the tenant numbered `tenant`: it answers late, so that
/// rules sent together overlap, and counts each tenant's listings.
struct Fake {
    row: &'static Row,
    tenant: usize,
    listings: Arc<[AtomicUsize; 2]>,
}

impl Respond for Fake {
    fn respond(&self, request: &Request) -> ResponseTemplate {
        let signed = request.headers.get("Authorization");
        let tenant = if signed.is_some_and(|value| value == "Bearer two") {
            1
        } else {
            self.tenant
        };
        let ids = held(self.row.id, tenant);
        let (status, answer) = match (self.row.answer)(request, &ids, RULES[0]) {
            Answer::Listing(answer) => {
                self.listings[tenant].fetch_add(1, Ordering::SeqCst);
                (200, answer)
            }
            Answer::Other(status, answer) => (status, answer),
        };
        ResponseTemplate::new(status)
            .set_body_json(answer)
            .set_delay(Duration::from_millis(20))
    }
}

/// A tenant and what a call to it needs.
struct Connection {
    tenant: Tenant,
    http: HttpClient,
    cancel: CancellationToken,
}

impl Connection {
    fn new(platform: &str, name: &str, setup: &str, env: &Environment) -> Self {
        let setup: opentide_core::json::Object = toml::from_str(setup).unwrap();
        let env = env.clone().with("SECRET", name);
        let settings = HttpSettings::default();
        let tenant =
            Tenant::from_setup(platform, name, &setup, &env, Mode::Required, &settings).unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Self {
            tenant,
            http,
            cancel: CancellationToken::new(),
        }
    }

    fn cx(&self) -> TenantContext<'_> {
        TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.cancel,
        }
    }
}

/// What a rule failed with: its code, and the ids it names.
type Failed = (String, Option<String>);

/// Every rule sent to the tenant at once, on the state its run began with.
async fn delete_all(
    row: &Row,
    deployer: &dyn Deployer,
    connection: &Connection,
    state: &TenantState,
) -> [Failed; 5] {
    let delete = async |uuid: &str| {
        let request = DeployRequest::new(uuid, Operation::Delete, row.body)
            .adopting()
            .with_state(state.clone());
        let failure = deployer
            .deploy(connection.cx(), &request)
            .await
            .unwrap_err()
            .failure;
        let ids = failure.field("ids").map(str::to_owned);
        (failure.code.to_owned(), ids)
    };
    let [first, second, third, fourth, fifth] = RULES;
    tokio::join!(
        delete(first),
        delete(second),
        delete(third),
        delete(fourth),
        delete(fifth)
    )
    .into()
}

/// Each tenant's run begun, at once.
async fn begin(deployer: &dyn Deployer, connections: &[Connection; 2]) -> [TenantState; 2] {
    let (one, two) = tokio::join!(
        deployer.begin(connections[0].cx()),
        deployer.begin(connections[1].cx())
    );
    [one.unwrap(), two.unwrap()]
}

/// [`delete_all`] on both tenants at once.
async fn deploy(
    row: &Row,
    deployer: &dyn Deployer,
    connections: &[Connection; 2],
    states: &[TenantState; 2],
) -> [[Failed; 5]; 2] {
    tokio::join!(
        delete_all(row, deployer, &connections[0], &states[0]),
        delete_all(row, deployer, &connections[1], &states[1])
    )
    .into()
}

async fn lists_each_tenant_once_a_run(row: &'static Row) {
    let listings = Arc::new([AtomicUsize::new(0), AtomicUsize::new(0)]);
    let asked = || {
        listings
            .each_ref()
            .map(|count| count.load(Ordering::SeqCst))
    };
    let servers = [MockServer::start().await, MockServer::start().await];
    for (tenant, server) in servers.iter().enumerate() {
        let listings = Arc::clone(&listings);
        Mock::given(any())
            .respond_with(Fake {
                row,
                tenant,
                listings,
            })
            .mount(server)
            .await;
    }
    // Google SecOps's credentials are a file; both tenants sign in with it.
    let directory = tempfile::tempdir().unwrap();
    let adc = directory.path().join("adc.json");
    let credentials = json!({"type": "authorized_user", "client_id": "c", "client_secret": "s",
        "refresh_token": "r", "token_uri": format!("{}/token", servers[0].uri())});
    std::fs::write(&adc, credentials.to_string()).unwrap();
    let env = Environment::from_pairs([
        ("NO_PROXY", "*"),
        ("GOOGLE_APPLICATION_CREDENTIALS", adc.to_str().unwrap()),
    ]);
    let connections = [0, 1].map(|tenant| {
        let setup = (row.setup)(&servers[tenant].uri());
        Connection::new(row.id, TENANTS[tenant], &setup, &env)
    });
    let deployer = (row.deployer)(&servers[0].uri(), &env);
    let expected = [0, 1].map(|tenant| {
        let twice = Some(held(row.id, tenant).join(","));
        let missing = || (MISSING.to_owned(), None);
        [
            (format!("{}_rule_duplicated", row.id), twice),
            missing(),
            missing(),
            missing(),
            missing(),
        ]
    });

    let states = begin(&*deployer, &connections).await;
    assert_eq!(asked(), [0, 0], "{}: no rule asked yet", row.id);
    let sent = deploy(row, &*deployer, &connections, &states).await;
    assert_eq!(sent, expected, "{}", row.id);
    assert_eq!(asked(), [1, 1], "{}: the rules sent at once", row.id);
    let sent = deploy(row, &*deployer, &connections, &states).await;
    assert_eq!(sent, expected, "{}", row.id);
    assert_eq!(asked(), [1, 1], "{}: later rules of the run", row.id);

    let states = begin(&*deployer, &connections).await;
    let sent = deploy(row, &*deployer, &connections, &states).await;
    assert_eq!(sent, expected, "{}", row.id);
    assert_eq!(asked(), [2, 2], "{}: the next run lists afresh", row.id);
}

#[tokio::test]
async fn every_adopting_platform_lists_a_tenant_once_a_run() {
    for row in &ROWS {
        lists_each_tenant_once_a_run(row).await;
    }
}

#[test]
fn every_adopting_platform_has_a_row() {
    let mut covered: Vec<&str> = ROWS
        .iter()
        .map(|row| row.id)
        .chain(NOT_LISTED_WHOLE.iter().map(|(id, _)| *id))
        .collect();
    covered.sort_unstable();
    let mut adopting: Vec<&str> = opentide_schema::platforms::PLATFORMS
        .iter()
        .filter(|platform| platform.adopts_by_marker)
        .map(|platform| platform.id)
        .collect();
    adopting.sort_unstable();
    assert_eq!(covered, adopting, "one row, or one reason, for each");
}

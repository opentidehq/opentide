//! `answers` (#2779): what a tenant says back, through each of the fourteen
//! connectors, over a fake wire.
//!
//! One run draws a platform, one thing to do with it (deploy a rule, run a
//! query, check one live, probe the credentials, list rules) and the script of
//! answers (`fake.rs`), installs the wire as the transport of every client
//! built meanwhile, and runs the connector on a paused clock, so retries and
//! rate limits wait for nothing. What it checks:
//!
//! - the connector ends: the answer is a result or a typed error (a panic is
//!   the failure, and a run that asks more than [`fake::BUDGET`] times is
//!   a panic of the wire's), and the virtual time it waited stays under
//!   [`WAIT_PER_REQUEST`] for each request it made;
//! - no credential planted in the tenant's setup, nor the access token the
//!   sign-in mints, nor any of their encoded forms (percent, form, JSON,
//!   base64), is in an error, a result (its `Debug`) or a log line, whether
//!   the tenant echoes the request back or not (`oracles::no_secret`);
//! - a listing in honest pages comes back whole: each item once and in order,
//!   for every connector that follows `paging.rs` (ARM's and Graph's links,
//!   Datadog's cursor, Carbon Black Cloud's offsets, and the listings deploy
//!   finds a rule in by its opentide marker: SentinelOne's, CrowdStrike's,
//!   Datadog's, Graylog's, Bitdefender's and HarfangLab's YARA files); with a link back to the
//!   first page or to another host, a prefix of that or an error, and no
//!   request to the other host.

use std::collections::VecDeque;
use std::fmt::{Debug, Display};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use arbitrary::Unstructured;
use opentide_connectors::connector::{
    DeployRequest, Operation, QueryRequest, TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::{Environment, builtin_with, connect, transport};
use opentide_core::json::Object;
use opentide_schema::platforms::PlatformId;
use tokio_util::sync::CancellationToken;

use super::capture::Capture;
use super::fake::{self, Link, Mode, Paged, Style, Wire};
use crate::oracles::no_secret;

/// The longest a run may wait on the paused clock for each request it makes:
/// a rate limit's wait is capped at 120 s (`Retry-After`), and every retry is
/// a request, so a wait that no request accounts for is an unbounded one.
const WAIT_PER_REQUEST: Duration = Duration::from_secs(130);

/// What to do with the platform.
#[derive(Clone, Copy, Debug)]
enum Task {
    Deploy,
    Query,
    Validate,
    Probe,
    List,
}

/// A tenant's setup as a TOML table and the credentials in it.
struct Setup {
    table: String,
    secrets: Vec<String>,
    env: Environment,
}

/// The planted credential for *key*: with the characters a URL, a form, JSON
/// and a header each write another way.
fn secret(key: &str) -> String {
    format!("fz-{key}-a+b/c=d&e\"f\\g0123456789")
}

/// *secret* as each carrier writes it: as it is, percent-encoded, as a form,
/// JSON-escaped, and in base64 (alone, and as the password of a Basic
/// header's `app:`: the setups' client ids are `app` on the platforms that sign
/// in with one, so a platform with another user part is covered by the other
/// forms only).
fn forms(secret: &str) -> Vec<String> {
    use base64::Engine as _;
    use base64::engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD};
    let json = serde_json::to_string(secret).unwrap_or_default();
    vec![
        secret.to_owned(),
        percent_encoding::utf8_percent_encode(secret, percent_encoding::NON_ALPHANUMERIC)
            .to_string(),
        url::form_urlencoded::byte_serialize(secret.as_bytes()).collect(),
        json.trim_matches('"').to_owned(),
        STANDARD.encode(secret),
        URL_SAFE_NO_PAD.encode(secret),
        STANDARD.encode(format!("app:{secret}")),
    ]
}

/// The Application Default Credentials Google SecOps signs in with: an
/// `authorized_user` document whose token endpoint is the fake wire's.
fn adc() -> &'static str {
    static FILE: OnceLock<(tempfile::TempDir, String)> = OnceLock::new();
    let (_, path) = FILE.get_or_init(|| {
        let directory = match tempfile::tempdir() {
            Ok(directory) => directory,
            Err(error) => panic!("no scratch folder: {error}"),
        };
        let file = directory.path().join("adc.json");
        let document = serde_json::json!({
            "type": "authorized_user",
            "client_id": "fuzz-client",
            "client_secret": secret("adc_client_secret"),
            "refresh_token": secret("adc_refresh_token"),
            "token_uri": "https://oauth.tenant.invalid/token",
        });
        if let Err(error) = std::fs::write(&file, document.to_string()) {
            panic!("cannot write {}: {error}", file.display());
        }
        let path = file.to_string_lossy().into_owned();
        (directory, path)
    });
    path
}

/// The platforms that have a connector to answer.
fn deploying() -> Vec<PlatformId> {
    PlatformId::ALL
        .into_iter()
        .filter(|platform| opentide_schema::platforms::Platform::of(*platform).deploys)
        .collect()
}

fn setup_of(platform: PlatformId) -> Setup {
    let keys: &[&str] = match platform {
        PlatformId::Sentinel => &["azure_client_secret"],
        PlatformId::MicrosoftDefender | PlatformId::Crowdstrike | PlatformId::Exabeam => {
            &["client_secret"]
        }
        PlatformId::Splunk | PlatformId::CarbonBlackCloud | PlatformId::Graylog => &["token"],
        PlatformId::SentinelOne | PlatformId::Harfanglab | PlatformId::Sysdig => &["api_token"],
        PlatformId::Elastic | PlatformId::Bitdefender => &["api_key"],
        PlatformId::Datadog => &["api_key", "app_key"],
        // Rapid7 has no connector yet (#5161): `deploying` leaves it out.
        PlatformId::GoogleSecops | PlatformId::Rapid7 => &[],
    };
    let mut table = match platform {
        PlatformId::Sentinel => concat!(
            "ssl = true\nresource_group = \"soc-rg\"\nworkspace_name = \"soc\"\n",
            "workspace_id = \"11111111-2222-4333-8444-555555555555\"\n",
            "azure_tenant_id = \"contoso\"\nazure_subscription_id = \"sub-0001\"\n",
            "azure_client_id = \"app\"\n"
        ),
        PlatformId::MicrosoftDefender => "tenant_id = \"contoso\"\nclient_id = \"app\"\n",
        PlatformId::Splunk => "url = \"splunk.invalid\"\nport = 8089\napp = \"search\"\nssl = true\n",
        PlatformId::SentinelOne => {
            "url = \"https://s1.invalid\"\naccount_id = 4242\nsite_id = 77\n"
        }
        PlatformId::Crowdstrike => {
            "ssl = true\napi = \"EU-1\"\nclient_id = \"app\"\ncustomer_id = \"0123456789ABCDEF-12\"\n"
        }
        PlatformId::Harfanglab => {
            "url = \"https://hl.invalid/\"\nsigma_source_id = \"src-0001\"\nyara_source_id = \"src-0002\"\n"
        }
        PlatformId::CarbonBlackCloud => "url = \"https://cbc.invalid\"\norg_key = \"a/b?c#d\"\n",
        PlatformId::Elastic => concat!(
            "url = \"https://kibana.invalid\"\n",
            "elasticsearch_url = \"https://es.invalid\"\nindex = [\"logs-*\"]\n"
        ),
        PlatformId::Sysdig => "url = \"https://sysdig.invalid\"\n",
        PlatformId::Bitdefender => {
            "ssl = true\nurl = \"https://gz.invalid/api\"\nkey_type = \"personal\"\n"
        }
        PlatformId::Graylog => concat!(
            "ssl = true\nurl = \"https://graylog.invalid\"\nstreams = [\"sysmon\"]\n",
            "[stream_ids]\nsysmon = \"65f0c0ffee0123456789abcd\"\n"
        ),
        PlatformId::Exabeam => "ssl = true\nregion = \"eu\"\nclient_id = \"app\"\n",
        PlatformId::GoogleSecops => concat!(
            "project = \"acme\"\nlocation = \"eu\"\n",
            "instance = \"3f0ac524-5ae1-4bfd-b86d-53afc953e7e6\"\n",
            "endpoint = \"https://chronicle.invalid\"\n"
        ),
        PlatformId::Datadog => "site = \"datadoghq.eu\"\n",
        PlatformId::Rapid7 => "region = \"eu\"\n",
    }
    .to_owned();
    // The credentials go in before any table: a key after `[stream_ids]`
    // would belong to it.
    let mut head = String::new();
    for key in keys {
        // A literal string: the secret holds a backslash and a quote.
        head.push_str(&format!("{key} = '{}'\n", secret(key)));
    }
    table.insert_str(0, &head);
    let mut secrets: Vec<String> = keys.iter().map(|key| secret(key)).collect();
    secrets.push(fake::ACCESS_TOKEN.to_owned());
    let env = if platform == PlatformId::GoogleSecops {
        secrets.push(secret("adc_client_secret"));
        secrets.push(secret("adc_refresh_token"));
        Environment::from_pairs([("GOOGLE_APPLICATION_CREDENTIALS", adc())])
    } else {
        Environment::default()
    };
    Setup {
        table,
        secrets,
        env,
    }
}

/// The languages a query may name.
const LANGUAGES: &[&str] = &[
    "",
    "",
    "kql",
    "spl",
    "esql",
    "eql",
    "kuery",
    "lucene",
    "cql",
    "telemetry",
    "powerquery",
    "exabeam",
    "yaral",
    "datadog",
    "falco",
    "yara",
    "nope",
];

/// The rule ids a deploy names.
const RULE_IDS: &[&str] = &[
    "5f1c3a2e-0b7d-4c1e-9a58-2f6d7e8c9b01",
    "r-1",
    "a/b?c#d",
    "../../etc",
    "",
    "ünï 🙂",
    "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1",
];

/// How *platform*'s client pages when it does *task*: every connector that
/// follows `paging.rs` has one (a test holds it to that).
fn paged_style(task: Task, platform: PlatformId) -> Option<Style> {
    match (task, platform) {
        (Task::List, PlatformId::Sentinel) => Some(Style::Links("value", "nextLink")),
        (Task::List, PlatformId::MicrosoftDefender) => {
            Some(Style::Links("value", "@odata.nextLink"))
        }
        (Task::Query, PlatformId::Datadog) => Some(Style::Cursor),
        (Task::Query, PlatformId::CarbonBlackCloud) => Some(Style::Offset),
        (Task::List, PlatformId::SentinelOne) => Some(Style::StarCursor),
        (Task::List, PlatformId::Crowdstrike) => Some(Style::FalconOffset),
        (Task::List, PlatformId::Datadog) => Some(Style::DatadogRules),
        (Task::List, PlatformId::Graylog) => Some(Style::GraylogDefinitions),
        (Task::List, PlatformId::Bitdefender) => Some(Style::GravityZoneRules),
        (Task::List, PlatformId::Harfanglab) => Some(Style::HarfangLabFiles),
        _ => None,
    }
}

/// A tenant's answers to one run: a script, or honest pages.
fn draw_mode(
    u: &mut Unstructured<'_>,
    platform: PlatformId,
    task: Task,
) -> arbitrary::Result<(Mode, Option<Paged>)> {
    if let Some(style) = paged_style(task, platform)
        && u.ratio(3, 4)?
    {
        let links = matches!(style, Style::Links(..));
        // A cursor names no host: its spoilt form is a cursor that comes back.
        let cursor = matches!(style, Style::StarCursor);
        // Falcon's, Datadog's and Graylog's pages are of the 100 asked for:
        // more than two pages' worth for the listing to page at all.
        let most = if matches!(
            style,
            Style::FalconOffset | Style::DatadogRules | Style::GraylogDefinitions
        ) {
            250
        } else {
            25
        };
        let paged = Paged {
            ids: (0..u.int_in_range(0..=most)?)
                .map(|n| format!("item-{n:03}"))
                .collect(),
            size: u.int_in_range(1..=7usize)?,
            style,
            link: if links {
                *u.choose(&[Link::Honest, Link::Honest, Link::Back, Link::Foreign])?
            } else if cursor {
                *u.choose(&[Link::Honest, Link::Honest, Link::Back])?
            } else {
                Link::Honest
            },
        };
        return Ok((Mode::Paged(paged.clone()), Some(paged)));
    }
    let pool = fake::pool(platform.as_str());
    let mut replies = VecDeque::new();
    let ordered = !pool.is_empty() && u.ratio(1, 2)?;
    let start = if u.ratio(1, 2)? {
        0
    } else {
        u.int_in_range(0..=pool.len().saturating_sub(1))?
    };
    for n in 0..u.int_in_range(1..=24usize)? {
        replies.push_back(if ordered && u.ratio(7, 8)? {
            fake::recorded(u, &pool, start + n)?
        } else {
            fake::reply(u, &pool)?
        });
    }
    Ok((Mode::Script(replies), None))
}

/// The run's task, one the platform has.
fn draw_task(
    u: &mut Unstructured<'_>,
    platform: PlatformId,
    connector: &dyn opentide_connectors::Platform,
) -> arbitrary::Result<Task> {
    let mut tasks = Vec::new();
    if connector.deployer().is_some() {
        tasks.push(Task::Deploy);
    }
    if connector.query_runner().is_some() {
        tasks.push(Task::Query);
    }
    if connector.live_validator().is_some() {
        tasks.push(Task::Validate);
    }
    if connector.prober().is_some() {
        tasks.push(Task::Probe);
    }
    if matches!(
        platform,
        PlatformId::Sentinel
            | PlatformId::MicrosoftDefender
            | PlatformId::Elastic
            | PlatformId::SentinelOne
            | PlatformId::Crowdstrike
            | PlatformId::Datadog
            | PlatformId::Rapid7
            | PlatformId::Graylog
            | PlatformId::Bitdefender
            | PlatformId::Harfanglab
    ) {
        tasks.push(Task::List);
    }
    if tasks.is_empty() {
        return Err(arbitrary::Error::IncorrectFormat);
    }
    Ok(*u.choose(&tasks)?)
}

/// The HTTP settings a run of *task* on *platform* is built with: a deploy's
/// own, the others' 30 s.
fn settings_for(task: Task, platform: PlatformId) -> opentide_connectors::HttpSettings {
    match task {
        Task::Deploy => opentide_connectors::deploy_http_settings(platform.as_str()),
        _ => opentide_connectors::http_settings(platform.as_str(), Duration::from_secs(30)),
    }
}

/// The virtual time a run that made *requests* may wait: [`WAIT_PER_REQUEST`]
/// for each, and one more, so a run that made none may still have waited once.
fn allowed_wait(requests: usize) -> Duration {
    WAIT_PER_REQUEST.saturating_mul(u32::try_from(requests + 1).unwrap_or(u32::MAX))
}

/// What the connector said.
struct Said {
    /// It returned a result, not an error.
    ok: bool,
    /// Its error's `Display` and `Debug`, or its result's `Debug`.
    text: String,
    /// The listing's or the rows' items, as text, in order.
    listed: Option<Vec<String>>,
}

/// An error says something.
fn failed(error: &(impl Debug + Display)) -> Said {
    let shown = error.to_string();
    assert!(!shown.is_empty(), "an error with no message: {error:?}");
    Said {
        ok: false,
        text: format!("{shown}\n{error:?}"),
        listed: None,
    }
}

fn recorded<T: Debug, E: Debug + Display>(result: &Result<T, E>) -> Said {
    match result {
        Ok(value) => Said {
            ok: true,
            text: format!("{value:?}"),
            listed: None,
        },
        Err(error) => failed(error),
    }
}

async fn perform(
    inputs: &Inputs,
    platform: PlatformId,
    task: Task,
    cx: TenantContext<'_>,
    connector: &dyn opentide_connectors::Platform,
) -> Said {
    let window = TimeWindow::check(jiff::Timestamp::from_second(1_800_000_000).unwrap_or_default());
    let nothing = Said {
        ok: true,
        text: String::new(),
        listed: None,
    };
    let mut request = QueryRequest::new(inputs.query.clone(), inputs.language.clone(), window);
    request.limit = inputs.limit;
    request.timeout = Duration::from_secs(30);
    match task {
        Task::Deploy => {
            let Some(deployer) = connector.deployer() else {
                return nothing;
            };
            let state = match deployer.begin(cx).await {
                Ok(state) => state,
                Err(error) => return failed(&error),
            };
            let deploy = DeployRequest::new(
                inputs.rule_id.clone(),
                inputs.operation,
                inputs.body.clone(),
            )
            .with_state(state);
            recorded(&deployer.deploy(cx, &deploy).await)
        }
        Task::Query => {
            let Some(runner) = connector.query_runner() else {
                return nothing;
            };
            match runner.run(cx, &request).await {
                Ok(outcome) => Said {
                    ok: true,
                    text: format!("{outcome:?}"),
                    listed: Some(outcome.rows.iter().map(|row| format!("{row:?}")).collect()),
                },
                Err(error) => failed(&error),
            }
        }
        Task::Validate => {
            let Some(validator) = connector.live_validator() else {
                return nothing;
            };
            recorded(&validator.validate(cx, &request).await)
        }
        Task::Probe => {
            let Some(prober) = connector.prober() else {
                return nothing;
            };
            recorded(&prober.probe(cx).await)
        }
        // Listing is not on a trait: each client has its own call, so the
        // client is built as the registry builds it.
        Task::List => match platform {
            PlatformId::Sentinel => {
                match opentide_connectors::sentinel::Sentinel::new()
                    .list(cx)
                    .await
                {
                    Ok(Ok(items)) => listed(&items),
                    Ok(Err(error)) => failed(&error),
                    Err(error) => failed(&error),
                }
            }
            PlatformId::MicrosoftDefender => {
                match opentide_connectors::microsoft_defender::MicrosoftDefender::new()
                    .list_rules(cx)
                    .await
                {
                    Ok(items) => listed(&items),
                    Err(error) => failed(&error),
                }
            }
            PlatformId::SentinelOne | PlatformId::Crowdstrike => marked(platform, cx).await,
            PlatformId::Datadog
            | PlatformId::Graylog
            | PlatformId::Bitdefender
            | PlatformId::Harfanglab => counted(platform, cx).await,
            _ => recorded(
                &opentide_connectors::elastic::Elastic
                    .find_rules(cx, inputs.page, inputs.per_page)
                    .await,
            ),
        },
    }
}

/// Deploy's listing of the rules by opentide marker (#4233), the one paged
/// listing SentinelOne (its STAR rules) and CrowdStrike (its correlation
/// rules) make, as the ids it read.
async fn marked(platform: PlatformId, cx: TenantContext<'_>) -> Said {
    let listing = if platform == PlatformId::SentinelOne {
        opentide_connectors::sentinel_one::SentinelOne::default()
            .list_marked(cx)
            .await
            .map(|rules| rules.into_iter().map(|rule| rule.id).collect::<Vec<_>>())
    } else {
        match opentide_connectors::crowdstrike::Session::connect(cx).await {
            Ok(session) => session
                .list_marked()
                .await
                .map(|rules| rules.into_iter().map(|rule| rule.id).collect()),
            Err(error) => Err(error),
        }
    };
    match listing {
        Ok(ids) => {
            let ids: Vec<opentide_core::json::Json> = ids
                .into_iter()
                .map(opentide_core::json::Json::Str)
                .collect();
            listed(&ids)
        }
        Err(error) => failed(&error),
    }
}

/// Deploy's listings that end on the vendor's own count (`paging::Census`),
/// as the ids each read, in order.
async fn counted(platform: PlatformId, cx: TenantContext<'_>) -> Said {
    use opentide_connectors::{bitdefender, datadog, graylog, harfanglab};
    use opentide_core::json::Json;
    let ids: Vec<String> = match platform {
        PlatformId::Datadog => {
            let listing = match datadog::Datadog::new().session(cx) {
                Ok(session) => session.list_rules().await,
                Err(error) => Err(error),
            };
            match listing {
                Ok(rules) => rules.into_iter().map(|rule| rule.id).collect(),
                Err(error) => return failed(&format!("{error:?}")),
            }
        }
        PlatformId::Graylog => match graylog::listed_ids(&graylog::Client::new(cx)).await {
            Ok(ids) => ids,
            Err(error) => return failed(&error),
        },
        PlatformId::Bitdefender => {
            let client = bitdefender::Client::new(cx, bitdefender::pacer());
            match bitdefender::list_rules(&client).await {
                Ok(rules) => return listed(&rules),
                Err(error) => return failed(&format!("{error:?}")),
            }
        }
        _ => match harfanglab::yara::list_files(harfanglab::Client::new(cx)).await {
            Ok(files) => files.into_iter().filter_map(|file| file.id).collect(),
            Err(error) => return failed(&error),
        },
    };
    listed(&ids.into_iter().map(Json::Str).collect::<Vec<_>>())
}

/// A listing's items as a result.
fn listed(items: &[opentide_core::json::Json]) -> Said {
    let items: Vec<String> = items
        .iter()
        .map(opentide_core::json::Json::to_compact)
        .collect();
    Said {
        ok: true,
        text: items.join("\n"),
        listed: Some(items),
    }
}

/// What the connector is asked, drawn before it runs.
struct Inputs {
    rule_id: String,
    operation: Operation,
    body: Vec<u8>,
    query: String,
    language: String,
    limit: usize,
    page: i64,
    per_page: i64,
}

fn draw_inputs(u: &mut Unstructured<'_>, platform: PlatformId) -> arbitrary::Result<Inputs> {
    let requests = fake::texts("requests", platform.as_str());
    let body = if !requests.is_empty() && u.ratio(7, 8)? {
        let at = u.int_in_range(0..=requests.len() - 1)?;
        let text = requests.get(at).map(String::as_str).unwrap_or_default();
        // Half of the time as recorded: a deploy that is refused before it is
        // sent reaches nothing.
        if u.ratio(1, 2)? {
            text.as_bytes().to_vec()
        } else {
            fake::mutate(u, text)?
        }
    } else {
        b"{\"name\":\"r\",\"enabled\":true,\"query\":\"x\"}".to_vec()
    };
    let mut queries = fake::texts("queries", platform.as_str());
    queries.extend([String::new(), "🙂 ünï ' \" \\ \0".to_owned()]);
    let operation = *u.choose(&[
        Operation::Create,
        Operation::Update,
        Operation::Disable,
        Operation::Delete,
    ])?;
    // A delete sends no body to some platforms (Bitdefender's).
    let body = if operation == Operation::Delete && u.ratio(1, 2)? {
        Vec::new()
    } else {
        body
    };
    let numeric = ["41", "1900000000000000001", "7", "0", "-1"];
    Ok(Inputs {
        rule_id: if matches!(platform, PlatformId::SentinelOne | PlatformId::Sysdig)
            && u.ratio(3, 4)?
        {
            (*u.choose(&numeric)?).to_owned()
        } else {
            (*u.choose(RULE_IDS)?).to_owned()
        },
        operation,
        body,
        query: u.choose(&queries)?.clone(),
        language: (*u.choose(LANGUAGES)?).to_owned(),
        limit: *u.choose(&[0usize, 1, 2, 100, 10_000])?,
        page: *u.choose(&[-1i64, 0, 1, 2, i64::MAX])?,
        per_page: *u.choose(&[-1i64, 0, 1, 100, i64::MAX])?,
    })
}

/// The id numbers (`item-007` → 7) in a listing's items, in order.
fn ids_of(items: &[String]) -> Vec<usize> {
    items
        .iter()
        .filter_map(|item| {
            let at = item.find("item-")? + "item-".len();
            item.get(at..at + 3)?.parse().ok()
        })
        .collect()
}

/// No planted credential, in any form, is in *text* (an error, a result or a
/// log): `oracles::no_secret`, for every secret on every platform. The forms
/// are this target's own, not the connectors' `secret_forms`: a check that
/// took the masker's forms would share its gaps.
fn leaked(secrets: &[String], text: &str) {
    let planted: Vec<String> = secrets.iter().flat_map(|secret| forms(secret)).collect();
    let planted: Vec<&str> = planted.iter().map(String::as_str).collect();
    no_secret(&planted, text);
}

/// The `answers` target.
///
/// # Errors
/// The input is too short to draw a run from.
///
/// # Panics
/// When a check fails.
pub fn answers(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let platform = *u.choose(&deploying())?;
    let setup = setup_of(platform);
    let registry = builtin_with(&setup.env);
    let Some(connector) = registry.get(platform.as_str()) else {
        panic!("{platform}: not registered");
    };
    let task = draw_task(u, platform, connector)?;
    let (mode, paged) = draw_mode(u, platform, task)?;
    let mut inputs = draw_inputs(u, platform)?;
    if paged.is_some() {
        // Every item is wanted: the listing is checked whole.
        inputs.limit = 10_000;
    }
    // Honest pages are for a tenant that signs in.
    let sign_in = u.ratio(3, 4)? || paged.is_some();
    let sign_in_echo = u.ratio(1, 3)?;
    let tenant_setup: Object = toml::from_str(&setup.table)
        .unwrap_or_else(|error| panic!("{platform}: the fixture setup: {error}"));

    // The installed wire is the process's.
    crate::global::assert_alone();
    // The pacers outlive a run (a process-wide static each): left as they are,
    // one run's calls would make the next run wait on a clock that is not its
    // own, so the target would not be a function of its input alone.
    opentide_connectors::bitdefender::pacer().reset();
    opentide_connectors::exabeam::shared_pacer().reset();
    let wire = Wire::new(mode, sign_in, sign_in_echo);
    let _installed = transport::install(Arc::new(wire.clone()));
    let settings = settings_for(task, platform);
    let runtime = match tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
    {
        Ok(runtime) => runtime,
        Err(error) => panic!("no runtime: {error}"),
    };
    let cancel = CancellationToken::new();
    let logs = Capture::default();
    let (outcome, waited) = logs.during(|| {
        runtime.block_on(async {
            let started = tokio::time::Instant::now();
            let said = match connect(
                platform.as_str(),
                "fuzz-tenant",
                &tenant_setup,
                &setup.env,
                Resolve::Required,
                &settings,
                None,
            ) {
                Err(error) => failed(&error),
                Ok((tenant, http)) => {
                    let cx = TenantContext {
                        tenant: &tenant,
                        http: &http,
                        cancel: &cancel,
                    };
                    perform(&inputs, platform, task, cx, connector).await
                }
            };
            (said, started.elapsed())
        })
    });
    let seen = wire.seen();

    let allowed = allowed_wait(seen.requests);
    assert!(
        waited <= allowed,
        "virtual_wait: {platform} {task:?} waited {waited:?} on the paused clock for {} requests",
        seen.requests
    );
    leaked(&setup.secrets, &outcome.text);
    leaked(&setup.secrets, &logs.text());
    if let Some(paged) = paged {
        let hosts_ok = !seen.hosts.iter().any(|host| host == "elsewhere.invalid");
        assert!(
            hosts_ok,
            "{platform}: a request went to another host than the listing's"
        );
        let served: Vec<usize> = (0..paged.ids.len()).collect();
        let got = ids_of(outcome.listed.as_deref().unwrap_or_default());
        match paged.link {
            Link::Honest => {
                assert!(
                    outcome.ok,
                    "{platform}: honest pages ended in an error: {}",
                    outcome.text
                );
                assert_eq!(
                    got,
                    served,
                    "{platform}: a listing in {} pages came back with an item lost or doubled",
                    paged.ids.len().div_ceil(paged.size.max(1))
                );
            }
            Link::Back | Link::Foreign => assert!(
                served.starts_with(&got),
                "{platform}: a listing with a spoilt link came back with {got:?}"
            ),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_platform_has_a_setup_that_parses() {
        for platform in deploying() {
            let setup = setup_of(platform);
            let parsed: Result<Object, _> = toml::from_str(&setup.table);
            assert!(parsed.is_ok(), "{platform}: {:?}", parsed.err());
        }
    }

    /// The Rust files under *dir*, in its folders too.
    fn sources(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
        let mut found = Vec::new();
        for entry in std::fs::read_dir(dir).expect("a folder").flatten() {
            let path = entry.path();
            if path.is_dir() {
                found.extend(sources(&path));
            } else if path.extension().is_some_and(|ext| ext == "rs") {
                found.push(path);
            }
        }
        found
    }

    #[test]
    fn every_connector_that_follows_paging_rs_has_a_paged_mode() {
        // The connector files that read `paging.rs`, and the platform each
        // is. MISP is `opentide share`'s, not a platform of the fourteen.
        let paged: &[(&str, PlatformId)] = &[
            ("sentinel.rs", PlatformId::Sentinel),
            ("microsoft_defender.rs", PlatformId::MicrosoftDefender),
            ("datadog.rs", PlatformId::Datadog),
            ("carbon_black.rs", PlatformId::CarbonBlackCloud),
            ("sentinel_one.rs", PlatformId::SentinelOne),
            ("crowdstrike.rs", PlatformId::Crowdstrike),
            ("bitdefender.rs", PlatformId::Bitdefender),
            ("graylog.rs", PlatformId::Graylog),
            ("harfanglab/yara.rs", PlatformId::Harfanglab),
        ];
        let dir =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../opentide-connectors/src");
        let mut found = 0;
        for path in sources(&dir) {
            let name = path
                .strip_prefix(&dir)
                .expect("a file of the folder")
                .to_string_lossy()
                .replace('\\', "/");
            let uses = !matches!(name.as_str(), "paging.rs" | "misp.rs")
                && std::fs::read_to_string(&path).is_ok_and(|text| text.contains("paging::"));
            if !uses {
                continue;
            }
            found += 1;
            let platform = paged
                .iter()
                .find(|(file, _)| *file == name)
                .unwrap_or_else(|| panic!("{name} follows paging.rs and has no paged mode"))
                .1;
            assert!(
                [Task::List, Task::Query]
                    .into_iter()
                    .any(|task| paged_style(task, platform).is_some()),
                "{name}: no task of {platform} is served in pages"
            );
        }
        assert_eq!(
            found,
            paged.len(),
            "a connector in the list no longer reads paging.rs"
        );
    }

    #[test]
    fn a_secret_is_found_in_each_of_its_forms() {
        for form in forms(&secret("api_key")) {
            let result = std::panic::catch_unwind(|| {
                leaked(&[secret("api_key")], &format!("x {form} y"));
            });
            assert!(result.is_err(), "{form:?} was not found");
        }
    }

    #[test]
    fn ids_are_read_in_order() {
        let items = vec![
            r#"{"id":"item-002"}"#.to_owned(),
            r#"{"id":"item-010"}"#.to_owned(),
        ];
        assert_eq!(ids_of(&items), vec![2, 10]);
    }

    use super::super::values::seeded_inputs;
    use fake::Outcome;

    /// The answers of a script, as (status, body).
    fn answers_of(mode: &Mode) -> Vec<(u16, Vec<u8>)> {
        let Mode::Script(replies) = mode else {
            panic!("a script was drawn")
        };
        replies
            .iter()
            .filter_map(|reply| match &reply.outcome {
                Outcome::Answer { status, body, .. } => Some((*status, body.clone())),
                Outcome::Failure(_) => None,
            })
            .collect()
    }

    /// The first three answers are three recorded ones in a row, wrapping.
    fn in_a_row(pool: &[(u16, String)], got: &[(u16, Vec<u8>)]) -> bool {
        got.len() >= 3
            && (0..pool.len()).any(|start| {
                (0..3).all(|n| {
                    let (status, text) = &pool[(start + n) % pool.len()];
                    got[n] == (*status, text.clone().into_bytes())
                })
            })
    }

    #[test]
    fn a_planted_secret_is_named_by_its_key_and_carries_the_awkward_characters() {
        assert_eq!(secret("api_key"), "fz-api_key-a+b/c=d&e\"f\\g0123456789");
        assert_ne!(secret("api_key"), secret("token"));
    }

    #[test]
    fn a_secret_is_written_in_each_form_a_carrier_may_use() {
        assert_eq!(
            forms("a b+c/\"d\\"),
            [
                "a b+c/\"d\\",
                "a%20b%2Bc%2F%22d%5C",
                "a+b%2Bc%2F%22d%5C",
                "a b+c/\\\"d\\\\",
                "YSBiK2MvImRc",
                "YSBiK2MvImRc",
                "YXBwOmEgYitjLyJkXA==",
            ]
        );
    }

    #[test]
    fn the_adc_file_is_an_authorized_user_document_with_planted_credentials() {
        let path = adc();
        assert_eq!(adc(), path, "one file for the process");
        assert!(path.ends_with("adc.json"), "{path}");
        let document: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(path).expect("the file")).unwrap();
        assert_eq!(document["type"], "authorized_user");
        assert_eq!(document["client_secret"], secret("adc_client_secret"));
        assert_eq!(document["refresh_token"], secret("adc_refresh_token"));
        assert_eq!(document["token_uri"], "https://oauth.tenant.invalid/token");
    }

    #[test]
    fn only_google_secops_signs_in_with_the_adc_file() {
        for platform in deploying() {
            let setup = setup_of(platform);
            let named = setup.env.get("GOOGLE_APPLICATION_CREDENTIALS");
            let planted = setup.secrets.contains(&secret("adc_client_secret"));
            if platform == PlatformId::GoogleSecops {
                assert_eq!(named, Some(adc()));
                assert!(planted);
                assert!(setup.secrets.contains(&secret("adc_refresh_token")));
            } else {
                assert_eq!(named, None, "{platform}");
                assert!(!planted, "{platform}");
            }
            assert!(setup.secrets.contains(&fake::ACCESS_TOKEN.to_owned()));
        }
    }

    #[test]
    fn a_run_may_wait_a_hundred_and_thirty_seconds_for_each_request_and_one_more() {
        assert_eq!(allowed_wait(0), Duration::from_secs(130));
        assert_eq!(allowed_wait(1), Duration::from_secs(260));
        assert_eq!(allowed_wait(5), Duration::from_mins(13));
    }

    #[test]
    fn a_deploy_is_built_with_the_deploy_settings_of_its_platform() {
        let deploy = settings_for(Task::Deploy, PlatformId::Sentinel);
        assert_eq!(
            deploy,
            opentide_connectors::deploy_http_settings("sentinel")
        );
        let query = settings_for(Task::Query, PlatformId::Sentinel);
        assert_eq!(
            query,
            opentide_connectors::http_settings("sentinel", Duration::from_secs(30))
        );
        assert_ne!(deploy, query);
    }

    #[test]
    fn some_scripts_answer_with_the_recorded_answers_in_a_row() {
        let platform = PlatformId::Sentinel;
        let pool = fake::pool(platform.as_str());
        let (mut runs, mut rows) = (0, 0);
        for bytes in seeded_inputs() {
            let Ok((mode, None)) =
                draw_mode(&mut Unstructured::new(&bytes), platform, Task::Deploy)
            else {
                continue;
            };
            runs += 1;
            rows += usize::from(in_a_row(&pool, &answers_of(&mode)));
        }
        // Half the scripts are ordered, and each answer of one is recorded
        // seven times in eight and untouched two in three.
        assert!(
            rows * 100 > runs * 7 && rows * 100 < runs * 14,
            "{rows} of {runs}"
        );
    }

    #[test]
    fn a_deploy_body_is_a_recorded_request_or_its_mutation_or_the_stock_rule() {
        let stock = b"{\"name\":\"r\",\"enabled\":true,\"query\":\"x\"}".to_vec();
        let platform = PlatformId::Sentinel;
        let recorded = fake::texts("requests", platform.as_str());
        let (mut runs, mut exact, mut stock_rule, mut empty_kept, mut last) = (0, 0, 0, 0, 0);
        for bytes in seeded_inputs() {
            let Ok(inputs) = draw_inputs(&mut Unstructured::new(&bytes), platform) else {
                continue;
            };
            if inputs.operation == Operation::Delete {
                continue;
            }
            runs += 1;
            exact += usize::from(recorded.iter().any(|r| r.as_bytes() == inputs.body));
            stock_rule += usize::from(inputs.body == stock);
            last += usize::from(recorded.last().is_some_and(|r| r.as_bytes() == inputs.body));
            empty_kept += usize::from(inputs.body.is_empty());
        }
        // A mutation may cut a body to nothing, a request that is not there
        // (the one past the last) is nothing at all: it is rare.
        assert!(
            empty_kept * 100 < runs,
            "{empty_kept} of {runs} with no body"
        );
        // Seven in eight come from the recorded requests, half of those as they were.
        assert!(
            exact * 100 > runs * 30 && exact * 100 < runs * 50,
            "{exact} of {runs}"
        );
        assert!(last > 0, "the last recorded request is drawn");
        // The rest are the stock rule.
        assert!(
            stock_rule * 100 > runs * 8 && stock_rule * 100 < runs * 17,
            "{stock_rule} of {runs}"
        );
    }

    #[test]
    fn a_delete_is_sent_with_no_body_half_of_the_time_and_no_other_operation_is() {
        let (mut deletes, mut bodiless) = (0, 0);
        for bytes in seeded_inputs() {
            let Ok(inputs) = draw_inputs(&mut Unstructured::new(&bytes), PlatformId::Bitdefender)
            else {
                continue;
            };
            if inputs.operation == Operation::Delete {
                deletes += 1;
                bodiless += usize::from(inputs.body.is_empty());
            } else {
                assert!(!inputs.body.is_empty(), "{:?}", inputs.operation);
            }
        }
        assert!(bodiless * 100 > deletes * 40 && bodiless * 100 < deletes * 60);
    }

    #[test]
    fn a_numeric_rule_id_is_for_sentinelone_and_sysdig_three_times_in_four() {
        let numeric = ["41", "1900000000000000001", "7", "0", "-1"];
        let share = |platform| {
            let (mut runs, mut numbers) = (0, 0);
            for bytes in seeded_inputs().take(2000) {
                let Ok(inputs) = draw_inputs(&mut Unstructured::new(&bytes), platform) else {
                    continue;
                };
                runs += 1;
                numbers += usize::from(numeric.contains(&inputs.rule_id.as_str()));
            }
            (numbers, runs)
        };
        for platform in [PlatformId::SentinelOne, PlatformId::Sysdig] {
            let (numbers, runs) = share(platform);
            assert!(
                numbers * 100 > runs * 65 && numbers * 100 < runs * 85,
                "{platform}: {numbers} of {runs}"
            );
        }
        assert_eq!(share(PlatformId::Sentinel).0, 0);
        assert_eq!(share(PlatformId::Elastic).0, 0);
    }

    #[test]
    fn the_pages_and_limits_asked_for_include_the_negative_ones() {
        let (mut pages, mut per_pages) = (Vec::new(), Vec::new());
        for bytes in seeded_inputs().take(500) {
            let Ok(inputs) = draw_inputs(&mut Unstructured::new(&bytes), PlatformId::Elastic)
            else {
                continue;
            };
            pages.push(inputs.page);
            per_pages.push(inputs.per_page);
        }
        for (got, wanted) in [
            (&mut pages, [-1_i64, 0, 1, 2, i64::MAX]),
            (&mut per_pages, [-1, 0, 1, 100, i64::MAX]),
        ] {
            got.sort_unstable();
            got.dedup();
            let mut wanted = wanted.to_vec();
            wanted.sort_unstable();
            assert_eq!(*got, wanted);
        }
    }

    /// *paged* served to *platform*'s listing (`Task::List`): the ids it
    /// came back with, or the error's text.
    fn listed_over(platform: PlatformId, paged: Paged) -> Result<Vec<usize>, String> {
        let setup = setup_of(platform);
        let registry = builtin_with(&setup.env);
        let connector = registry.get(platform.as_str()).expect("registered");
        let tenant_setup: Object = toml::from_str(&setup.table).expect("setup");
        let _held = crate::global::hold("answers");
        let wire = Wire::new(Mode::Paged(paged), true, false);
        let _installed = transport::install(Arc::new(wire));
        let settings = settings_for(Task::List, platform);
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .start_paused(true)
            .build()
            .expect("runtime");
        let cancel = CancellationToken::new();
        let inputs = Inputs {
            rule_id: "r".to_owned(),
            operation: Operation::Create,
            body: Vec::new(),
            query: String::new(),
            language: String::new(),
            limit: 10_000,
            page: 0,
            per_page: 100,
        };
        let said = runtime.block_on(async {
            let (tenant, http) = connect(
                platform.as_str(),
                "fuzz-tenant",
                &tenant_setup,
                &setup.env,
                Resolve::Required,
                &settings,
                None,
            )
            .expect("connects");
            let cx = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            perform(&inputs, platform, Task::List, cx, connector).await
        });
        if said.ok {
            Ok(ids_of(said.listed.as_deref().unwrap_or_default()))
        } else {
            Err(said.text)
        }
    }

    /// The listing of SentinelOne's STAR rules by opentide marker, over
    /// honest cursor pages, comes back whole; a cursor that comes back ends it
    /// in an error.
    #[test]
    fn the_star_rules_listed_in_cursor_pages_come_back_whole() {
        let paged = |link| Paged {
            ids: (0..11).map(|n| format!("item-{n:03}")).collect(),
            size: 3,
            style: Style::StarCursor,
            link,
        };
        assert_eq!(
            listed_over(PlatformId::SentinelOne, paged(Link::Honest)),
            Ok((0..11).collect())
        );
        let looped = listed_over(PlatformId::SentinelOne, paged(Link::Back)).unwrap_err();
        assert!(looped.contains("repeated the cursor \"c1\""), "{looped}");
    }

    /// Deploy's listings that end on the vendor's own count come back whole
    /// over honest pages, at each size around a page's end.
    #[test]
    fn the_listings_that_end_on_a_total_come_back_whole() {
        for (platform, counts) in [
            (PlatformId::Datadog, [0, 99, 100, 101, 250]),
            (PlatformId::Graylog, [0, 99, 100, 101, 250]),
            (PlatformId::Bitdefender, [0, 2, 3, 4, 11]),
            (PlatformId::Harfanglab, [0, 2, 3, 4, 11]),
        ] {
            let style = paged_style(Task::List, platform).expect("a paged listing");
            for count in counts {
                let paged = Paged {
                    ids: (0..count).map(|n| format!("item-{n:03}")).collect(),
                    size: 3,
                    style,
                    link: Link::Honest,
                };
                assert_eq!(
                    listed_over(platform, paged),
                    Ok((0..count).collect()),
                    "{platform}: {count} rules"
                );
            }
        }
    }

    /// The listing of CrowdStrike's correlation rules by opentide marker, over
    /// Falcon's offset pages of 100 ids and their reads, comes back whole.
    #[test]
    fn the_correlation_rules_listed_in_offset_pages_come_back_whole() {
        for count in [0, 99, 100, 101, 250] {
            let paged = Paged {
                ids: (0..count).map(|n| format!("item-{n:03}")).collect(),
                size: 3,
                style: Style::FalconOffset,
                link: Link::Honest,
            };
            assert_eq!(
                listed_over(PlatformId::Crowdstrike, paged),
                Ok((0..count).collect()),
                "{count} rules"
            );
        }
    }

    #[test]
    fn runs_end_well_and_a_run_that_pages_signs_in() {
        let _held = crate::global::hold("answers");
        let mut ran = 0;
        let mut read = 0;
        for bytes in seeded_inputs().take(600) {
            let mut u = Unstructured::new(&bytes);
            if answers(&mut u).is_ok() {
                ran += 1;
                read += bytes.len() - u.len();
            }
        }
        assert!(ran > 300, "{ran} runs of 600");
        assert!(read > ran * 30, "{read} bytes in {ran} runs");
    }
}

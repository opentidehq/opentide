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
//!   Datadog's cursor, Carbon Black Cloud's offsets); with a link back to the
//!   first page or to another host, a prefix of that or an error, and no
//!   request to the other host.

use std::collections::VecDeque;
use std::fmt::{Debug, Display};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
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
use crate::known;
use crate::oracles::no_secret;

/// The longest a run may wait on the paused clock for each request it makes:
/// a rate limit's wait is capped at 120 s (`Retry-After`), and every retry is
/// a request, so a wait that no request accounts for is an unbounded one.
const WAIT_PER_REQUEST: Duration = Duration::from_secs(130);

/// One run at a time: the installed wire is the process's.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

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
/// header's `app:`).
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
        PlatformId::GoogleSecops => &[],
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
        PlatformId::Harfanglab => "url = \"https://hl.invalid/\"\nsource_id = \"src-0001\"\n",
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
        let paged = Paged {
            ids: (0..u.int_in_range(0..=25usize)?)
                .map(|n| format!("item-{n:03}"))
                .collect(),
            size: u.int_in_range(1..=7usize)?,
            style,
            link: if links {
                *u.choose(&[Link::Honest, Link::Honest, Link::Back, Link::Foreign])?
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
        PlatformId::Sentinel | PlatformId::MicrosoftDefender | PlatformId::Elastic
    ) {
        tasks.push(Task::List);
    }
    if tasks.is_empty() {
        return Err(arbitrary::Error::IncorrectFormat);
    }
    Ok(*u.choose(&tasks)?)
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
            _ => recorded(
                &opentide_connectors::elastic::Elastic
                    .find_rules(cx, inputs.page, inputs.per_page)
                    .await,
            ),
        },
    }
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

/// Whether a leak of *secret* on *platform* is one fixed by #2808 (class
/// `no_secret_<platform>`): Datadog's two key headers, and Google SecOps'
/// Application Default Credentials in a token endpoint's echoed form.
fn awaiting_2808(platform: PlatformId, secret: &str) -> bool {
    match platform {
        PlatformId::Datadog => secret.starts_with("fz-api_key") || secret.starts_with("fz-app_key"),
        PlatformId::GoogleSecops => secret.starts_with("fz-adc_"),
        _ => false,
    }
}

/// No planted credential, in any form, is in *text* (an error, a result or a
/// log): `oracles::no_secret`. A hit on a secret `awaiting_2808` fails as
/// `no_secret_<platform>` through [`known::fail`], so a tolerant run goes on
/// past it; every other secret, and every other platform, fails strictly as
/// `no_secret`.
fn leaked(platform: PlatformId, secrets: &[String], text: &str) {
    let mut planted: Vec<String> = Vec::new();
    for (index, secret) in secrets.iter().enumerate() {
        let hit = forms(secret)
            .into_iter()
            .find(|form| text.contains(form.as_str()));
        if let Some(form) = hit
            && awaiting_2808(platform, secret)
        {
            known::fail(
                &format!("no_secret_{platform}"),
                &format!(
                    "{platform}: planted secret {index} ({} bytes of its form) is in the output",
                    form.len()
                ),
            );
            continue;
        }
        planted.extend(forms(secret));
    }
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
    let platform = *u.choose(&PlatformId::ALL)?;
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

    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner);
    // The pacers outlive a run (a process-wide static each): left as they are,
    // one run's calls would make the next run wait on a clock that is not its
    // own, so the target would not be a function of its input alone.
    opentide_connectors::bitdefender::pacer().reset();
    opentide_connectors::exabeam::shared_pacer().reset();
    let wire = Wire::new(mode, sign_in, sign_in_echo);
    let _installed = transport::install(Arc::new(wire.clone()));
    let settings = match task {
        Task::Deploy => opentide_connectors::deploy_http_settings(platform.as_str()),
        _ => opentide_connectors::http_settings(platform.as_str(), Duration::from_secs(30)),
    };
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

    let allowed =
        WAIT_PER_REQUEST.saturating_mul(u32::try_from(seen.requests + 1).unwrap_or(u32::MAX));
    assert!(
        waited <= allowed,
        "virtual_wait: {platform} {task:?} waited {waited:?} on the paused clock for {} requests",
        seen.requests
    );
    leaked(platform, &setup.secrets, &outcome.text);
    leaked(platform, &setup.secrets, &logs.text());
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
        for platform in PlatformId::ALL {
            let setup = setup_of(platform);
            let parsed: Result<Object, _> = toml::from_str(&setup.table);
            assert!(parsed.is_ok(), "{platform}: {:?}", parsed.err());
        }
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
        ];
        let dir =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../opentide-connectors/src");
        let mut found = 0;
        for entry in std::fs::read_dir(&dir)
            .expect("the connectors' sources")
            .flatten()
        {
            let name = entry.file_name().to_string_lossy().into_owned();
            let uses = entry.path().extension().is_some_and(|ext| ext == "rs")
                && !matches!(name.as_str(), "paging.rs" | "misp.rs")
                && std::fs::read_to_string(entry.path())
                    .is_ok_and(|text| text.contains("paging::"));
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
                leaked(
                    PlatformId::Sysdig,
                    &[secret("api_key")],
                    &format!("x {form} y"),
                );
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
}

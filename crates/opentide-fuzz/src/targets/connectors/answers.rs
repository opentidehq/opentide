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
//!   a panic of the wire's);
//! - no credential planted in the tenant's setup is in an error, whether the
//!   tenant echoes the request back or not;
//! - a listing served in honest pages comes back whole: each item once, in
//!   order (and with a link back to the first page or to another host, a
//!   prefix of that or an error, and no request to the other host).

use std::collections::VecDeque;
use std::fmt::Debug;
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

use super::fake::{self, Link, Mode, Paged, Wire};
use crate::known;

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

/// The planted credential for *key*.
fn secret(key: &str) -> String {
    format!("fuzz-{key}-0123456789abcdef")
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
        head.push_str(&format!("{key} = \"{}\"\n", secret(key)));
    }
    table.insert_str(0, &head);
    let mut secrets: Vec<String> = keys.iter().map(|key| secret(key)).collect();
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

/// A tenant's answers to one run: a script, or honest pages.
fn draw_mode(
    u: &mut Unstructured<'_>,
    platform: PlatformId,
    task: Task,
) -> arbitrary::Result<(Mode, Option<Paged>)> {
    let paged = match (task, platform) {
        (Task::List, PlatformId::Sentinel) => Some(("value", "nextLink")),
        (Task::List, PlatformId::MicrosoftDefender) => Some(("value", "@odata.nextLink")),
        _ => None,
    };
    if let Some(keys) = paged
        && u.ratio(3, 4)?
    {
        let paged = Paged {
            ids: (0..u.int_in_range(0..=25usize)?)
                .map(|n| format!("item-{n:03}"))
                .collect(),
            size: u.int_in_range(1..=7usize)?,
            keys,
            link: *u.choose(&[Link::Honest, Link::Honest, Link::Back, Link::Foreign])?,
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

/// What the connector said, as text, and the items a listing returned.
struct Said {
    /// An error's `Display` and `Debug`, empty on a success.
    error: String,
    /// The listing's items' compact JSON.
    listed: Option<Vec<String>>,
}

fn said<T, E: Debug + std::fmt::Display>(result: &Result<T, E>) -> String {
    match result {
        Ok(_) => String::new(),
        Err(error) => {
            let shown = error.to_string();
            assert!(!shown.is_empty(), "an error with no message: {error:?}");
            format!("{shown}\n{error:?}")
        }
    }
}

#[expect(clippy::too_many_lines, reason = "one match over the tasks")]
async fn perform(
    u_inputs: &Inputs,
    platform: PlatformId,
    task: Task,
    cx: TenantContext<'_>,
    connector: &dyn opentide_connectors::Platform,
) -> Said {
    let window = TimeWindow::check(jiff::Timestamp::from_second(1_800_000_000).unwrap_or_default());
    match task {
        Task::Deploy => {
            let Some(deployer) = connector.deployer() else {
                return Said {
                    error: String::new(),
                    listed: None,
                };
            };
            let state = match deployer.begin(cx).await {
                Ok(state) => state,
                Err(error) => {
                    return Said {
                        error: format!("{error}\n{error:?}"),
                        listed: None,
                    };
                }
            };
            let request = DeployRequest::new(
                u_inputs.rule_id.clone(),
                u_inputs.operation,
                u_inputs.body.clone(),
            )
            .with_state(state);
            let result = deployer.deploy(cx, &request).await;
            Said {
                error: said(&result),
                listed: None,
            }
        }
        Task::Query | Task::Validate => {
            let mut request =
                QueryRequest::new(u_inputs.query.clone(), u_inputs.language.clone(), window);
            request.limit = u_inputs.limit;
            request.timeout = Duration::from_secs(30);
            if task_is_query(task) {
                if let Some(runner) = connector.query_runner() {
                    let result = runner.run(cx, &request).await;
                    return Said {
                        error: said(&result),
                        listed: None,
                    };
                }
            } else if let Some(validator) = connector.live_validator() {
                let result = validator.validate(cx, &request).await;
                return Said {
                    error: said(&result),
                    listed: None,
                };
            }
            Said {
                error: String::new(),
                listed: None,
            }
        }
        Task::Probe => {
            let Some(prober) = connector.prober() else {
                return Said {
                    error: String::new(),
                    listed: None,
                };
            };
            let result = prober.probe(cx).await;
            Said {
                error: said(&result),
                listed: None,
            }
        }
        Task::List => match platform {
            PlatformId::Sentinel => {
                let result = opentide_connectors::sentinel::Sentinel::new()
                    .list(cx)
                    .await;
                match result {
                    Ok(Ok(items)) => Said {
                        error: String::new(),
                        listed: Some(items.iter().map(|item| item.to_compact()).collect()),
                    },
                    Ok(Err(error)) => Said {
                        error: format!("{error}\n{error:?}"),
                        listed: None,
                    },
                    Err(error) => Said {
                        error: format!("{error}\n{error:?}"),
                        listed: None,
                    },
                }
            }
            PlatformId::MicrosoftDefender => {
                let result = opentide_connectors::microsoft_defender::MicrosoftDefender::new()
                    .list_rules(cx)
                    .await;
                match result {
                    Ok(items) => Said {
                        error: String::new(),
                        listed: Some(items.iter().map(|item| item.to_compact()).collect()),
                    },
                    Err(error) => Said {
                        error: format!("{error}\n{error:?}"),
                        listed: None,
                    },
                }
            }
            _ => {
                let result = opentide_connectors::elastic::Elastic
                    .find_rules(cx, u_inputs.page, u_inputs.per_page)
                    .await;
                Said {
                    error: said(&result),
                    listed: None,
                }
            }
        },
    }
}

fn task_is_query(task: Task) -> bool {
    matches!(task, Task::Query)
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

/// No planted credential is in *error*. Datadog's two keys are the one known
/// leak (#2793, class `no_secret`): they fail through [`known::fail`], so a
/// tolerant run goes on past them. Any other leak, and any other platform's,
/// fails strictly as `no_secret_other`, so a second leak is not hidden.
fn leaked(platform: PlatformId, planted: &[&str], error: &str) {
    for (index, secret) in planted.iter().enumerate() {
        if secret.len() < 4 {
            continue;
        }
        let Some(at) = error.find(secret) else {
            continue;
        };
        if platform == PlatformId::Datadog {
            known::fail(
                "no_secret",
                &format!(
                    "no_secret: {platform}: planted secret {index} ({} bytes) is in an error at byte {at}",
                    secret.len()
                ),
            );
        } else {
            panic!(
                "no_secret_other: {platform}: planted secret {index} ({} bytes) is in an error at byte {at}",
                secret.len()
            );
        }
    }
}

/// The `answers` target.
///
/// # Errors
/// The input is too short to draw a run from.
///
/// # Panics
/// When an oracle fails.
pub fn answers(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let platform = *u.choose(&PlatformId::ALL)?;
    let setup = setup_of(platform);
    let registry = builtin_with(&setup.env);
    let Some(connector) = registry.get(platform.as_str()) else {
        panic!("{platform}: not registered");
    };
    let task = draw_task(u, platform, connector)?;
    let (mode, paged) = draw_mode(u, platform, task)?;
    let inputs = draw_inputs(u, platform)?;
    let sign_in = u.ratio(3, 4)?;
    let tenant_setup: Object = toml::from_str(&setup.table)
        .unwrap_or_else(|error| panic!("{platform}: the fixture setup: {error}"));

    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner);
    let wire = Wire::new(mode, sign_in);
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
    let outcome = runtime.block_on(async {
        match connect(
            platform.as_str(),
            "fuzz-tenant",
            &tenant_setup,
            &setup.env,
            Resolve::Required,
            &settings,
            None,
        ) {
            Err(error) => Said {
                error: format!("{error}\n{error:?}"),
                listed: None,
            },
            Ok((tenant, http)) => {
                let cx = TenantContext {
                    tenant: &tenant,
                    http: &http,
                    cancel: &cancel,
                };
                perform(&inputs, platform, task, cx, connector).await
            }
        }
    });
    let seen = wire.seen();

    let planted: Vec<&str> = setup.secrets.iter().map(String::as_str).collect();
    leaked(platform, &planted, &outcome.error);
    if let Some(paged) = paged {
        let hosts_ok = !seen.hosts.iter().any(|host| host == "elsewhere.invalid");
        assert!(
            hosts_ok,
            "{platform}: a request went to another host than the listing's"
        );
        if let Some(items) = &outcome.listed {
            let got = ids_of(items);
            let served: Vec<usize> = (0..paged.ids.len()).collect();
            match paged.link {
                Link::Honest => assert_eq!(
                    got,
                    served,
                    "{platform}: a listing in {} pages came back with an item lost or doubled",
                    paged.ids.len().div_ceil(paged.size.max(1))
                ),
                Link::Back | Link::Foreign => assert!(
                    served.starts_with(&got),
                    "{platform}: a listing with a spoilt link came back with {got:?}"
                ),
            }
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
    fn ids_are_read_in_order() {
        let items = vec![
            r#"{"id":"item-002"}"#.to_owned(),
            r#"{"id":"item-010"}"#.to_owned(),
        ];
        assert_eq!(ids_of(&items), vec![2, 10]);
    }
}

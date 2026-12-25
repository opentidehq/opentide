//! `opentide generate extract defender|elastic` (UC-4.4b, #834): the rules
//! of a tenant pulled through
//! the connectors and written as opentide rule files under `Imported/`.
//!
//! The conversion of a listed rule to the rule document is the connectors'
//! (`opentide_connectors::extract`, #1954): Defender's from Graph's beta
//! custom detection shape (microsoft-defender-1.0); Elastic's from Kibana's
//! export. Both write the document with serde-saphyr's emitter
//! (`rule_yaml`): keys in the importer's order, formatted as serde-saphyr
//! formats YAML (#834). The run is one checklist step,
//! `import from <platform>`, counting the YAML files it wrote under the
//! repository.

mod sentinel;

pub use sentinel::{sentinel, sentinel_with};

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use opentide_compile::json::{Json as CJson, Object};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::extract::defender;
use opentide_connectors::extract::elastic;
use opentide_connectors::extract::plan;
use opentide_connectors::paging::{MAX_PAGES, Pages, Seen};
use opentide_connectors::{Environment, HttpClient, Tenant};
use opentide_schema::platforms::PlatformKey;
use tokio_util::sync::CancellationToken;

use super::query::{Configured, http_settings};
use super::result::Status;
use super::{Report, open, placement};
use crate::env::Env;
use crate::json::Json;
use crate::render::progress::{Step, StepStatus, plural};

/// Where an extraction runs.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory: `Imported/` is made there.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
}

/// A run's result before it is a report: the importer's keys, or the
/// message it failed with.
type Outcome = Result<Object, String>;

/// The run's refusal when a configuration file does not parse: `config_parse`
/// with its place and diagnostic (#1659), as every command that reads the
/// configuration reports it, not the importer's `command_failed`.
pub(crate) fn config_refusal(platform: &str, cx: &Context<'_>) -> Option<Report> {
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let command = format!("generate extract {platform}");
    match super::open_for(&command, options) {
        Ok(workspace) => {
            let typed = opentide_compile::config::Config::for_platform(
                &workspace.configuration().resolved,
                platform,
            );
            crate::app::release(workspace);
            typed
                .err()
                .map(|error| super::config_invalid(&command, &error))
        }
        Err(refused) => Some(*refused),
    }
}

/// The tenants of `platform`, in file order, and the repository root.
fn configured(cx: &Context<'_>, platform: &str) -> Result<(Vec<Configured>, PathBuf), String> {
    let (shown, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = open(options)?;
    let config = opentide_compile::config::Config::for_platform(
        &workspace.configuration().resolved,
        platform,
    )
    .map_err(|error| error.to_string())?;
    let tenants = opentide_compile::plan::tenants(&config, &PlatformKey::new(platform))
        .iter()
        .map(|tenant| Configured {
            name: tenant.name.clone(),
            setup: tenant.setup.as_object().cloned().unwrap_or_default(),
        })
        .collect();
    let root = PathBuf::from(shown);
    let root = if root.is_absolute() {
        root
    } else {
        cx.cwd.join(root)
    };
    Ok((tenants, root))
}

/// A tenant ready for its connector, or the message it fails with.
fn tenant(
    platform: &str,
    configured: &Configured,
    timeout: Duration,
    environment: &Environment,
    proxy: Option<&str>,
) -> Result<(Tenant, HttpClient), String> {
    let mut settings = http_settings(platform, timeout);
    settings.timeout = timeout;
    opentide_connectors::connect(
        platform,
        &configured.name,
        &configured.setup,
        environment,
        Resolve::Counting,
        &settings,
        proxy,
    )
    .map_err(|error| error.to_string())
}

/// Runs `work` on the process's runtime (`sync_call`).
fn block_on<T: Send>(work: impl std::future::Future<Output = T> + Send) -> Result<T, String> {
    opentide_connectors::runtime::sync_call(|| opentide_connectors::runtime::block_on(work))
        .map_err(|_| "the import stopped unexpectedly".to_owned())?
        .map_err(|error| error.to_string())
}

/// `Imported/<file>` under the working directory, written as `write_text`
/// writes it (the platform's line ends), whole or not at all.
fn write_text(path: &Path, text: &str) -> Result<(), String> {
    let text = if cfg!(windows) {
        text.replace('\n', "\r\n")
    } else {
        text.to_owned()
    };
    opentide_workspace::fs::write_atomically(path, text.as_bytes())
        .map_err(|error| format!("{}: {error}", path.display()))
}

/// The run as a report: one checklist step, then `Imported 3 rules from
/// defender · 1 skipped`, or the failure.
fn report(platform: &str, started: Instant, written: usize, outcome: Outcome) -> Report {
    let command = format!("generate extract {platform}");
    let mut step = Step::new(&format!("import from {platform}"));
    step.unit = "rule".into();
    step.seconds = started.elapsed().as_secs_f64();
    match outcome {
        Err(message) => {
            step.status = StepStatus::Failed;
            let mut report = Report::error(&command, message);
            report.steps = vec![step];
            report
        }
        Ok(keys) => {
            step.status = StepStatus::Ok;
            step.count = Some(written);
            let mut data = Object::from([("import".to_owned(), Json::str(platform))]);
            data.extend(keys);
            let count = match data.get("extracted_count") {
                Some(Json::Int(count)) => usize::try_from(*count).unwrap_or(written),
                _ => written,
            };
            let skipped = match data.get("skipped") {
                Some(Json::Array(items)) => items.len(),
                _ => 0,
            };
            let mut message = format!("Imported {} from {platform}", plural(count, "rule", None));
            if skipped > 0 {
                message.push_str(&format!(" · {skipped} skipped"));
            }
            let status = match data.get("status") {
                Some(Json::Str(status)) => status.clone(),
                _ => "completed".to_owned(),
            };
            data.shift_remove("status");
            let mut report = Report::completed(&command, data);
            report.outcome.message = message;
            report.outcome.status = Status::from_text(&status);
            report.outcome.summary = Object::from([
                ("imported".into(), Json::from(count)),
                ("skipped".into(), Json::from(skipped)),
            ]);
            report.steps = vec![step];
            report
        }
    }
}

/// Whether `path` is under `root`.
fn under(path: &Path, root: &Path) -> bool {
    let resolve = |path: &Path| {
        soft_canonicalize::soft_canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
    };
    resolve(path).starts_with(resolve(root))
}

// ---------------------------------------------------------------- Defender

const DEFENDER: &str = defender::PLATFORM;

/// How long a request that lists a Microsoft tenant's rules (Sentinel's
/// analytics rules, Defender's custom detections) may take.
const MICROSOFT_LIST_TIMEOUT: Duration = Duration::from_secs(60);

/// `opentide generate extract defender`: every custom detection of the
/// configured tenants, as rule files under `Imported/`.
pub fn defender(cx: &Context<'_>) -> Report {
    if let Some(refused) = config_refusal(DEFENDER, cx) {
        return refused;
    }
    let started = Instant::now();
    let mut written = 0;
    let outcome = defender_run(cx, &mut written);
    report("defender", started, written, outcome)
}

fn defender_run(cx: &Context<'_>, written_count: &mut usize) -> Outcome {
    let (tenants, root) = configured(cx, DEFENDER)?;
    super::query::log_unset(&tenants, cx.env, "an extract");
    if tenants.is_empty() {
        tracing::error!(
            detail =
                "You must first have Microsoft Defender tenants configured to initiate the import",
            advice = "run 'opentide setup platforms --microsoft-defender'",
            critical = true,
            "defender_tenants_not_configured"
        );
        return Err("No Microsoft Defender tenants are configured".into());
    }
    let environment = Environment::from_pairs(cx.env.iter());
    let destination = cx.cwd.join("Imported");
    std::fs::create_dir_all(&destination)
        .map_err(|error| format!("{}: {error}", destination.display()))?;
    let connector = opentide_connectors::microsoft_defender::MicrosoftDefender::new();
    let mut listed: Vec<(String, Vec<(String, CJson)>)> = Vec::new();
    let mut skipped = Skipped::new("defender_import_rule_skipped");
    for configured in &tenants {
        let (tenant, http) = tenant(
            DEFENDER,
            configured,
            MICROSOFT_LIST_TIMEOUT,
            &environment,
            cx.proxy,
        )?;
        let rules = block_on(async {
            let cancel = CancellationToken::new();
            let context = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            connector.list_rules(context).await
        })?
        .map_err(|error| match error {
            opentide_connectors::microsoft_defender::DefenderError::Authentication { .. } => {
                tracing::error!(
                    detail = format!("Cannot authenticate against {}", configured.name).as_str(),
                    critical = true,
                    "fatal_error"
                );
                format!(
                    "cannot authenticate against Microsoft Defender tenant '{}' with its configuration",
                    configured.name
                )
            }
            opentide_connectors::microsoft_defender::DefenderError::Refused { message, .. } => {
                message
            }
            opentide_connectors::microsoft_defender::DefenderError::Connector(error) => {
                error.to_string()
            }
        })?;
        // Rules grouped under their id across tenants; one without an id is
        // skipped as it is met.
        let skips = plan::defender_group(&configured.name, rules, &mut listed);
        carry_out(skips, &mut skipped, &destination, &root, written_count)?;
    }
    let plan = plan::defender(&listed);
    carry_out(plan.items, &mut skipped, &destination, &root, written_count)?;
    Ok(skipped.into_keys())
}

/// What an import does ([`plan::Item`]), in order: each rule left out logged
/// and listed, each warning logged, each file written under *destination*
/// (counted in *written_count* when it is under the repository *root*). A file
/// that cannot be written ends the run. The number of files written.
fn carry_out(
    items: Vec<plan::Item>,
    skipped: &mut Skipped,
    destination: &Path,
    root: &Path,
    written_count: &mut usize,
) -> Result<usize, String> {
    let mut files = 0;
    for item in items {
        match item {
            plan::Item::Skipped { name, reason } => skipped.push(&name, &reason),
            plan::Item::Warning {
                event,
                rule,
                uuid,
                detail,
            } => tracing::warn!(
                rule = rule.as_str(),
                uuid = uuid.as_str(),
                detail = detail.as_str(),
                "{event}"
            ),
            plan::Item::File { stem, text } => {
                std::fs::create_dir_all(destination)
                    .map_err(|error| format!("{}: {error}", destination.display()))?;
                let path = destination.join(format!("{stem}.yaml"));
                write_text(&path, &text)?;
                files += 1;
                if under(&path, root) {
                    *written_count += 1;
                }
            }
            _ => {}
        }
    }
    Ok(files)
}

/// The rules an import left out, each logged as it is skipped and listed
/// under `skipped` in the result, with the reason.
pub(crate) struct Skipped {
    event: &'static str,
    rules: Vec<Json>,
}

impl Skipped {
    pub(crate) fn new(event: &'static str) -> Self {
        Self {
            event,
            rules: Vec::new(),
        }
    }

    /// Logs and lists the rule `name`, left out for `reason`.
    pub(crate) fn push(&mut self, name: &str, reason: &str) {
        tracing::warn!(rule = name, reason = reason, "{}", self.event);
        self.rules.push(Json::object([
            ("name", Json::str(name)),
            ("reason", Json::str(reason)),
        ]));
    }

    /// The result's keys: `skipped`, when a rule was.
    /// The rules left out, as the result lists them.
    pub(crate) fn into_rules(self) -> Vec<Json> {
        self.rules
    }

    pub(crate) fn into_keys(self) -> Object {
        if self.rules.is_empty() {
            Object::new()
        } else {
            Object::from([("skipped".to_owned(), Json::Array(self.rules))])
        }
    }
}

// ----------------------------------------------------------------- Elastic

const ELASTIC: &str = elastic::PLATFORM;

/// How long a request of an Elastic extract (the rules of a Kibana space)
/// may take.
const ELASTIC_TIMEOUT: Duration = Duration::from_secs(30);

/// `opentide generate extract elastic`.
pub fn elastic(cx: &Context<'_>, space: &str, include_prebuilt: bool) -> Report {
    if let Some(refused) = config_refusal(ELASTIC, cx) {
        return refused;
    }
    let started = Instant::now();
    let mut written = 0;
    let outcome = elastic_run(cx, space, include_prebuilt, &mut written);
    report(ELASTIC, started, written, outcome)
}

fn elastic_run(
    cx: &Context<'_>,
    space: &str,
    include_prebuilt: bool,
    written_count: &mut usize,
) -> Outcome {
    let (tenants, root) = configured(cx, ELASTIC)?;
    super::query::log_unset(&tenants, cx.env, "an extract");
    if tenants.is_empty() {
        return Err(
            "No tenants configured for Elastic in .opentide/configurations/platforms/elastic.toml"
                .into(),
        );
    }
    let configured = tenants
        .iter()
        .find(|tenant| {
            tenant
                .setup
                .get("space")
                .map_or_else(|| "default".to_owned(), CJson::to_text)
                == space
        })
        .ok_or_else(|| format!("No Elastic tenant is configured for Kibana space '{space}'"))?;
    let environment = Environment::from_pairs(cx.env.iter());
    let (tenant, http) = tenant(ELASTIC, configured, ELASTIC_TIMEOUT, &environment, cx.proxy)?;
    let destination = cx.cwd.join("Imported");
    std::fs::create_dir_all(&destination)
        .map_err(|error| format!("{}: {error}", destination.display()))?;
    let destination = soft_canonicalize::soft_canonicalize(&destination).unwrap_or(destination);
    let connector = opentide_connectors::elastic::Elastic;
    let per_page: i64 = 100;
    let mut total = 0usize;
    let mut written = plan::Names::default();
    let mut skipped = Skipped::new("elastic_import_rule_skipped");
    // The rules already planned, by Kibana id: a server that ignores `page`
    // answers the first page again, which would write each rule again under
    // a suffixed name, page after page.
    let mut seen = Seen::new();
    // At most `MAX_PAGES` pages, fixed before the first request
    // (`paging::Pages`, proved).
    let mut pages = Pages::new(MAX_PAGES);
    loop {
        if !pages.take() {
            return Err(format!(
                "Kibana still had rules after {MAX_PAGES} pages; the import is stopped there"
            ));
        }
        let page = i64::try_from(pages.page()).unwrap_or(i64::MAX);
        let answer = block_on(async {
            let cancel = CancellationToken::new();
            let context = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            connector.find_rules(context, page, per_page).await
        })?
        .map_err(|error| error.to_string())?;
        let rules = match answer.get("data") {
            Some(CJson::Array(rules)) => rules.clone(),
            _ => Vec::new(),
        };
        if rules.is_empty() {
            break;
        }
        let full = rules.len() >= usize::try_from(per_page).unwrap_or(100);
        // A rule without an id cannot be told from another: it is kept. A
        // rule whose id was seen is not planned twice (`paging::Seen`).
        let mut fresh: Vec<CJson> = Vec::with_capacity(rules.len());
        for rule in rules {
            let first = match rule.get("id").and_then(CJson::as_str) {
                None => true,
                Some(id) => {
                    let first;
                    (seen, first) = seen.first_time(id.to_owned());
                    first
                }
            };
            if first {
                fresh.push(rule);
            }
        }
        if fresh.is_empty() {
            break;
        }
        let plan = plan::elastic_page(&fresh, include_prebuilt, &mut written);
        total += carry_out(plan.items, &mut skipped, &destination, &root, written_count)?;
        if let Some(failure) = plan.failed {
            return Err(failure);
        }
        if !full {
            break;
        }
    }
    Ok(Object::from([
        ("status".into(), Json::str("success")),
        ("tenant".into(), Json::str(&configured.name)),
        ("space".into(), Json::str(space)),
        ("extracted_count".into(), Json::from(total)),
        ("skipped".into(), Json::Array(skipped.into_rules())),
        (
            "destination".into(),
            Json::str(destination.to_string_lossy()),
        ),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The importer's own `status` (`success`, no `Status` names it) is
    /// printed as it came and is not a failure (#1949).
    #[test]
    fn an_importers_own_status_is_kept_and_does_not_fail() {
        let keys = Object::from([
            ("status".to_owned(), Json::str("success")),
            ("extracted_count".to_owned(), Json::Int(2)),
        ]);
        let report = report("elastic", Instant::now(), 2, Ok(keys));
        assert_eq!(report.outcome.status, Status::Other("success".to_owned()));
        assert!(report.outcome.ok());
        assert_eq!(
            report.outcome.document(0).get("status"),
            Some(&Json::str("success"))
        );
        assert_eq!(
            report.outcome.exit_code,
            super::super::result::ExitCode::Success
        );
    }

    /// A Kibana that ignores `page` answers its first page (a full one) to
    /// every request, five times, then fails: the import stops at the
    /// repeat, with each rule written once (#2598).
    #[test]
    fn an_elastic_import_stops_at_a_page_it_has_seen() {
        use wiremock::matchers::path_regex;
        use wiremock::{Mock, MockServer, ResponseTemplate};

        let rules: Vec<serde_json::Value> = (0..100)
            .map(|number| {
                serde_json::json!({
                    "id": format!("saved-object-{number}"),
                    "rule_id": format!("00000000-0000-4000-8000-{number:012}"),
                    "name": format!("Rule {number}"),
                    "description": "d", "severity": "low", "type": "query",
                    "language": "kuery", "query": "x", "risk_score": 21,
                })
            })
            .collect();
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(MockServer::start());
        runtime.block_on(async {
            Mock::given(path_regex("/rules/_find$"))
                .respond_with(ResponseTemplate::new(200).set_body_json(
                    serde_json::json!({"page": 1, "perPage": 100, "total": 100, "data": rules}),
                ))
                .up_to_n_times(5)
                .mount(&server)
                .await;
            Mock::given(path_regex("/rules/_find$"))
                .respond_with(ResponseTemplate::new(500))
                .mount(&server)
                .await;
        });
        let scratch = tempfile::tempdir().unwrap();
        let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
        let platforms = ws.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("elastic.toml"),
            format!(
                "[platform]\nenabled = true\nname = \"Elastic Security\"\n\n[[tenants]]\n\
                 name = \"soc\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = false\n\
                 url = \"{0}\"\nelasticsearch_url = \"{0}\"\napi_key = \"$ELASTIC_API_KEY\"\n\
                 space = \"soc\"\n",
                server.uri()
            ),
        )
        .unwrap();
        let home = scratch.path().join("home");
        let env = Env::from_pairs([
            ("ELASTIC_API_KEY", "stand-in-key"),
            ("NO_PROXY", "*"),
            ("HOME", home.to_str().unwrap()),
        ]);
        let report = elastic(
            &Context {
                repo: Some(ws.to_str().unwrap()),
                env: &env,
                cwd: &ws,
                proxy: None,
            },
            "soc",
            false,
        );
        let document = report.outcome.document(0);
        assert!(report.outcome.ok(), "{document:?}");
        assert_eq!(document.get("extracted_count"), Some(&Json::Int(100)));
        let files = std::fs::read_dir(ws.join("Imported")).unwrap().count();
        assert_eq!(files, 100);
        let asked = runtime.block_on(server.received_requests()).unwrap().len();
        assert_eq!(asked, 2);
    }

    /// `count` rules as Kibana lists them, without a saved-object id.
    fn rules_without_ids(count: usize) -> Vec<serde_json::Value> {
        (0..count)
            .map(|number| {
                serde_json::json!({
                    "rule_id": format!("00000000-0000-4000-8000-{number:012}"),
                    "name": format!("Rule {number}"),
                    "description": "d", "severity": "low", "type": "query",
                    "language": "kuery", "query": "x", "risk_score": 21,
                })
            })
            .collect()
    }

    /// Imports space `soc` of a Kibana that answers `pages` in order, into the
    /// workspace itself (`--repo .`): the report, the files written and the
    /// pages asked.
    fn imported(pages: &[serde_json::Value]) -> (Report, usize, usize) {
        use wiremock::matchers::{path_regex, query_param};
        use wiremock::{Mock, MockServer, ResponseTemplate};

        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(MockServer::start());
        runtime.block_on(async {
            for (index, page) in pages.iter().enumerate() {
                Mock::given(path_regex("/rules/_find$"))
                    .and(query_param("page", (index + 1).to_string()))
                    .respond_with(ResponseTemplate::new(200).set_body_json(page))
                    .mount(&server)
                    .await;
            }
        });
        let scratch = tempfile::tempdir().unwrap();
        let ws = std::fs::canonicalize(scratch.path()).unwrap().join("ws");
        let platforms = ws.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("elastic.toml"),
            format!(
                "[platform]\nenabled = true\nname = \"Elastic Security\"\n\n[[tenants]]\n\
                 name = \"soc\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = false\n\
                 url = \"{0}\"\nelasticsearch_url = \"{0}\"\napi_key = \"$ELASTIC_API_KEY\"\n\
                 space = \"soc\"\n",
                server.uri()
            ),
        )
        .unwrap();
        let home = scratch.path().join("home");
        let env = Env::from_pairs([
            ("ELASTIC_API_KEY", "stand-in-key"),
            ("NO_PROXY", "*"),
            ("HOME", home.to_str().unwrap()),
        ]);
        let report = elastic(
            &Context {
                repo: Some("."),
                env: &env,
                cwd: &ws,
                proxy: None,
            },
            "soc",
            false,
        );
        let files = std::fs::read_dir(ws.join("Imported")).unwrap().count();
        let asked = runtime.block_on(server.received_requests()).unwrap().len();
        (report, files, asked)
    }

    /// A full page is followed by the next one; an empty page, or an answer
    /// with no list of rules, ends the import. A rule without an id cannot be
    /// told from another, so each is imported.
    #[test]
    fn an_elastic_import_reads_pages_until_one_holds_no_rule() {
        let full = serde_json::json!({ "data": rules_without_ids(100) });
        for (pages, rules, asked) in [
            (vec![full, serde_json::json!({ "data": [] })], 100, 2),
            (vec![serde_json::json!({ "total": 0 })], 0, 1),
        ] {
            let (report, files, requests) = imported(&pages);
            assert!(report.outcome.ok(), "{}", report.outcome.message);
            assert_eq!((files, requests), (rules, asked));
            assert_eq!(report.steps[0].count, Some(rules));
            assert_eq!(
                report.outcome.message,
                format!("Imported {rules} rules from elastic")
            );
        }
    }
}

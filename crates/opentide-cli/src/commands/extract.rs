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
use opentide_connectors::extract::defender::{self, Addressed};
use opentide_connectors::extract::elastic;
use opentide_connectors::extract::{need_text, rule_yaml, unwritable_reason};
use opentide_connectors::{Environment, HttpClient, Tenant};
use opentide_schema::platforms::PlatformKey;
use tokio_util::sync::CancellationToken;

use super::query::{Configured, http_settings};
use super::result::Status;
use super::template::fill;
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
    match super::open_for(&format!("generate extract {platform}"), options) {
        Ok(workspace) => {
            crate::app::release(workspace);
            None
        }
        Err(refused) => Some(*refused),
    }
}

/// The tenants of `platform`, in file order, and the repository root.
fn configured(cx: &Context<'_>, platform: &str) -> Result<(Vec<Configured>, PathBuf), String> {
    let (shown, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = open(options)?;
    let config = CJson::from_node(&workspace.configuration().resolved.tree);
    let tenants = opentide_compile::plan::tenants(&config, &PlatformKey::new(platform))
        .into_iter()
        .map(|tenant| Configured {
            name: opentide_compile::deploy::tenant_name(tenant).to_owned(),
            setup: tenant
                .get("setup")
                .and_then(CJson::as_object)
                .cloned()
                .unwrap_or_default(),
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
    let tenant = Tenant::from_setup(
        platform,
        &configured.name,
        &configured.setup,
        environment,
        Resolve::Counting,
        &settings,
    )
    .map_err(|error| error.to_string())?;
    let http = HttpClient::new(&tenant.label, &tenant.http, environment, proxy)
        .map_err(|error| error.to_string())?;
    Ok((tenant, http))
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

/// `text` as a JSON string.
fn json_string(text: &str) -> String {
    serde_json::to_string(text).unwrap_or_default()
}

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

#[expect(clippy::too_many_lines, reason = "kept whole; split when next touched")]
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
        for rule in rules {
            let shown = rule
                .get("displayName")
                .and_then(CJson::as_str)
                .unwrap_or_default()
                .to_owned();
            let id = match need_text(&rule, "id", "id") {
                Ok(id) => id.trim().to_owned(),
                Err(error) => {
                    skipped.push(&shown, &error.to_string());
                    continue;
                }
            };
            match listed.iter_mut().find(|(seen, _)| *seen == id) {
                Some((_, copies)) => copies.push((configured.name.clone(), rule)),
                None => listed.push((id, vec![(configured.name.clone(), rule)])),
            }
        }
    }
    let resolved: Vec<(String, Addressed)> = listed
        .iter()
        .map(|(id, _)| defender::rule_uuid(id))
        .collect();
    let (kept, left_out) = defender::one_per_uuid(&resolved);
    let shown_of = |index: usize| -> &str {
        let (id, copies) = &listed[index];
        copies[0]
            .1
            .get("displayName")
            .and_then(CJson::as_str)
            .unwrap_or(id)
    };
    for (out, kept_in_place) in left_out {
        let (id, kept_id) = (&listed[out].0, &listed[kept_in_place].0);
        skipped.push(
            shown_of(out),
            &format!(
                "rule {id} names the same uuid as rule {kept_id}, which the file holds: it \
                 is most likely the copy an earlier opentide release left; delete it in the \
                 portal, or rename both its name and its alert title"
            ),
        );
    }
    let mut written: Vec<String> = Vec::new();
    for index in kept {
        let (id, copies) = &listed[index];
        let names: Vec<String> = copies.iter().map(|(name, _)| name.clone()).collect();
        let first = &copies[0].1;
        let shown = shown_of(index);
        let (uuid, addressed) = resolved[index].clone();
        if copies[1..]
            .iter()
            .any(|(_, rule)| defender::content(rule) != defender::content(first))
        {
            tracing::warn!(
                rule = shown,
                uuid = uuid.as_str(),
                detail = format!(
                    "Imported from {}; the copies in {} differ",
                    names[0],
                    names[1..].join(", ")
                )
                .as_str(),
                "defender_import_tenants_differ"
            );
        }
        // Deploy addresses a Defender rule by `opentide-<uuid>` (#1886):
        // any other id deploys as a new rule, and Graph refuses its create
        // while the original holds the display name, even disabled.
        let unaddressed = match addressed {
            Addressed::Yes => None,
            Addressed::BareUuid => Some(format!(
                "the tenant's rule id {id} is not the id deploy addresses a rule by \
                 (opentide-<uuid>): deploying the file creates opentide-{uuid}; first \
                 delete the original in the portal, or rename both its name and its \
                 alert title"
            )),
            Addressed::Derived => Some(format!(
                "the tenant's rule id {id} is not a UUID, so deploy cannot address it: \
                 the file was given the UUID {uuid}, and deploying it creates a new rule; \
                 first delete the original in the portal, or rename both its name and \
                 its alert title"
            )),
        };
        if let Some(detail) = unaddressed {
            tracing::warn!(
                rule = shown,
                uuid = uuid.as_str(),
                detail = detail.as_str(),
                "defender_import_new_uuid"
            );
        }
        let (mut filename, body) = match defender::render(first, &uuid, &names) {
            Ok(rendered) => rendered,
            Err(error) => {
                skipped.push(shown, &format!("rule {id}: {error}"));
                continue;
            }
        };
        if written.contains(&filename.to_lowercase()) {
            let short: String = uuid.chars().take(8).collect();
            filename = format!("{filename} {short}");
        }
        written.push(filename.to_lowercase());
        let path = destination.join(format!("{filename}.yaml"));
        write_text(&path, &body)?;
        if under(&path, &root) {
            *written_count += 1;
        }
    }
    Ok(skipped.into_keys())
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

#[expect(clippy::too_many_lines, reason = "kept whole; split when next touched")]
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
    let mut page: i64 = 1;
    let mut total = 0usize;
    let mut written: Vec<String> = Vec::new();
    let mut skipped: Vec<Json> = Vec::new();
    loop {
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
        for rule in &rules {
            if elastic::is_prebuilt(rule) && !include_prebuilt {
                continue;
            }
            let document = elastic::document(rule, true);
            let text = rule_yaml(&document)?;
            let name = document.get("name").map(CJson::to_text).unwrap_or_default();
            if let Some(reason) =
                unwritable_reason(&document, &text, ELASTIC, "platform::elastic::1.0")
            {
                tracing::warn!(
                    rule = name.as_str(),
                    reason = reason.as_str(),
                    "elastic_import_rule_skipped"
                );
                skipped.push(Json::object([
                    ("name", Json::str(&name)),
                    ("reason", Json::str(reason)),
                ]));
                continue;
            }
            let mut stem = elastic::filename(&name);
            if written.contains(&stem.to_lowercase()) {
                let uuid = document
                    .get("metadata")
                    .and_then(|metadata| metadata.get("uuid"))
                    .map(CJson::to_text)
                    .unwrap_or_default();
                let short: String = uuid.chars().take(8).collect();
                stem = format!("{stem} {short}");
            }
            written.push(stem.to_lowercase());
            let path = destination.join(format!("{stem}.yaml"));
            write_text(&path, &text)?;
            if under(&path, &root) {
                *written_count += 1;
            }
            total += 1;
        }
        if rules.len() < usize::try_from(per_page).unwrap_or(100) {
            break;
        }
        page += 1;
    }
    Ok(Object::from([
        ("status".into(), Json::str("success")),
        ("tenant".into(), Json::str(&configured.name)),
        ("space".into(), Json::str(space)),
        ("extracted_count".into(), Json::from(total)),
        ("skipped".into(), Json::Array(skipped)),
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
}

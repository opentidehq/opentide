//! The findings of configuration files.
//!
//! Client files are partial overrides, so a file is merged onto the layers
//! before it (the bundled file by default) and the model's required keys
//! apply to that merge, never to the file alone. The checks a model cannot
//! state (a status name, an asset name, the file name) run beside it and
//! return the same records.

use super::errors::{code_of, describe_error, model_errors};
use super::exclusions;
use super::lint;
use super::merge::merge_layers;
use super::models::{
    BitdefenderConfiguration, CarbonBlackCloudConfiguration, CrowdstrikeConfiguration,
    DatadogConfiguration, DeploymentConfiguration, DocumentationConfiguration,
    ElasticConfiguration, ExabeamConfiguration, GoogleSecopsConfiguration, GraylogConfiguration,
    HarfangLabConfiguration, MicrosoftDefenderConfiguration, PLATFORMS, PathsConfiguration,
    PlatformConfiguration, SentinelConfiguration, SentinelOneConfiguration, SplunkConfiguration,
    SysdigConfiguration, VisibilityConfig,
};
use super::sharing::{SharingIssue, merge_sharing_documents};
use super::{
    Finding, Severity, backtest, bundled, codes, models::TLP_ORDER, modifiers, repr, toml,
};
use crate::from_node::{Context, FromNode};
use crate::platforms::PlatformId;
use crate::tree::{Builder, Node, NodeRef, Value};
use opentide_core::json::Json;

/// The name stem of `platforms/sysdig-falco.toml`, where 1.3.0 kept the
/// Falco macros and lists of the Sysdig tenants: they are the `[[macros]]`
/// and `[[lists]]` of `platforms/sysdig.toml` now (#3560), and the file is
/// refused while it stands, never read (`sysdig_falco_file_moved`).
pub const MOVED_FALCO_FILE_STEM: &str = "sysdig-falco";

/// The key of `platforms/sysdig-falco.toml` ([`MOVED_FALCO_FILE_STEM`]).
pub const MOVED_FALCO_FILE_KEY: &str = "platforms/sysdig-falco.toml";

/// What `sysdig_falco_file_moved` says of `platforms/sysdig-falco.toml`.
pub const MOVED_FALCO_FILE_MESSAGE: &str = "`platforms/sysdig-falco.toml` is no longer read: move its `[[macros]]` and `[[lists]]` into `platforms/sysdig.toml`, then delete it";

/// The top-level keys of `platforms/sysdig.toml` that hold the Falco macros
/// and lists of its tenants (#3560). Their own reader
/// (`opentide_workspace::sysdig_falco`) reports what is wrong in them, under
/// the `sysdig_falco_*` codes, so the model's findings there are left out.
pub const SYSDIG_FALCO_KEYS: [&str; 2] = ["macros", "lists"];

/// Whether a model finding of the file `key` at `field_path` belongs to
/// another reader: a platform file's `[[modifiers]]` ([`modifier_issues`]),
/// and the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`
/// ([`SYSDIG_FALCO_KEYS`]).
fn read_elsewhere(key: &str, field_path: &[String]) -> bool {
    let Some(first) = field_path.first() else {
        return false;
    };
    (key.starts_with("platforms/") && first == "modifiers")
        || (key == "platforms/sysdig.toml" && SYSDIG_FALCO_KEYS.contains(&first.as_str()))
        || (key == "platforms/splunk.toml" && first == SPLUNK_MACROS_KEY)
}

/// The top-level key of `platforms/splunk.toml` that holds the search macros
/// of its tenants (splunk-macros-1.0, #3554). Its own reader
/// (`opentide_workspace::splunk_macros`) reports what is wrong in it, under
/// the `splunk_macro_*` codes, so the model's findings there are left out.
pub const SPLUNK_MACROS_KEY: &str = "macros";

/// Router key of a platform file opentide has no dedicated model for.
pub const GENERIC_PLATFORM_FILE: &str = "platforms/*.toml";

/// The configuration files with a model of their own, by file name.
pub const FILE_MODELS: [&str; 7] = [
    "paths.toml",
    "deployment.toml",
    "visibility.toml",
    "documentation.toml",
    "sharing.toml",
    "backtest.toml",
    "exclusions.toml",
];

/// The files the resolver leaves out of the merged tree because each is
/// layered by its own reader: `sharing.toml` merges block by block
/// ([`super::sharing`]), `backtest.toml` and `exclusions.toml` merge their
/// arrays by name and whole ([`super::backtest`], [`super::exclusions`]).
pub const READ_BY_OWN_LAYERING: [&str; 3] = ["sharing.toml", "backtest.toml", exclusions::FILE];

/// Entries of a configuration folder opentide does not read, and what
/// replaces each.
pub const RETIRED_CONFIGURATIONS: [(&str, &str); 3] = [
    (
        "global.toml",
        "workspace paths and artifact names are set in paths.toml",
    ),
    (
        "schema.toml",
        "template defaults are not configurable, and vocabularies are not extended locally",
    ),
    (
        "systems",
        "platform files live in platforms/<platform>.toml",
    ),
];

/// Bundled files opentide reads that have no model here.
const UNMODELLED_FILES: [&str; 2] = ["resources.toml", "organisation.toml"];

const RESPONDERS: &str = "responders";

/// Whether a file name ends in `.toml`, case-sensitively
/// (`Deployment.TOML` is not a configuration file).
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a configuration file's suffix is `.toml` exactly, as the resolver reads it"
)]
pub(crate) fn is_toml(name: &str) -> bool {
    name.ends_with(".toml")
}

/// The parts of a path, `/` or `\` separated: a leading `/` is a part, empty
/// and `.` segments are dropped.
fn parts(path: &str) -> Vec<String> {
    let path = path.replace('\\', "/");
    let mut out = Vec::new();
    if path.starts_with('/') {
        out.push("/".to_owned());
    }
    out.extend(
        path.split('/')
            .filter(|part| !part.is_empty() && *part != ".")
            .map(str::to_owned),
    );
    out
}

fn stem(name: &str) -> &str {
    match name.rsplit_once('.') {
        Some(("", _)) | None => name,
        Some((stem, _)) => stem,
    }
}

/// The router key of a configuration file path, or `None` when it is not
/// one. `path` may be absolute or relative to
/// `.opentide/configurations/`; only the file name, and the `platforms`
/// folder for a platform file, are read.
// unproved(pending #5282)
pub fn file_key(path: &str) -> Option<String> {
    let parts = parts(path);
    let name = parts.last()?;
    if !is_toml(name) {
        return None;
    }
    let count = parts.len();
    if parts[..count - 1]
        .iter()
        .enumerate()
        .any(|(position, part)| part == ".opentide" && parts[position + 1] == "schemas")
    {
        return None;
    }
    if count >= 2 && parts[count - 2] == "sharing" {
        return None;
    }
    if count >= 2 && parts[count - 2] == "platforms" {
        let identifier = name.strip_suffix(".toml").unwrap_or(name);
        if identifier == MOVED_FALCO_FILE_STEM {
            return Some(MOVED_FALCO_FILE_KEY.to_owned());
        }
        if PLATFORMS.contains(&identifier) {
            return Some(format!("platforms/{identifier}.toml"));
        }
        return Some(GENERIC_PLATFORM_FILE.to_owned());
    }
    // `lint.toml` is checked by its own reader, without a model.
    (FILE_MODELS.contains(&name.as_str()) || name == "lint.toml").then(|| name.clone())
}

/// The retired entry `parts` is, or sits in, with what replaces it.
fn retired_entry(parts: &[String]) -> Option<(String, &'static str)> {
    let count = parts.len();
    let last = parts.last()?;
    if let Some((_, replacement)) = RETIRED_CONFIGURATIONS.iter().find(|(name, _)| name == last) {
        return Some((last.clone(), replacement));
    }
    if count >= 2
        && let Some((folder, replacement)) = RETIRED_CONFIGURATIONS
            .iter()
            .find(|(name, _)| *name == parts[count - 2])
        && is_toml(last)
        && (count == 2 || parts[count - 3] == "configurations")
    {
        return Some((format!("{folder}/"), replacement));
    }
    None
}

/// What a check reads besides the file itself (`configuration_file_issues`'
/// keyword arguments).
#[derive(Debug, Clone, Default)]
pub struct Layers<'a> {
    /// The layers before the file; `None` for the bundled file of the same
    /// name.
    pub earlier: Option<Vec<Node<'a>>>,
    /// The layers after it (the parent instance's file).
    pub later: Vec<Node<'a>>,
    /// The merged `deployment.toml` statuses `sharing.toml` `rule_statuses`
    /// must name; `None` for the bundled ones.
    pub status_names: Option<Vec<String>>,
    /// `configurations/sharing/` exists beside the file.
    pub sharing_directory: bool,
    /// Skip the required-key checks: a layer checked without the layers it
    /// overrides.
    pub partial: bool,
    /// Today (UTC) for `backtest.toml`'s date checks
    /// (`backtest_exception_too_long`, `backtest_exception_expired`); `None`
    /// reads the clock, once, here at the edge ([`backtest::today_utc`]).
    pub today: Option<jiff::civil::Date>,
    /// The tenants and statuses the conditions of `lint.toml` may name.
    pub lint_names: lint::Names,
}

fn finding(
    code: &str,
    severity: Severity,
    path: Vec<String>,
    message: String,
    file: &str,
) -> Finding {
    Finding::new(code, severity, path, message, Some(file))
}

/// The status names of a `deployment.toml` document.
pub fn status_names(deployment: Node<'_>) -> Vec<String> {
    let Some(Value::Seq(statuses)) = deployment.get("statuses").map(Node::value) else {
        return Vec::new();
    };
    let mut names: Vec<String> = Vec::new();
    for entry in statuses {
        if let Some(Value::Str(name)) = entry.get("name").map(Node::value)
            && !names.iter().any(|known| known == name)
        {
            names.push(name.to_string());
        }
    }
    names
}

/// The statuses of the bundled `deployment.toml`.
pub fn bundled_status_names() -> Vec<String> {
    status_names((bundled::layer("deployment.toml")).node())
}

/// The one finding of 1.3.0's file of the Sysdig tenants' Falco macros and
/// lists, `platforms/sysdig-falco.toml`, whatever it holds, for it is never
/// read (#3560): `sysdig_falco_file_moved`. `None` for any other path.
fn moved_falco_file(path: &str) -> Option<Vec<Finding>> {
    (file_key(path).as_deref() == Some(MOVED_FALCO_FILE_KEY)).then(|| {
        vec![finding(
            opentide_core::codes::SYSDIG_FALCO_FILE_MOVED,
            Severity::Error,
            Vec::new(),
            MOVED_FALCO_FILE_MESSAGE.to_owned(),
            path,
        )]
    })
}

/// The findings of a configuration text.
// unproved(pending #5282)
pub fn text_issues(path: &str, text: &str, layers: &Layers<'_>) -> Vec<Finding> {
    if let Some(moved) = moved_falco_file(path) {
        return moved;
    }
    match toml::parse(text) {
        Ok(document) => file_issues(path, document.node(), layers),
        Err(error) => vec![finding(
            // These files' own codes for a file that is not TOML
            // (`specs/backtest.md` and `specs/linting.md`, Validation).
            if file_key(path).as_deref() == Some("lint.toml") {
                codes::LINT_INVALID_VALUE
            } else if file_key(path).as_deref() == Some("backtest.toml") {
                codes::BACKTEST_INVALID_VALUE
            } else if file_key(path).as_deref() == Some(exclusions::FILE) {
                opentide_core::codes::EXCLUSION_INVALID
            } else {
                codes::CONFIG_PARSE
            },
            Severity::Error,
            Vec::new(),
            if error.too_deep {
                error.message
            } else {
                format!("Not valid TOML: {}.", error.message.trim_end_matches('.'))
            },
            path,
        )],
    }
}

/// The findings of a parsed configuration file.
// unproved(pending #5282)
pub fn file_issues(path: &str, document: Node<'_>, layers: &Layers<'_>) -> Vec<Finding> {
    let parts = parts(path);
    let count = parts.len();
    if count >= 3 && parts[count - 2] == "sharing" && parts[count - 3] == "configurations" {
        return vec![sharing_directory(path)];
    }
    if let Some((name, replacement)) = retired_entry(&parts) {
        return vec![finding(
            codes::RETIRED_CONFIGURATION_FILE,
            Severity::Error,
            Vec::new(),
            format!("{name} is not read by opentide: {replacement}."),
            path,
        )];
    }
    let name = parts.last().map_or("", String::as_str);
    let mut key = file_key(path);
    if key
        .as_deref()
        .is_some_and(|key| key.starts_with("platforms/"))
    {
        key = file_key(&format!("platforms/{}.toml", stem(name)));
    }
    if let Some(moved) = moved_falco_file(path) {
        return moved;
    }
    let Some(key) = key else {
        let message = if UNMODELLED_FILES.contains(&name) {
            format!("{name} has no configuration model; it is not checked.")
        } else {
            format!("{name} is not a configuration file opentide reads.")
        };
        return vec![finding(
            codes::NOT_A_CONFIGURATION_FILE,
            Severity::Warning,
            Vec::new(),
            message,
            path,
        )];
    };
    if key == "lint.toml" {
        return lint_issues(path, document, &layers.lint_names);
    }
    let bundled_layer;
    let earlier: Vec<Node<'_>> = match &layers.earlier {
        Some(earlier) => earlier.clone(),
        None => {
            bundled_layer = bundled::layer(&key);
            vec![bundled_layer.node()]
        }
    };
    let mut all: Vec<Node<'_>> = earlier.clone();
    all.push(document);
    all.extend(layers.later.iter().copied());

    if key == "sharing.toml" {
        let names = layers
            .status_names
            .clone()
            .unwrap_or_else(bundled_status_names);
        return sharing_issues(
            &all,
            &names,
            &TLP_ORDER.map(str::to_owned),
            layers.sharing_directory,
            layers.partial,
            Some(earlier.len()),
            Some(path),
        );
    }
    if key == "backtest.toml" {
        return backtest_issues(
            &all,
            earlier.len(),
            path,
            layers.today.unwrap_or_else(backtest::today_utc),
        );
    }
    if key == exclusions::FILE {
        return exclusions::findings(&all, earlier.len(), path);
    }
    let merged = match merge_layers(all) {
        Ok(merged) => merged,
        Err(error) => {
            return vec![finding(
                codes::SCHEMA_VALIDATION,
                Severity::Error,
                Vec::new(),
                format!("The configuration layers could not be merged: {error}."),
                path,
            )];
        }
    };
    merged_findings(path, name, &key, merged.node(), layers)
}

/// The findings of the merged configuration file `merged` (the file's `key`
/// and its `name`): the model's, and a platform file's `[[modifiers]]`.
fn merged_findings(
    path: &str,
    name: &str,
    key: &str,
    merged: Node<'_>,
    layers: &Layers<'_>,
) -> Vec<Finding> {
    let platform_file = key.starts_with("platforms/");
    let mut issues = Vec::new();
    for issue in validate(key, merged) {
        if layers.partial && issue.code == codes::MISSING_FIELD {
            continue;
        }
        // `[[modifiers]]` are read by their own reader, below: one finding
        // per fault, under the modifier codes, whatever the model says; so
        // are `sysdig.toml`'s `[[macros]]` and `[[lists]]`, under the
        // `sysdig_falco_*` codes ([`read_elsewhere`]).
        if read_elsewhere(key, &issue.field_path) {
            continue;
        }
        issues.push(Finding {
            file_path: Some(path.to_owned()),
            ..issue
        });
    }
    if platform_file {
        issues.extend(tenant_name_issues(merged).into_iter().map(|issue| Finding {
            file_path: Some(path.to_owned()),
            ..issue
        }));
        let statuses = layers
            .status_names
            .clone()
            .unwrap_or_else(bundled_status_names);
        issues.extend(
            modifier_issues(stem(name), merged, &statuses)
                .into_iter()
                .map(|issue| Finding {
                    file_path: Some(path.to_owned()),
                    ..issue
                }),
        );
    }
    issues
}

/// The faults of a platform's `[[tenants]]` names, given in file order
/// (`None` for a table whose name is no text): the table's position, the code
/// and the message. A name takes no white space at either end, since what
/// opentide records of a tenant is kept under the trimmed name, and names one
/// tenant only, since a run reaches the first table of a name.
pub fn tenant_name_faults<'a>(
    names: impl IntoIterator<Item = Option<&'a str>>,
) -> Vec<(usize, &'static str, String)> {
    let mut taken = std::collections::HashSet::new();
    let mut faults = Vec::new();
    for (position, name) in names.into_iter().enumerate() {
        let Some(name) = name else {
            continue;
        };
        let trimmed = name.trim();
        if trimmed != name {
            faults.push((
                position,
                codes::TENANT_NAME_PADDED,
                format!(
                    "tenant name {} has white space at the start or the end: remove it here, and in the rules' `tenants` lists and the `[[modifiers]]` that name it",
                    repr::quote(name)
                ),
            ));
        }
        if !taken.insert(trimmed) {
            faults.push((
                position,
                codes::TENANT_DUPLICATE_NAME,
                format!(
                    "two [[tenants]] are named {}: give each tenant its own name",
                    repr::quote(trimmed)
                ),
            ));
        }
    }
    faults
}

/// [`tenant_name_faults`] of the merged platform file `merged`, each at its
/// table's `name`.
fn tenant_name_issues(merged: Node<'_>) -> Vec<Finding> {
    let Some(tenants) = merged.get("tenants").and_then(Node::items) else {
        return Vec::new();
    };
    let names = tenants
        .iter()
        .map(|tenant| tenant.get("name").and_then(Node::as_str));
    tenant_name_faults(names)
        .into_iter()
        .map(|(position, code, message)| {
            Finding::new(
                code,
                Severity::Error,
                vec![
                    "tenants".to_owned(),
                    position.to_string(),
                    "name".to_owned(),
                ],
                message,
                None,
            )
        })
        .collect()
}

/// The findings of the `[[modifiers]]` of the merged platform file
/// `merged` of platform `id`, whose `status` conditions must name one of
/// `statuses` and whose `tenants` conditions one of the file's tenants
/// ([`modifiers::read`]).
pub fn modifier_issues(id: &str, merged: Node<'_>, statuses: &[String]) -> Vec<Finding> {
    let Some(value) = merged.get("modifiers") else {
        return Vec::new();
    };
    let tenants: Vec<String> = merged
        .get("tenants")
        .and_then(Node::items)
        .map(|tenants| {
            tenants
                .iter()
                .filter_map(|tenant| tenant.get("name")?.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    let (_, findings) = modifiers::read(
        &Json::from_node(value),
        modifiers::Scope {
            platform: PlatformId::parse(id),
            statuses: (!statuses.is_empty()).then_some(statuses),
            tenants: Some(&tenants),
        },
    );
    findings
}

/// The model of router key `key` over `merged`: its findings (no file), the
/// responders' made warnings, then the cross checks when the model holds.
fn validate(key: &str, merged: Node<'_>) -> Vec<Finding> {
    let (errors, cross) = match key {
        "deployment.toml" => {
            let (errors, model) = convert::<DeploymentConfiguration>(merged);
            let model = model.or_else(|| {
                convert::<DeploymentConfiguration>(without(merged, RESPONDERS).node()).1
            });
            (errors, model.map(|model| deployment_cross_issues(&model)))
        }
        "visibility.toml" => {
            let (errors, model) = convert::<VisibilityConfig>(merged);
            (errors, model.map(|model| visibility_cross_issues(&model)))
        }
        "paths.toml" => (convert::<PathsConfiguration>(merged).0, None),
        "documentation.toml" => (convert::<DocumentationConfiguration>(merged).0, None),
        "platforms/sentinel.toml" => (convert::<SentinelConfiguration>(merged).0, None),
        "platforms/splunk.toml" => (convert::<SplunkConfiguration>(merged).0, None),
        "platforms/carbon_black_cloud.toml" => {
            (convert::<CarbonBlackCloudConfiguration>(merged).0, None)
        }
        "platforms/sentinel_one.toml" => (convert::<SentinelOneConfiguration>(merged).0, None),
        "platforms/microsoft_defender.toml" => {
            (convert::<MicrosoftDefenderConfiguration>(merged).0, None)
        }
        "platforms/crowdstrike.toml" => (convert::<CrowdstrikeConfiguration>(merged).0, None),
        "platforms/harfanglab.toml" => {
            let (errors, model) = convert::<HarfangLabConfiguration>(merged);
            (errors, model.map(|model| harfanglab_cross_issues(&model)))
        }
        "platforms/elastic.toml" => (convert::<ElasticConfiguration>(merged).0, None),
        "platforms/sysdig.toml" => (convert::<SysdigConfiguration>(merged).0, None),
        "platforms/bitdefender.toml" => (convert::<BitdefenderConfiguration>(merged).0, None),
        "platforms/exabeam.toml" => (convert::<ExabeamConfiguration>(merged).0, None),
        "platforms/google_secops.toml" => (convert::<GoogleSecopsConfiguration>(merged).0, None),
        "platforms/graylog.toml" => (convert::<GraylogConfiguration>(merged).0, None),
        "platforms/datadog.toml" => (convert::<DatadogConfiguration>(merged).0, None),
        _ => (convert::<PlatformConfiguration>(merged).0, None),
    };
    let mut issues: Vec<Finding> = errors
        .into_iter()
        .map(|error| {
            let tolerated = key == "deployment.toml" && is_a_responders(&error.path);
            let message = native_jobs_message(key, &error.path)
                .unwrap_or_else(|| describe_error(error.kind, &error.message));
            Finding::new(
                backtest_code(&error.path, code_of(error.kind)),
                if tolerated {
                    Severity::Warning
                } else {
                    Severity::Error
                },
                error.path,
                message,
                None,
            )
        })
        .collect();
    issues.extend(cross.into_iter().flatten());
    issues
}

/// Whether the key at `path` of `deployment.toml` is in a `[[responders]]` entry:
/// a fault there is a warning, and stops no run.
pub fn is_a_responders(path: &[String]) -> bool {
    matches!(path, [table, index, ..] if table == RESPONDERS
        && !index.is_empty()
        && index.chars().all(|ch| ch.is_ascii_digit()))
}

/// The code of a finding inside a tenant's `[tenants.backtest]` (specifications
/// `backtest` 1.0, "Validation"): a key the table does not take is
/// `backtest_unknown_key`, any other fault (a wrong type, a literal where a
/// `$NAME` placeholder belongs) `backtest_invalid_value`. `code` for a finding
/// elsewhere.
fn backtest_code(path: &[String], code: &'static str) -> &'static str {
    let inside =
        matches!(path, [tenants, _, table, ..] if tenants == "tenants" && table == "backtest");
    match (inside, code == codes::UNKNOWN_KEY) {
        (false, _) => code,
        (true, true) => codes::BACKTEST_UNKNOWN_KEY,
        (true, false) => codes::BACKTEST_INVALID_VALUE,
    }
}

/// What `[tenants.backtest]`'s `native_jobs` says on a platform file that is not
/// Datadog's, naming the platform: only Datadog has a historical job to opt in
/// to. `None` for any other finding.
fn native_jobs_message(key: &str, path: &[String]) -> Option<String> {
    let platform = key.strip_prefix("platforms/")?.strip_suffix(".toml")?;
    let [.., table, field] = path else {
        return None;
    };
    (platform != PlatformId::Datadog.as_str()
        && table == "backtest"
        && field == super::models::NATIVE_JOBS_KEY)
        .then(|| {
            format!(
                "native_jobs is Datadog-only: {platform} has no historical job a backtest could run"
            )
        })
}

/// The model over `merged`, and its errors placed in it.
fn convert<T: FromNode>(merged: Node<'_>) -> (Vec<super::errors::ModelError>, Option<T>) {
    let mut cx = Context::new();
    let model = T::from_node(merged, &mut cx);
    let errors = cx.into_errors();
    if errors.is_empty() {
        (Vec::new(), model)
    } else {
        (model_errors(&errors), None)
    }
}

/// `merged` without its top-level `key`.
fn without(merged: Node<'_>, key: &str) -> NodeRef {
    let Value::Map(entries) = merged.value() else {
        return merged.to_ref();
    };
    let mut builder = Builder::new();
    builder.at(merged.start()).map();
    for entry in entries {
        if entry.key.as_str() != Some(key) {
            builder.graft(entry.key).graft(entry.value);
        }
    }
    builder.at(merged.end()).end();
    // Keys and values alternate in one mapping, so the builder makes a tree.
    builder.finish().unwrap_or_else(|_| merged.to_ref())
}

/// `promotion.promotion_target` names a status of the merged file.
pub fn deployment_cross_issues(config: &DeploymentConfiguration) -> Vec<Finding> {
    let target = &config.promotion.promotion_target.0;
    if config.status_names().contains(&target.as_str()) {
        return Vec::new();
    }
    vec![
        Finding::new(
            codes::PROMOTION_TARGET_UNKNOWN,
            Severity::Error,
            vec!["promotion".to_owned(), "promotion_target".to_owned()],
            format!(
                "promotion_target {} is not a [[statuses]] name.",
                repr::quote(target)
            ),
            None,
        )
        .with("value", target.clone()),
    ]
}

/// Log source and detector `assets` name an `[[assets]]` entry: a warning,
/// as the loader logs an unknown asset and goes on.
pub fn visibility_cross_issues(config: &VisibilityConfig) -> Vec<Finding> {
    config
        .unknown_assets()
        .into_iter()
        .map(|(table, index, name, position, asset)| {
            let entry = if table == "logsources" {
                "logsource"
            } else {
                "detector"
            };
            Finding::new(
                codes::ASSET_UNKNOWN,
                Severity::Warning,
                vec![
                    table.to_owned(),
                    index.to_string(),
                    "assets".to_owned(),
                    position.to_string(),
                ],
                format!(
                    "{entry} {} names asset {}, which [[assets]] does not declare.",
                    repr::quote(&name),
                    repr::quote(&asset)
                ),
                None,
            )
            .with("entry", entry)
            .with("name", name)
            .with("asset", asset)
        })
        .collect()
}

/// Whether a source key is set: present and not empty or blank.
fn source_set(value: Option<&str>) -> bool {
    value.is_some_and(|text| !text.trim().is_empty())
}

/// A HarfangLab tenant whose setup still sets `source_id` gets a warning: the key
/// still serves both kinds as the fallback, but a source takes one kind and
/// HarfangLab answers 404 for the other. A tenant that sets none of the three
/// source keys is an error (`missing_field`): HarfangLab files every rule under a
/// source, so no rule of either kind would compile for it (#4207).
pub fn harfanglab_cross_issues(config: &HarfangLabConfiguration) -> Vec<Finding> {
    let missing = config
        .tenants
        .iter()
        .enumerate()
        .filter(|(_, tenant)| {
            let setup = &tenant.setup;
            !source_set(setup.sigma_source_id.as_deref())
                && !source_set(setup.yara_source_id.as_deref())
                && !source_set(setup.source_id.as_deref())
        })
        .map(|(index, tenant)| {
            let name = tenant.name.0.clone();
            Finding::new(
                codes::MISSING_FIELD,
                Severity::Error,
                vec![
                    "tenants".to_owned(),
                    index.to_string(),
                    "setup".to_owned(),
                    "sigma_source_id".to_owned(),
                ],
                format!(
                    "tenant {} sets no source: HarfangLab files each rule under a source of its \
                     kind. Set `sigma_source_id` for Sigma rules and `yara_source_id` for YARA \
                     files.",
                    repr::quote(&name)
                ),
                None,
            )
            .with("tenant", name)
        });
    let deprecated = config
        .tenants
        .iter()
        .enumerate()
        .filter(|(_, tenant)| source_set(tenant.setup.source_id.as_deref()))
        .map(|(index, tenant)| {
            let name = tenant.name.0.clone();
            Finding::new(
                codes::HARFANGLAB_SOURCE_ID_DEPRECATED,
                Severity::Warning,
                vec![
                    "tenants".to_owned(),
                    index.to_string(),
                    "setup".to_owned(),
                    "source_id".to_owned(),
                ],
                format!(
                    "tenant {} sets `source_id`, which is deprecated: it is sent for both Sigma \
                     rules and YARA files, and HarfangLab answers 404 for a source of the other \
                     kind. Set `sigma_source_id` and/or `yara_source_id` instead.",
                    repr::quote(&name)
                ),
                None,
            )
            .with("tenant", name)
        });
    missing.chain(deprecated).collect()
}

/// Every `backtest.toml` finding for `layers`, folded by entry name in order
/// (`backtest::read_layers`), as the file at `path`, the layer `checked`
/// (its position in `layers`), shows them: a finding in that layer carries
/// its key path in the file; one in another layer (the bundled file's, a
/// parent instance's), the empty path.
pub fn backtest_issues(
    layers: &[Node<'_>],
    checked: usize,
    path: &str,
    today: jiff::civil::Date,
) -> Vec<Finding> {
    backtest::read_layers(layers, today)
        .issues
        .into_iter()
        .map(|issue| Finding {
            field_path: if issue.layer == checked {
                issue.field_path
            } else {
                Vec::new()
            },
            ..Finding::new(
                issue.code,
                issue.severity,
                Vec::new(),
                issue.message,
                Some(path),
            )
        })
        .collect()
}

/// The findings of one `lint.toml`, which is checked on its own whatever layer
/// it is.
// unproved(pending #5282)
pub fn lint_issues(path: &str, document: Node<'_>, names: &lint::Names) -> Vec<Finding> {
    let layers = lint::Layers(vec![document.to_ref()]);
    layers
        .read(None, names)
        .issues
        .into_iter()
        .flatten()
        .map(|issue| {
            finding(
                issue.code,
                issue.severity,
                issue.field_path,
                issue.message,
                path,
            )
        })
        .collect()
}

/// The findings of `backtest.toml` across the configuration folders, as
/// `validate --check configuration` reports them. Each layer is `(file path
/// as shown, its text if the file exists)`, the bundled file first; a finding
/// names the file of the layer it is in, with its key path there. A file
/// that is not TOML is `backtest_invalid_value` and is left out of the fold.
pub fn backtest_config_issues(
    layers: &[(String, Option<String>)],
    today: jiff::civil::Date,
) -> Vec<Finding> {
    let mut issues = Vec::new();
    let mut documents = Vec::new();
    let mut files = Vec::new();
    for (file, text) in layers {
        let Some(text) = text else {
            continue;
        };
        match toml::parse(text.trim_start_matches('\u{feff}')) {
            Ok(document) => {
                documents.push(document);
                files.push(file.as_str());
            }
            Err(error) => issues.push(
                Finding::new(
                    codes::BACKTEST_INVALID_VALUE,
                    Severity::Error,
                    Vec::new(),
                    format!("Not valid TOML: {}.", error.message.trim_end_matches('.')),
                    Some(file),
                )
                .with("file", "backtest.toml"),
            ),
        }
    }
    let nodes: Vec<Node<'_>> = documents.iter().map(NodeRef::node).collect();
    for issue in backtest::read_layers(&nodes, today).issues {
        issues.push(
            Finding::new(
                issue.code,
                issue.severity,
                issue.field_path,
                issue.message,
                files.get(issue.layer).copied(),
            )
            .with("file", "backtest.toml"),
        );
    }
    issues
}

fn sharing_directory(path: &str) -> Finding {
    finding(
        codes::SHARING_DIRECTORY,
        Severity::Error,
        Vec::new(),
        "configurations/sharing/ is not a sharing configuration. Use a single sharing.toml \
         file."
            .to_owned(),
        path,
    )
}

/// Every `sharing-config` finding for `layers`, merged by block name in
/// order (`sharing_issues`). With `checked_layer` (the open file's position
/// in `layers`), a field path points into that file; without it, it is
/// `(integration, block name, key)`.
pub fn sharing_issues(
    layers: &[Node<'_>],
    status_names: &[String],
    tlp_names: &[String],
    sharing_directory_found: bool,
    partial: bool,
    checked_layer: Option<usize>,
    file_path: Option<&str>,
) -> Vec<Finding> {
    let mut issues = Vec::new();
    if sharing_directory_found {
        let mut found = sharing_directory(file_path.unwrap_or_default());
        found.file_path = file_path.map(str::to_owned);
        issues.push(found);
    }
    for issue in merge_sharing_documents(layers, status_names, tlp_names) {
        if partial
            && issue.code == codes::MISSING_FIELD
            && issue.field_name.as_deref() != Some("name")
        {
            continue;
        }
        let mut found = Finding::new(
            issue.code,
            issue.severity,
            sharing_field_path(&issue, checked_layer),
            issue.message.clone(),
            file_path,
        );
        if let Some(integration) = &issue.integration {
            found = found.with("integration", integration.clone());
        }
        if let Some(block) = &issue.block {
            found = found.with("block", block.clone());
        }
        if let Some((layer, index)) = issue.location {
            found = found.with("layer", layer).with("index", index);
        }
        issues.push(found);
    }
    issues
}

fn sharing_field_path(issue: &SharingIssue, checked_layer: Option<usize>) -> Vec<String> {
    let Some(checked_layer) = checked_layer else {
        return [&issue.integration, &issue.block, &issue.field_name]
            .into_iter()
            .flatten()
            .cloned()
            .collect();
    };
    if let Some((layer, None)) = issue.location {
        return match &issue.field_name {
            Some(field) if layer == checked_layer => vec![field.clone()],
            _ => Vec::new(),
        };
    }
    let mut candidates: Vec<(usize, usize)> = Vec::new();
    if let Some((layer, Some(index))) = issue.location {
        candidates.push((layer, index));
    }
    candidates.extend(issue.occurrences.iter().rev().copied());
    for (layer, index) in candidates {
        if layer == checked_layer {
            let mut path = vec![
                issue.integration.clone().unwrap_or_default(),
                index.to_string(),
            ];
            if let Some(field) = &issue.field_name {
                path.push(field.clone());
            }
            return path;
        }
    }
    Vec::new()
}

/// What a host knows about the folder an editor buffer sits in, for
/// [`buffer_issues`]: what the language server reads besides the buffer.
#[derive(Debug, Clone, Default)]
pub struct BufferContext {
    /// The parent instance's file of the same name, as text, when one
    /// exists (`<workspace>/../.opentide/configurations/<same path>`).
    pub parent: Option<String>,
    /// For `sharing.toml`: the workspace's `deployment.toml`, as text (an
    /// open buffer of it, else the file).
    pub deployment: Option<String>,
    /// For `sharing.toml`: `configurations/sharing/` exists.
    pub sharing_directory: bool,
}

/// The `.opentide/configurations` folder an absolute `path` sits in, and the
/// path relative to it.
pub fn configurations_directory(path: &str) -> Option<(String, String)> {
    let normal = path.replace('\\', "/");
    let absolute = normal.starts_with('/')
        || normal.as_bytes().get(1) == Some(&b':')
        || normal.starts_with("//");
    if !absolute {
        return None;
    }
    let marker = "/.opentide/configurations/";
    let (head, relative) = normal.rsplit_once(marker)?;
    if relative.is_empty() {
        return None;
    }
    Some((
        format!("{head}{}", marker.trim_end_matches('/')),
        relative.to_owned(),
    ))
}

/// The findings an editor shows for a buffer under
/// `.opentide/configurations/`: the buffer
/// merged onto the bundled file, then the parent instance's file of the same
/// name, as [`super::resolve`] merges them. A file with no model gets
/// nothing (`not_a_configuration_file` is for the command line).
pub fn buffer_issues(path: &str, text: &str, context: &BufferContext) -> Vec<Finding> {
    let parent = context
        .parent
        .as_deref()
        .and_then(|text| toml::parse(text.trim_start_matches('\u{feff}')).ok());
    let mut layers = Layers::default();
    if let Some(parent) = &parent {
        layers.later.push(parent.node());
    }
    let relative = configurations_directory(path).map(|(_, relative)| relative);
    if relative.as_deref() == Some("sharing.toml") {
        layers.status_names = context.deployment.as_deref().and_then(|text| {
            let layer = toml::parse(text).ok()?;
            let bundled = bundled::layer("deployment.toml");
            // A merge that fails gives no names, as a layer that is not TOML.
            let merged = merge_layers([bundled.node(), layer.node()]).ok()?;
            let names = status_names(merged.node());
            (!names.is_empty()).then_some(names)
        });
        layers.sharing_directory = context.sharing_directory;
    }
    text_issues(path, text, &layers)
        .into_iter()
        .filter(|issue| issue.code != codes::NOT_A_CONFIGURATION_FILE)
        .collect()
}

/// Every merged configuration document of a resolved workspace, checked as
/// `validate --check configuration` reports them:
/// each finding's message names the file
/// and key, its context the file. Sharing has its own check. A platform
/// plugin's file is checked against the open model of every platform file,
/// whose `setup` takes any key (#5167).
pub fn workspace_issues(resolved: Node<'_>) -> Vec<Finding> {
    document_issues(resolved)
        .into_iter()
        .map(|(file_key, issue)| named(issue, &file_key))
        .collect()
}

/// [`workspace_issues`], each with the key of its file
/// (`platforms/splunk.toml`), its message without the place.
pub fn document_issues(resolved: Node<'_>) -> Vec<(String, Finding)> {
    let mut documents: Vec<(String, Node<'_>)> = Vec::new();
    for (key, file_key) in [
        ("paths", "paths.toml"),
        ("deployment", "deployment.toml"),
        ("visibility", "visibility.toml"),
        ("documentation", "documentation.toml"),
    ] {
        if let Some(document) = resolved.get(key) {
            documents.push((file_key.to_owned(), document));
        }
    }
    let mut tenant_names = Vec::new();
    if let Some(Value::Map(platforms)) = resolved.get("platforms").map(Node::value) {
        let mut sorted: Vec<_> = platforms.iter().collect();
        sorted.sort_by_key(|entry| entry.key.to_string());
        for entry in sorted {
            let identifier = entry.key.to_string();
            // A plugin platform's tenants are reached by name too.
            let file_key = format!("platforms/{identifier}.toml");
            tenant_names.extend(
                tenant_name_issues(entry.value)
                    .into_iter()
                    .map(|issue| (file_key.clone(), issue)),
            );
            documents.push((file_key, entry.value));
        }
    }
    let statuses = resolved
        .get("deployment")
        .map_or_else(bundled_status_names, status_names);
    let mut issues = tenant_names;
    for (file_key, document) in documents {
        if !matches!(document.value(), Value::Map(_)) {
            let issue = Finding::new(
                codes::SCHEMA_VALIDATION,
                Severity::Error,
                Vec::new(),
                "the file must be a TOML table.",
                None,
            );
            issues.push((file_key, issue));
            continue;
        }
        if file_key == "visibility.toml"
            && matches!(&document.value(), Value::Map(e) if e.is_empty())
        {
            continue;
        }
        let platform = file_key
            .strip_prefix("platforms/")
            .and_then(|name| name.strip_suffix(".toml"));
        issues.extend(
            validate(&file_key, document)
                .into_iter()
                // `[[modifiers]]` are read by their own reader, below, and
                // `sysdig.toml`'s `[[macros]]` and `[[lists]]` by theirs, as in
                // `merged_findings`.
                .filter(|issue| !read_elsewhere(&file_key, &issue.field_path))
                .map(|issue| (file_key.clone(), issue)),
        );
        if let Some(platform) = platform {
            issues.extend(
                modifier_issues(platform, document, &statuses)
                    .into_iter()
                    .map(|issue| (file_key.clone(), issue)),
            );
        }
    }
    issues
}

/// The names of the `[[tenants]]` of the resolved `platforms/sysdig.toml`.
pub fn configured_sysdig_tenants(resolved: Node<'_>) -> Vec<String> {
    let Some(Value::Seq(tenants)) = resolved
        .get("platforms")
        .and_then(|platforms| platforms.get("sysdig"))
        .and_then(|sysdig| sysdig.get("tenants"))
        .map(Node::value)
    else {
        return Vec::new();
    };
    let mut names: Vec<String> = Vec::new();
    for name in tenants
        .iter()
        .filter_map(|tenant| tenant.get("name")?.as_str().map(str::to_owned))
    {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// The file and key named in the message: a merged document has no single
/// path.
fn named(issue: Finding, file_key: &str) -> Finding {
    let place = if issue.field_path.is_empty() {
        file_key.to_owned()
    } else {
        format!("{file_key}.{}", issue.field_path.join("."))
    };
    Finding {
        message: format!("{place}: {}", issue.message),
        file_path: None,
        ..issue
    }
    .with("file", file_key)
}

/// The findings of `sharing.toml` across the configuration layers, as
/// `validate --check sharing-config` reports them. Each
/// layer is `(folder, sharing.toml text if the file exists, whether
/// sharing/ exists)`, bundled first; the file path of every finding is the
/// last `sharing.toml` that exists.
pub fn sharing_config_issues(
    layers: &[(String, Option<String>, bool)],
    status_names: &[String],
) -> Vec<Finding> {
    let mut structural = Vec::new();
    let mut documents = Vec::new();
    let mut source = None;
    for (folder, text, directory) in layers {
        if *directory {
            structural.push(SharingIssue {
                code: codes::SHARING_DIRECTORY,
                message: format!(
                    "{folder}/sharing is not a sharing configuration. Use a single sharing.toml \
                     file."
                ),
                severity: Severity::Error,
                block: None,
                integration: None,
                field_name: None,
                location: None,
                occurrences: Vec::new(),
            });
        }
        let Some(text) = text else {
            continue;
        };
        source = Some(format!("{folder}/sharing.toml"));
        match toml::parse(text) {
            Ok(document) => {
                if matches!(document.node().value(), Value::Map(entries) if !entries.is_empty()) {
                    documents.push(document);
                }
            }
            Err(error) => structural.push(SharingIssue {
                code: codes::CONFIG_PARSE,
                message: format!("Could not read sharing.toml: {}", error.message),
                severity: Severity::Error,
                block: None,
                integration: None,
                field_name: None,
                location: None,
                occurrences: Vec::new(),
            }),
        }
    }
    let references: Vec<Node<'_>> = documents.iter().map(NodeRef::node).collect();
    let merged = merge_sharing_documents(&references, status_names, &bundled::tlp_names());
    structural
        .into_iter()
        .chain(merged)
        .map(|issue| {
            let path = [&issue.integration, &issue.block, &issue.field_name]
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            Finding::new(
                issue.code,
                issue.severity,
                path,
                issue.message,
                source.as_deref(),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::read_elsewhere;

    fn path(first: &str) -> Vec<String> {
        vec![first.to_owned(), "name".to_owned()]
    }

    /// The model's findings under `[[macros]]` of `platforms/splunk.toml` are
    /// its own reader's to report: in that file and no other, and only under
    /// that key.
    #[test]
    fn the_splunk_macros_are_read_elsewhere_in_the_splunk_file_only() {
        assert!(read_elsewhere("platforms/splunk.toml", &path("macros")));
        assert!(!read_elsewhere("platforms/splunk.toml", &path("tenants")));
        assert!(!read_elsewhere("platforms/sentinel.toml", &path("macros")));
        assert!(!read_elsewhere("platforms/splunk.toml", &[]));
        assert!(!read_elsewhere("paths.toml", &path("macros")));
    }

    /// The other readers' keys, as before: a platform file's `modifiers`, and
    /// the Falco `macros` and `lists` of `sysdig.toml`.
    #[test]
    fn the_modifiers_and_the_falco_entries_are_read_elsewhere() {
        assert!(read_elsewhere(
            "platforms/sentinel.toml",
            &path("modifiers")
        ));
        assert!(!read_elsewhere("paths.toml", &path("modifiers")));
        assert!(read_elsewhere("platforms/sysdig.toml", &path("macros")));
        assert!(read_elsewhere("platforms/sysdig.toml", &path("lists")));
        assert!(!read_elsewhere("platforms/sysdig.toml", &path("tenants")));
        assert!(!read_elsewhere("platforms/sentinel.toml", &path("lists")));
    }
}

//! `opentide new threat|objective|rule`: one object from the workspace's
//! generated template.
//!
//! The template (`.opentide/templates/<family>.<M>.<m>.template.yaml`) is the
//! starting text, filled line by line ([`scaffold`]): the name, a fresh
//! UUID v4, today's date, the git author, the configured organisation
//! (`.opentide/configurations/organisation.toml`, written by `setup --org`), and
//! for every other required value the first value the generated JSON schema
//! allows, or `...` for free text. Those stand-ins are the result's
//! `placeholders`. When the template or the schema is missing, the
//! `templates` and `schemas` phases of `generate` write them first
//! ([`super::generate::run_phases`]). At an interactive terminal (`human`
//! mode, stdin a terminal) a missing name is asked for (`<Family> name`),
//! and a rule without `--platform` asks which of the enabled platforms get
//! a block (`Platform blocks`), through the setup wizards' [`Prompter`]
//! (UC-6.0d).

pub mod scaffold;

use opentide_schema::platforms::PlatformId;
use std::collections::{HashMap, HashSet};
use std::io::IsTerminal as _;
use std::path::{Path, PathBuf};

use opentide_compile::generate::files::shown;
use opentide_schema::configuration::lint::{FilenameConfig, parse_lint_config};
use opentide_schema::generate::router::{schema_artifact_name, template_artifact_name};
use opentide_schema::generate::schema::revision_model_schema;
use opentide_schema::generate::workspace::{
    enabled_platforms, identifiers_for_families, join_path, schemas_dir, templates_dir,
};
use opentide_schema::node::load_bytes;
use opentide_schema::tree::{Node, NodeRef, Value as NodeValue};
use opentide_workspace::Workspace;
use opentide_workspace::lint::stems::{expected_stem, object_stem, slugify, split_object_name};
use serde_json::Value;

use self::scaffold::{FieldPath, Fill, Model, Scalar, collect_fields, fill_template};
use super::setup::files::ORGANISATION_FILE;
use super::setup::wizard::{Prompter, Stop};
use super::{COMMAND_FAILED, Report, placement};
use crate::commands::result::ExitCode;
use crate::env::Env;
use crate::envelope::{Failure, code};
use crate::json::{Json, Object};

/// `failure.code` when neither `.opentide/` nor `objects/` marks a workspace.
pub const WORKSPACE_NOT_FOUND: &str = "workspace_not_found";
/// `failure.code` when the target file already exists: `new` never
/// overwrites.
pub const PATH_EXISTS: &str = "path_exists";
/// `failure.code` when the folder or file cannot be written.
pub const PATH_NOT_WRITABLE: &str = "path_not_writable";
/// `failure.code` when `--objective` or `--threat` names no object.
pub const REFERENCE_NOT_FOUND: &str = "reference_not_found";
/// `failure.code` when the template or schema is still missing after
/// generating it.
pub const TEMPLATE_MISSING: &str = "template_missing";
/// `failure.code` of a value only a person at a terminal can give.
pub const USAGE_NEEDS_INPUT: &str = super::setup::USAGE_NEEDS_INPUT;

/// Keys a platform block needs beyond its model's required fields, so it
/// holds detection logic and deploys.
const fn extra_keys(platform: PlatformId) -> &'static [&'static [&'static str]] {
    match platform {
        PlatformId::MicrosoftDefender => &[&["scope"], &["scope", "selection"]],
        PlatformId::Elastic => &[&["query"]],
        PlatformId::Sentinel => &[
            &["scheduling", "frequency"],
            &["scheduling", "lookback"],
            &["grouping", "event"],
            &["grouping", "alert", "enabled"],
        ],
        PlatformId::SentinelOne => &[
            &["condition", "single_event"],
            &["condition", "single_event", "query"],
        ],
        // A log source takes `category`, `service` or both, so the model requires
        // neither alone.
        PlatformId::Harfanglab => &[&["sigma"], &["sigma", "logsource", "category"]],
        PlatformId::Sysdig => &[&["condition"]],
        PlatformId::Bitdefender => &[
            &["severity"],
            &["detection", "target"],
            &["detection", "criteria", "field"],
            &["detection", "criteria", "is"],
        ],
        PlatformId::GoogleSecops => &[&["events"], &["outcome"], &["condition"]],
        // A case's condition is required with `threshold`, the default method.
        PlatformId::Datadog => &[&["cases", "condition"]],
        PlatformId::Splunk
        | PlatformId::Crowdstrike
        | PlatformId::CarbonBlackCloud
        | PlatformId::Graylog
        | PlatformId::Exabeam
        | PlatformId::Rapid7 => &[],
    }
}

/// A key under a platform block, its value, and whether it is a placeholder.
type KnownValue = (&'static [&'static str], &'static str, bool);

/// Values for those keys that compile, with whether each is a placeholder: a
/// detection decision nobody has made yet, or the platform's own default.
const fn known_values(platform: PlatformId) -> &'static [KnownValue] {
    match platform {
        // The model holds both to a closed set in any case, which the JSON
        // Schema cannot say (it would flag `Verbose`), so the schema offers
        // no value: the first allowed one, as a placeholder to confirm.
        PlatformId::Crowdstrike => &[
            (&["details", "trigger"], "verbose", true),
            (&["details", "outcome"], "detection", true),
        ],
        // A rule without $risk_score earns google_secops_risk_score_missing.
        // A query has no empty form: one that reads, to be replaced.
        PlatformId::Rapid7 => &[(
            &["query"],
            "from(event_type = ingress_auth)where(result = \"FAILED\")",
            true,
        )],
        PlatformId::GoogleSecops => &[(&["outcome"], "$risk_score = 40", true)],
        PlatformId::Sentinel => &[
            (&["scheduling", "frequency"], "1h", true),
            (&["scheduling", "lookback"], "1h", true),
            (&["grouping", "event"], "SingleAlert", false),
        ],
        PlatformId::Bitdefender => &[
            // What GravityZone sends for the scaffold's Informational alert
            // severity, written out so the rule does not earn
            // bitdefender_severity_collapsed.
            (&["severity"], "Low", false),
            (&["detection", "target"], "process", true),
            (&["detection", "criteria", "field"], "Process.Name", true),
            (&["detection", "criteria", "is"], "...", true),
        ],
        // `a` is the first query's default name; the number is a decision.
        PlatformId::Datadog => &[(&["cases", "condition"], "a > 0", true)],
        PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::SentinelOne
        | PlatformId::Harfanglab
        | PlatformId::CarbonBlackCloud
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Graylog
        | PlatformId::Exabeam => &[],
    }
}

/// `opentide new <family>`'s arguments.
#[derive(Debug, Clone, Default)]
pub struct NewArgs {
    /// `threat`, `objective` or `rule`.
    pub family: String,
    /// `--name`.
    pub name: Option<String>,
    /// `--path`.
    pub path: Option<String>,
    /// `--platform`, repeatable (rules).
    pub platforms: Vec<String>,
    /// `--objective` (rules).
    pub objective: Option<String>,
    /// `--threat`, repeatable (objectives).
    pub threats: Vec<String>,
}

impl From<&crate::tree::NewCommand> for NewArgs {
    fn from(command: &crate::tree::NewCommand) -> Self {
        use crate::tree::NewCommand;
        let new = |family: &str, name: &Option<String>, path: &Option<String>| Self {
            family: family.to_owned(),
            name: name.clone(),
            path: path.clone(),
            ..Self::default()
        };
        match command {
            NewCommand::Threat(args) => new("threat", &args.name, &args.path),
            NewCommand::Objective(args) => Self {
                threats: args.threat.clone(),
                ..new("objective", &args.name, &args.path)
            },
            NewCommand::Rule(args) => Self {
                platforms: args.platform.iter().map(crate::tree::spelled).collect(),
                objective: args.objective.clone(),
                ..new("rule", &args.name, &args.path)
            },
        }
    }
}

/// Where `new` runs.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// opentide's version, the catalogs' label.
    pub version: &'a str,
    /// Whether a person could answer a prompt: `human` mode with a terminal
    /// on stdin.
    pub can_prompt: bool,
    /// Asks the questions when [`Context::can_prompt`]; without one, a run
    /// that would prompt is refused as needing input.
    pub prompter: Option<&'a std::cell::RefCell<dyn Prompter + 'a>>,
    /// Ctrl-C at a question stops the run as Ctrl-C does (exit 130).
    pub interrupt: Option<&'a crate::app::Interrupt>,
}

/// What the platform question says under itself.
pub const PLATFORMS_HINT: &str = "(space selects, enter for none, arrows move)";

/// The report of a question that was not answered: Ctrl-C stops the run,
/// which the command line reports (`error: interrupted`, exit 130).
fn stopped(command: &str, stop: Stop, cx: &Context<'_>) -> Report {
    match stop {
        Stop::Interrupted => {
            if let Some(interrupt) = cx.interrupt {
                interrupt.request();
            }
            let mut report = Report::failed(
                command,
                ExitCode::Interrupted,
                Failure::new("interrupted", "Interrupted"),
            );
            report.outcome.message = "Interrupted".into();
            report
        }
        Stop::Failed(message) => Report::error(command, message),
    }
}

/// `family` with its first letter in upper case.
fn capitalised(family: &str) -> String {
    let mut chars = family.chars();
    chars.next().map_or_else(String::new, |first| {
        first
            .to_uppercase()
            .chain(chars.flat_map(char::to_lowercase))
            .collect()
    })
}

/// Whether the questions can be asked here: stdin is a terminal, and this build has the terminal
/// prompts (the `terminal` feature: the wheel and the WASI module have none). A build without them
/// behaves at a terminal exactly as it does with no terminal at all.
pub fn stdin_is_terminal() -> bool {
    cfg!(feature = "terminal") && std::io::stdin().is_terminal()
}

/// Where a family's template, schema and objects are.
struct Artifacts {
    template: PathBuf,
    schema: PathBuf,
    objects: PathBuf,
}

/// The template and schema of `family`'s latest revision, and its object
/// folder. The configured `artifacts` names are the
/// editor's default revision, which can be older: a new object starts on the
/// latest one.
fn artifacts(workspace: &Workspace, root: &Path, family: &str) -> Artifacts {
    let config = workspace.configuration().resolved.tree.node();
    let latest = identifiers_for_families(&[family]).into_iter().last();
    let (template, schema) = latest.map_or_else(
        || (String::new(), String::new()),
        |id| (template_artifact_name(&id), schema_artifact_name(&id)),
    );
    let objects = workspace.configuration().folder(family).map_or_else(
        || root.join("objects").join(format!("{family}s")),
        Path::to_path_buf,
    );
    Artifacts {
        template: root.join(join_path(&templates_dir(config), &template)),
        schema: root.join(join_path(&schemas_dir(config), &schema)),
        objects,
    }
}

/// The generation phases `new` needs before it can scaffold.
fn missing(artifacts: &Artifacts) -> Vec<String> {
    let mut phases = Vec::new();
    if !artifacts.template.is_file() {
        phases.push("templates".to_owned());
    }
    if !artifacts.schema.is_file() {
        phases.push("schemas".to_owned());
    }
    phases
}

/// Whether `path` holds one of opentide's markers, on disk
/// ([`opentide_workspace::root::is_workspace_root`]).
fn is_workspace_root(path: &Path) -> bool {
    opentide_workspace::root::is_workspace_root(&opentide_workspace::OsFs, path)
}

/// The `.yaml` and `.yml` files under `root`, in path order. A link to a
/// folder is not entered, so a link that points back up ends.
fn object_files(root: &Path) -> Vec<PathBuf> {
    opentide_workspace::fs::walk(root)
        .into_iter()
        .map(opentide_workspace::fs::Listed::into_path)
        .filter(|path| {
            path.extension()
                .is_some_and(|ext| ext == "yaml" || ext == "yml")
                && path.is_file()
        })
        .collect()
}

/// A file's `metadata` mapping, if it parses and has one.
fn metadata_of(path: &Path) -> Option<NodeRef> {
    let bytes = opentide_workspace::read_bounded(path).ok()?;
    let bytes = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
    let document = load_bytes(bytes).ok()?;
    let metadata = document.root_node()?.get("metadata")?;
    matches!(metadata.value(), NodeValue::Map(_)).then(|| metadata.to_ref())
}

fn text_of<'n>(node: Node<'n>, key: &str) -> Option<&'n str> {
    node.get(key).and_then(Node::as_str)
}

/// What the resolved configuration says of `organisation.toml`.
#[derive(Debug, PartialEq, Eq)]
enum Configured {
    /// No `organisation.toml`.
    Absent,
    /// The file is there but holds no UUID and name `new` can write.
    Unusable {
        /// What is wrong with it.
        problems: String,
        /// What fixes it: `setup --org` writes a missing uuid or name, but
        /// keeps a uuid that is there, so a bad one is replaced by hand.
        advice: String,
    },
    /// Its `{uuid, name}`.
    Usable(String, String),
}

/// How a key of `organisation.toml` reads.
enum Key<'n> {
    Missing,
    NotText,
    Text(&'n str),
}

fn key_of<'n>(node: Node<'n>, key: &str) -> Key<'n> {
    match node.get(key) {
        None => Key::Missing,
        Some(value) => value.as_str().map_or(Key::NotText, Key::Text),
    }
}

/// The organisation `setup --org` kept in `organisation.toml`, as the
/// resolved configuration holds it. The reasons are `setup`'s words for the
/// same file.
fn configured_organisation(config: Node<'_>) -> Configured {
    let Some(organisation) = config.get("organisation") else {
        return Configured::Absent;
    };
    let mut problems: Vec<&str> = Vec::new();
    let mut uuid_to_replace = false;
    let uuid = match key_of(organisation, "uuid") {
        Key::Missing => {
            problems.push("it has no uuid");
            None
        }
        Key::NotText => {
            problems.push("its uuid is not text");
            uuid_to_replace = true;
            None
        }
        Key::Text(uuid) if !is_uuid(uuid.trim()) => {
            problems.push("its uuid is not a UUID");
            uuid_to_replace = true;
            None
        }
        Key::Text(uuid) => Some(uuid.trim()),
    };
    let name = match key_of(organisation, "name") {
        Key::Missing => {
            problems.push("it has no name");
            None
        }
        Key::NotText => {
            problems.push("its name is not text");
            None
        }
        Key::Text(name) if name.trim().is_empty() => {
            problems.push("its name is empty");
            None
        }
        Key::Text(name) => Some(name.trim()),
    };
    if let (Some(uuid), Some(name)) = (uuid, name) {
        return Configured::Usable(uuid.to_owned(), name.to_owned());
    }
    let setup = "run 'opentide setup --org \"<name>\"'";
    let advice = if uuid_to_replace && name.is_none() {
        format!("replace its uuid with your organisation's UUID, then {setup}")
    } else if uuid_to_replace {
        "replace its uuid with your organisation's UUID".to_owned()
    } else {
        format!("fix it or {setup}")
    };
    Configured::Unusable {
        problems: problems.join(", "),
        advice,
    }
}

/// The organisation a new object carries, and why it has none.
#[derive(Debug, PartialEq, Eq)]
struct OrganisationChoice {
    /// `{uuid, name}`, or `None` when no usable `organisation.toml` names one.
    organisation: Option<(String, String)>,
    /// Why `metadata.organisation` is left out when `organisation` is `None`.
    left_out: String,
}

/// The organisation a new object carries: the one `setup --org` kept in
/// `organisation.toml`, and nothing else. It is configured once per
/// repository; `new` never derives it from objects already written, so
/// editing the file, or running `setup --org` again, reaches every later
/// object.
fn organisation_for(config: Node<'_>) -> OrganisationChoice {
    match configured_organisation(config) {
        Configured::Usable(uuid, name) => OrganisationChoice {
            organisation: Some((uuid, name)),
            left_out: String::new(),
        },
        Configured::Unusable { problems, advice } => OrganisationChoice {
            organisation: None,
            left_out: format!("{ORGANISATION_FILE} is not usable: {problems}; {advice}"),
        },
        Configured::Absent => OrganisationChoice {
            organisation: None,
            left_out: "no organisation is configured; run 'opentide setup --org \"<name>\"'"
                .to_owned(),
        },
    }
}

/// `metadata.uuid` of every object under `folder`, with its ASCII letters lower-cased.
#[cfg(test)]
fn catalogue_uuids(folder: &Path) -> HashSet<String> {
    catalogue_spellings(folder).into_keys().collect()
}

/// `metadata.uuid` of every object under `folder`, as written, by its form with
/// ASCII letters lower-cased (RFC 0011).
fn catalogue_spellings(folder: &Path) -> HashMap<String, String> {
    object_files(folder)
        .iter()
        .filter_map(|path| metadata_of(path))
        .filter_map(|metadata| text_of(metadata.node(), "uuid").map(str::to_owned))
        .map(|uuid| (opentide_core::ids::fold_case(&uuid).into_owned(), uuid))
        .collect()
}

/// `objective.signals[].uuid` of every objective under `folder`, as written,
/// by its form with ASCII letters lower-cased: a rule's `detection_model` may name a signal as
/// well as its objective.
fn signal_spellings(folder: &Path) -> HashMap<String, String> {
    let mut found = HashMap::new();
    for path in object_files(folder) {
        let Ok(bytes) = opentide_workspace::read_bounded(&path) else {
            continue;
        };
        let bytes = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
        let Some(root) = load_bytes(bytes)
            .ok()
            .and_then(|document| document.root_ref())
        else {
            continue;
        };
        let signals = root
            .node()
            .get("objective")
            .and_then(|node| node.get("signals"));
        if let Some(NodeValue::Seq(signals)) = signals.map(Node::value) {
            found.extend(
                signals
                    .iter()
                    .filter_map(|signal| text_of(signal, "uuid"))
                    .map(|uuid| {
                        (
                            opentide_core::ids::fold_case(uuid).into_owned(),
                            uuid.to_owned(),
                        )
                    }),
            );
        }
    }
    found
}

/// The first configured deployment status whose strategy is `INERT`
/// (`inert_status`): a new platform block starts there.
fn inert_status(config: &opentide_compile::config::Config) -> Option<String> {
    config
        .deployment
        .statuses
        .iter()
        .find(|status| status.strategy.eq_ignore_ascii_case("INERT") && !status.name.is_empty())
        .map(|status| status.name.clone())
}

/// Whether `value` is a UUID in its 8-4-4-4-12 hex form, in either case
/// ([`opentide_core::ids::is_hyphenated`]).
pub(crate) fn is_uuid(value: &str) -> bool {
    opentide_core::ids::is_hyphenated(value)
}

/// `[filenames]`'s convention for `kind` (`threats`).
fn for_kind<'c>(config: &'c FilenameConfig, kind: &str) -> &'c FilenameConfig {
    config
        .kinds
        .iter()
        .find(|(name, _)| name == kind)
        .map_or(config, |(_, convention)| convention)
}

/// Whether `folder` holds `stem.yaml` or `stem.yml`, whatever the case of
/// the stem.
fn stem_taken(folder: &Path, stem: &str) -> bool {
    let wanted = stem.to_lowercase();
    let Ok(entries) = opentide_workspace::fs::list(folder) else {
        return false;
    };
    entries.into_iter().any(|entry| {
        let (entry_stem, suffix) = split_object_name(&entry.file_name().to_string_lossy());
        (suffix == ".yaml" || suffix == ".yml") && entry_stem.to_lowercase() == wanted
    })
}

/// Where the new object goes, named the way `opentide lint` expects
/// (`target_path`): the slug of its name (or the name under `style =
/// "name"`), with `-<uuid[:8]>` when that stem is taken.
fn target_path(
    objects: &Path,
    name: &str,
    uuid: &str,
    path: Option<&Path>,
    style: &str,
) -> PathBuf {
    let mut folder = objects.to_path_buf();
    if let Some(path) = path {
        let text = path.to_string_lossy();
        if path.is_dir() || text.ends_with('/') || text.ends_with('\\') {
            folder = path.to_path_buf();
        } else if path
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("yaml") || ext.eq_ignore_ascii_case("yml"))
        {
            return path.to_path_buf();
        } else {
            // The loader reads only .yaml and .yml files.
            let file = path
                .file_name()
                .map(|file| file.to_string_lossy().into_owned())
                .unwrap_or_default();
            return path.with_file_name(format!("{file}.yaml"));
        }
    }
    let stem = if style == "name" {
        expected_stem(name, style)
    } else {
        None
    }
    .unwrap_or_else(|| slugify(name));
    let taken = if style == "name" {
        // Names keep their case, and `Rule` is `rule` on macOS and Windows.
        stem_taken(&folder, &stem)
    } else {
        [".yaml", ".yml"]
            .iter()
            .any(|suffix| folder.join(format!("{stem}{suffix}")).exists())
    };
    let stem = if taken {
        format!("{stem}-{}", uuid.chars().take(8).collect::<String>())
    } else {
        stem
    };
    folder.join(format!("{stem}.yaml"))
}

/// A folder as the CLI shows it, relative to the working directory or the
/// workspace, without a trailing `/`.
fn folder_shown(folder: &Path, cwd: &Path, root: &Path) -> String {
    let text = shown(folder, cwd, root);
    match text.trim_end_matches('/') {
        "" => text,
        trimmed => trimmed.to_owned(),
    }
}

/// `path` from the workspace root, wherever `new` ran.
fn workspace_relative(path: &Path, root: &Path) -> String {
    let resolved = dunce_canonical(path);
    resolved.strip_prefix(dunce_canonical(root)).map_or_else(
        |_| resolved.to_string_lossy().replace('\\', "/"),
        |relative| relative.to_string_lossy().replace('\\', "/"),
    )
}

/// `path` resolved, without Windows' `\\?\` prefix where the path can be
/// written without it; `path` as given when it cannot be resolved.
fn dunce_canonical(path: &Path) -> PathBuf {
    dunce::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Today's date where the run is (`TZ`, else the system's zone).
fn today(env: &Env) -> String {
    let zone = env
        .get("TZ")
        .filter(|name| !name.is_empty())
        .and_then(|name| jiff::tz::TimeZone::get(name.trim_start_matches(':')).ok())
        .unwrap_or_else(jiff::tz::TimeZone::system);
    jiff::Timestamp::now()
        .to_zoned_datetime(zone)
        .date()
        .to_string()
}

fn path(parts: &[&str]) -> FieldPath {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

fn needs_input(command: &str, family: &str, missing: &str) -> Report {
    let mut failure = Failure::new(
        USAGE_NEEDS_INPUT,
        format!(
            "opentide new {family} needs {missing}; it prompts only at an interactive terminal"
        ),
    );
    failure.argument = Some(missing.to_owned());
    Report::failed(command, ExitCode::Usage, failure)
}

/// A name that is empty or only spaces, given or answered: `message`.
fn empty_name(command: &str, message: &str) -> Report {
    new_error(
        command,
        message.to_owned(),
        code::USAGE_INVALID_VALUE,
        ExitCode::Usage,
        Some("--name"),
    )
}

/// A scaffold that cannot be written: `failure.code`, exit code, argument.
fn new_error(
    command: &str,
    message: String,
    failure_code: &str,
    exit_code: ExitCode,
    argument: Option<&str>,
) -> Report {
    let mut failure = Failure::new(failure_code, message);
    failure.argument = argument.map(str::to_owned);
    Report::failed(command, exit_code, failure)
}

/// The name the new object takes: `--name`, or the answer to the question.
fn resolve_name(
    args: &NewArgs,
    cx: &Context<'_>,
    command: &str,
    family: &str,
) -> Result<String, Box<Report>> {
    match args.name.as_deref().map(str::trim) {
        Some("") => Err(Box::new(empty_name(command, "--name cannot be empty"))),
        Some(name) => Ok(name.to_owned()),
        None => match cx.prompter.filter(|_| cx.can_prompt) {
            Some(prompter) => {
                // `required`: the question asks again on an empty answer.
                let asked = prompter.borrow_mut().text(
                    &format!("{} name", capitalised(family)),
                    "",
                    Some("a name"),
                );
                match asked {
                    Ok(answer) if !answer.trim().is_empty() => Ok(answer.trim().to_owned()),
                    Ok(_) => Err(Box::new(empty_name(command, "The name cannot be empty"))),
                    Err(stop) => Err(Box::new(stopped(command, stop, cx))),
                }
            }
            None => Err(Box::new(needs_input(command, family, "--name"))),
        },
    }
}

/// The platform blocks a rule starts with: `--platform`, or the ones picked
/// from the enabled platforms; never repeated.
fn pick_platforms(
    args: &NewArgs,
    cx: &Context<'_>,
    command: &str,
    family: &str,
    enabled: &[String],
) -> Result<Vec<String>, Box<Report>> {
    let mut chosen = args.platforms.clone();
    if family == "rule"
        && args.platforms.is_empty()
        && !enabled.is_empty()
        && let Some(prompter) = cx.prompter.filter(|_| cx.can_prompt)
    {
        let labels: Vec<&str> = enabled
            .iter()
            .map(|key| {
                opentide_schema::platforms::get(key).map_or(key.as_str(), |platform| platform.label)
            })
            .collect();
        let asked = prompter.borrow_mut().checkbox_hinted(
            "Platform blocks",
            &labels,
            &[],
            false,
            PLATFORMS_HINT,
        );
        match asked {
            Ok(picked) => {
                chosen = picked
                    .iter()
                    .filter_map(|&index| enabled.get(index).cloned())
                    .collect();
            }
            Err(stop) => return Err(Box::new(stopped(command, stop, cx))),
        }
    }
    let mut platforms: Vec<String> = Vec::new();
    if family == "rule" {
        for platform in &chosen {
            if !platforms.contains(platform) {
                platforms.push(platform.clone());
            }
        }
    }
    Ok(platforms)
}

/// The template and schema `new` fills, with the steps that wrote them.
struct Prepared {
    /// Where the template, the schema and the objects are.
    paths: Artifacts,
    /// The `generate` phases that ran to write what was missing.
    generated: Vec<String>,
    /// The steps of those phases.
    steps: Vec<crate::render::progress::Step>,
}

/// The template and schema of `family`, generated when they are missing.
fn prepare_artifacts(
    command: &str,
    workspace: &Workspace,
    root: &Path,
    family: &str,
    cx: &Context<'_>,
) -> Result<Prepared, Box<Report>> {
    let mut paths = artifacts(workspace, root, family);
    let generated = missing(&paths);
    let mut steps = Vec::new();
    if !generated.is_empty() {
        let run = super::generate::run_phases(&generated, workspace, cx.cwd, cx.version, false);
        steps = run.steps;
        if let Some((phase, detail)) = run.failed {
            return Err(Box::new(super::generate::phase_failed(
                command,
                &phase,
                &detail,
                Object::new(),
                steps,
            )));
        }
        paths = artifacts(workspace, root, family);
        let still = missing(&paths);
        if !still.is_empty() {
            let file = |path: &Path| {
                path.file_name()
                    .map(|name| name.to_string_lossy().into_owned())
                    .unwrap_or_default()
            };
            let mut report = new_error(
                command,
                format!(
                    "opentide generate {} did not write {} and {}",
                    still.join(" "),
                    file(&paths.template),
                    file(&paths.schema)
                ),
                TEMPLATE_MISSING,
                ExitCode::Failure,
                None,
            );
            report.steps = steps;
            return Err(Box::new(report));
        }
    }
    Ok(Prepared {
        paths,
        generated,
        steps,
    })
}

/// The references the options hold must name objects of the catalogue;
/// `--objective` as the catalogue spells it (`validate` compares exactly).
fn resolve_references(
    args: &NewArgs,
    cx: &Context<'_>,
    command: &str,
    workspace: &Workspace,
    root: &Path,
) -> Result<Option<String>, Box<Report>> {
    let family = args.family.as_str();
    let mut references: Vec<(&str, &str, &str)> = Vec::new();
    if family == "rule"
        && let Some(objective) = args.objective.as_deref()
    {
        references.push(("--objective", "objective", objective));
    }
    if family == "objective" {
        for threat in &args.threats {
            references.push(("--threat", "threat", threat));
        }
    }
    let mut known: HashMap<&str, HashMap<String, String>> = HashMap::new();
    let mut objective_uuid: Option<String> = None;
    for (argument, referred, value) in &references {
        if !is_uuid(value) {
            return Err(Box::new(new_error(
                command,
                format!("{argument} takes a UUID, got {value:?}"),
                code::USAGE_INVALID_VALUE,
                ExitCode::Usage,
                Some(argument),
            )));
        }
        let folder = artifacts(workspace, root, referred).objects;
        let uuids = known.entry(referred).or_insert_with(|| {
            let mut uuids = catalogue_spellings(&folder);
            if *referred == "objective" {
                uuids.extend(signal_spellings(&folder));
            }
            uuids
        });
        let spelled = uuids
            .get(opentide_core::ids::fold_case(value).as_ref())
            .cloned();
        if *referred == "objective" {
            objective_uuid.clone_from(&spelled);
        }
        if spelled.is_none() {
            let what = if *referred == "objective" {
                "objective or signal"
            } else {
                referred
            };
            return Err(Box::new(new_error(
                command,
                format!(
                    "No {what} in {} has uuid {value}",
                    folder_shown(&folder, cx.cwd, root)
                ),
                REFERENCE_NOT_FOUND,
                ExitCode::Usage,
                Some(argument),
            )));
        }
    }
    Ok(objective_uuid)
}

/// What the new object's header says about it.
struct Identity<'a> {
    name: &'a str,
    uuid: &'a str,
    schema_id: &'a str,
    author: Option<&'a str>,
    organisation: Option<&'a (String, String)>,
    objective: Option<&'a str>,
}

/// The values a scaffold fills in, and the fields it asks for.
struct ScaffoldValues {
    values: HashMap<FieldPath, Scalar>,
    wanted: Vec<FieldPath>,
    marked: HashSet<FieldPath>,
    status: Option<String>,
}

/// One platform's block of a rule: the values and fields it starts with.
fn platform_block_values(platform: &str, out: &mut ScaffoldValues) {
    let block = path(&["configurations", platform]);
    let at = |rest: &[&str]| {
        let mut full = block.clone();
        full.extend(rest.iter().map(|part| (*part).to_owned()));
        full
    };
    // Without an INERT status the block's status is a marked
    // placeholder, and the block stays disabled so it never deploys.
    out.values
        .insert(at(&["enabled"]), Scalar::Bool(out.status.is_some()));
    if let Some(status) = &out.status {
        out.values
            .insert(at(&["status"]), Scalar::Text(status.clone()));
    }
    out.wanted.push(block.clone());
    out.wanted.push(at(&["enabled"]));
    // A plugin's platform has a model of its own, and none of these.
    let Some(platform) = PlatformId::parse(platform) else {
        return;
    };
    let extras = extra_keys(platform).iter();
    out.wanted.extend(extras.map(|extra| at(extra)));
    for (rest, value, invented) in known_values(platform) {
        out.values
            .insert(at(rest), Scalar::Text((*value).to_owned()));
        if *invented {
            out.marked.insert(at(rest));
        }
    }
}

/// The values of the new object's header and of its family's fields.
fn scaffold_values(
    args: &NewArgs,
    platforms: &[String],
    inert: Option<String>,
    identity: &Identity<'_>,
    today: String,
) -> ScaffoldValues {
    let family = args.family.as_str();
    let mut out = ScaffoldValues {
        values: HashMap::from([
            (path(&["name"]), Scalar::Text(identity.name.to_owned())),
            (
                path(&["metadata", "uuid"]),
                Scalar::Text(identity.uuid.to_owned()),
            ),
            (
                path(&["metadata", "schema"]),
                Scalar::Text(identity.schema_id.to_owned()),
            ),
            (path(&["metadata", "created"]), Scalar::Date(today.clone())),
            (path(&["metadata", "modified"]), Scalar::Date(today)),
        ]),
        wanted: Vec::new(),
        marked: HashSet::new(),
        status: None,
    };
    if let Some(author) = identity.author {
        out.values.insert(
            path(&["metadata", "author"]),
            Scalar::Text(author.to_owned()),
        );
        out.wanted.push(path(&["metadata", "author"]));
    }
    if let Some((uuid, name)) = identity.organisation {
        out.values.insert(
            path(&["metadata", "organisation", "uuid"]),
            Scalar::Text(uuid.clone()),
        );
        out.values.insert(
            path(&["metadata", "organisation", "name"]),
            Scalar::Text(name.clone()),
        );
        out.wanted.push(path(&["metadata", "organisation"]));
    }
    if family == "rule" {
        // Optional in the model but live in the template: left empty it
        // loads as null, and a deploy reads its alert_severity.
        out.wanted.push(path(&["response"]));
        if let Some(objective) = identity.objective {
            out.values.insert(
                path(&["detection_model"]),
                Scalar::Text(objective.to_owned()),
            );
            out.wanted.push(path(&["detection_model"]));
        }
        out.status = if platforms.is_empty() { None } else { inert };
        for platform in platforms {
            platform_block_values(platform, &mut out);
        }
    }
    if family == "objective" && !args.threats.is_empty() {
        out.values.insert(
            path(&["objective", "threats"]),
            Scalar::List(args.threats.iter().cloned().map(Scalar::Text).collect()),
        );
        out.wanted.push(path(&["objective", "threats"]));
    }
    out
}

/// The template, schema and model a scaffold is filled from.
struct Loaded {
    template: String,
    schema: Value,
    schema_id: String,
    model_root: Value,
    filenames: FilenameConfig,
}

/// Reads `family`'s template and schema, and the file naming the workspace
/// lints.
fn load_scaffold(
    command: &str,
    family: &str,
    paths: &Artifacts,
    filenames: impl FnOnce() -> Result<FilenameConfig, String>,
) -> Result<Loaded, Box<Report>> {
    let (Ok(template), Ok(schema_text)) = (
        std::fs::read_to_string(&paths.template),
        std::fs::read_to_string(&paths.schema),
    ) else {
        return Err(Box::new(Report::error(
            command,
            "the template or the schema cannot be read",
        )));
    };
    let schema: Value = serde_json::from_str(&schema_text).unwrap_or(Value::Null);
    let schema_id = scaffold::template_schema_id(&template).unwrap_or_else(|| {
        identifiers_for_families(&[family])
            .last()
            .map(ToString::to_string)
            .unwrap_or_default()
    });
    let Some(model_schema) = revision_model_schema(&schema_id) else {
        return Err(Box::new(Report::error(
            command,
            format!("unknown schema identifier: {schema_id:?}"),
        )));
    };
    let model_root = model_schema.to_value();
    let filenames = match filenames() {
        Ok(filenames) => filenames,
        Err(error) => {
            return Err(Box::new(new_error(
                command,
                error,
                COMMAND_FAILED,
                ExitCode::Usage,
                None,
            )));
        }
    };
    Ok(Loaded {
        template,
        schema,
        schema_id,
        model_root,
        filenames,
    })
}

/// Fills the template with `values`: the object's text and its placeholders.
fn fill_object(
    loaded: &Loaded,
    values: &ScaffoldValues,
    platforms: &[String],
    family: &str,
    template_path: &str,
) -> (String, Vec<String>) {
    let model = Model::new(&loaded.model_root);
    let fields = collect_fields(&model, &loaded.model_root, &values.wanted, &[]);
    let make_uuid = || uuid::Uuid::new_v4().to_string();
    let filled = fill_template(
        &loaded.template,
        &Fill {
            fields: &fields,
            values: &values.values,
            schema: &loaded.schema,
            model: &model,
            marked: &values.marked,
            make_uuid: &make_uuid,
        },
    );
    let mut text = filled.text;
    if family == "rule" {
        // After filling: fill_template would uncomment the pointer comment.
        text = scaffold::keep_platform_blocks(&text, platforms, template_path);
    }
    (text, filled.placeholders)
}

/// A file `new` would overwrite: say so, and which option named it.
fn already_exists(
    command: &str,
    destination: &Path,
    cx: &Context<'_>,
    root: &Path,
    args: &NewArgs,
) -> Report {
    new_error(
        command,
        format!(
            "{} already exists; new never overwrites a file",
            shown(destination, cx.cwd, root)
        ),
        PATH_EXISTS,
        ExitCode::Failure,
        Some(if args.path.is_some() {
            "--path"
        } else {
            "--name"
        }),
    )
}

/// Writes `text` to a file that does not exist yet, and its folder.
fn write_object(
    command: &str,
    destination: &Path,
    text: &str,
    cx: &Context<'_>,
    root: &Path,
    args: &NewArgs,
) -> Result<(), Box<Report>> {
    if let Some(parent) = destination.parent()
        && let Err(error) = std::fs::create_dir_all(parent)
    {
        return Err(Box::new(not_writable(
            command,
            destination,
            cx,
            root,
            &error,
            args,
        )));
    }
    let written = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(destination)
        .and_then(|mut file| std::io::Write::write_all(&mut file, text.as_bytes()));
    match written {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => Err(Box::new(
            already_exists(command, destination, cx, root, args),
        )),
        Err(error) => Err(Box::new(not_writable(
            command,
            destination,
            cx,
            root,
            &error,
            args,
        ))),
    }
}

/// What a run settles before it writes: the name, the platform blocks, the
/// template and the references.
struct Start {
    name: String,
    inert: Option<String>,
    organisation: OrganisationChoice,
    enabled: Vec<String>,
    platforms: Vec<String>,
    prepared: Prepared,
    objective_uuid: Option<String>,
    loaded: Loaded,
}

/// Settles what `new` writes; a refusal carries the steps taken so far.
fn start(
    args: &NewArgs,
    cx: &Context<'_>,
    command: &str,
    root: &Path,
    options: opentide_workspace::RootOptions,
) -> Result<Start, Box<Report>> {
    let family = args.family.as_str();
    let name = resolve_name(args, cx, command, family)?;
    let workspace = super::open_for(command, options)?;
    let config_tree = workspace.configuration().resolved.tree.clone();
    let config = config_tree.node();
    let typed =
        opentide_compile::config::Config::from_resolved(&workspace.configuration().resolved)
            .map_err(|error| Box::new(super::config_invalid(command, &error)))?;
    let enabled: Vec<String> = enabled_platforms(config)
        .into_iter()
        .map(|(key, _)| key)
        .collect();
    let platforms = pick_platforms(args, cx, command, family, &enabled)?;
    let prepared = prepare_artifacts(command, &workspace, root, family, cx)?;
    let with_steps = |mut report: Box<Report>| {
        report.steps.clone_from(&prepared.steps);
        report
    };
    let objective_uuid =
        resolve_references(args, cx, command, &workspace, root).map_err(with_steps)?;
    let kind = format!("{family}s");
    let loaded = load_scaffold(command, family, &prepared.paths, || {
        parse_lint_config(config.get("lint"))
            .map(|lint| for_kind(&lint.filenames, &kind).clone())
            .map_err(|error| error.0)
    })
    .map_err(with_steps)?;
    Ok(Start {
        name,
        inert: inert_status(&typed),
        organisation: organisation_for(config),
        enabled,
        platforms,
        prepared,
        objective_uuid,
        loaded,
    })
}

/// What the report of a created object is made of.
struct Created<'a> {
    command: &'a str,
    family: &'a str,
    name: &'a str,
    object_uuid: &'a str,
    schema_id: &'a str,
    destination: &'a Path,
    paths: &'a Artifacts,
    root: &'a Path,
    platforms: &'a [String],
    enabled: &'a [String],
    status: Option<&'a str>,
    author: Option<&'a str>,
    organisation: Option<&'a (String, String)>,
    organisation_left_out: &'a str,
    filenames: &'a FilenameConfig,
    generated: &'a [String],
    placeholders: &'a [String],
    shown_path: &'a str,
    in_catalogue: bool,
}

/// The envelope's data for a created object.
fn created_data(created: &Created<'_>) -> Object {
    let mut data = Object::from([
        ("path".into(), Json::str(created.shown_path)),
        (
            "file_path".into(),
            Json::str(dunce_canonical(created.destination).to_string_lossy()),
        ),
        ("uuid".into(), Json::str(created.object_uuid)),
        ("type".into(), Json::str(created.family)),
        ("schema".into(), Json::str(created.schema_id)),
        ("name".into(), Json::str(created.name)),
        (
            "author".into(),
            Json::opt_str(created.author.map(str::to_owned)),
        ),
        (
            "organisation".into(),
            created.organisation.map_or(Json::Null, |(uuid, name)| {
                Json::object([("uuid", Json::str(uuid)), ("name", Json::str(name))])
            }),
        ),
        (
            "platforms".into(),
            Json::Array(created.platforms.iter().map(Json::str).collect()),
        ),
        (
            "placeholders".into(),
            Json::Array(created.placeholders.iter().map(Json::str).collect()),
        ),
    ]);
    if !created.placeholders.is_empty() {
        // A note under the outcome line in the text modes.
        data.insert(
            "detail".into(),
            Json::str(format!(
                "each ends in '{}'; opentide lint lists them",
                scaffold::PLACEHOLDER_MARKER
            )),
        );
    }
    if !created.generated.is_empty() {
        // Not a warning: a step new took, and the checklist printed it.
        data.insert(
            "generated".into(),
            Json::Array(created.generated.iter().map(Json::str).collect()),
        );
    }
    data
}

/// What the created object leaves for its author to do.
fn created_warnings(created: &Created<'_>, cx: &Context<'_>) -> Vec<String> {
    let shown_path = created.shown_path;
    let filenames = created.filenames;
    let mut warnings: Vec<String> = Vec::new();
    if !created.in_catalogue {
        warnings.push(format!(
            "{shown_path} is not directly in {}/, so opentide will not index, validate, share, \
             document or deploy it; move it there",
            folder_shown(&created.paths.objects, cx.cwd, created.root)
        ));
    }
    if created.family == "rule" && !created.platforms.is_empty() && created.status.is_none() {
        warnings.push(
            "No deployment status has strategy INERT, so the new platform blocks are disabled \
             (enabled: false) and their status is a placeholder"
                .to_owned(),
        );
    }
    if let (Some(regex), Some(pattern)) = (&filenames.regex, &filenames.pattern)
        && !regex.is_match(&object_stem(created.destination))
    {
        let file = created
            .destination
            .file_name()
            .map(|file| file.to_string_lossy().into_owned())
            .unwrap_or_default();
        warnings.push(format!(
            "{file} does not match lint.toml {} {pattern}; rename it before opentide lint runs",
            filenames.pattern_key
        ));
    }
    for platform in created.platforms {
        if !created.enabled.contains(platform) {
            warnings.push(format!(
                "{platform} is not enabled in this workspace, so this block will not deploy; \
                 enable it with 'opentide setup platforms --{}'",
                platform.replace('_', "-")
            ));
        }
    }
    // One line for what was left out, not one warning per field.
    let left_out: Vec<(&str, &str)> = [
        (
            "metadata.author",
            "no git user.name is set",
            created.author.is_none(),
        ),
        (
            "metadata.organisation",
            created.organisation_left_out,
            created.organisation.is_none(),
        ),
    ]
    .into_iter()
    .filter(|(_, _, missing)| *missing)
    .map(|(field, reason, _)| (field, reason))
    .collect();
    if !left_out.is_empty() {
        let fields: Vec<&str> = left_out.iter().map(|(field, _)| *field).collect();
        let reasons: Vec<&str> = left_out.iter().map(|(_, reason)| *reason).collect();
        warnings.push(format!(
            "{} left out: {}",
            fields.join(" and "),
            reasons.join("; ")
        ));
    }
    warnings
}

/// The report of an object `new` has written.
fn created_report(
    created: &Created<'_>,
    cx: &Context<'_>,
    steps: Vec<crate::render::progress::Step>,
) -> Report {
    let count = created.placeholders.len();
    let mut message = format!("Created {}", created.shown_path);
    if count > 0 {
        message.push_str(&format!(
            " · {count} placeholder{} to replace",
            if count == 1 { "" } else { "s" }
        ));
    }
    let data = created_data(created);
    let warnings = created_warnings(created, cx);
    let mut report = Report::completed(created.command, data);
    report.outcome.message = message;
    report.outcome.summary = Object::from([
        ("created".into(), Json::Int(1)),
        (
            "placeholders".into(),
            Json::Int(i64::try_from(count).unwrap_or(i64::MAX)),
        ),
    ]);
    if created.in_catalogue {
        // Outside the catalogue, validate --file refuses the file.
        report.next(
            &format!("opentide validate --file {}", created.shown_path),
            "check it",
        );
    }
    report.warnings = warnings;
    report.steps = steps;
    report
}

/// The refusal for a folder that is no workspace, if it is none.
fn missing_workspace(command: &str, root: &Path) -> Option<Report> {
    if is_workspace_root(root) {
        return None;
    }
    // Writing here would make this folder the workspace that every
    // directory below it discovers.
    let mut report = new_error(
        command,
        format!(
            "No workspace at {}: no .opentide/ or objects/ there or above it",
            root.display()
        ),
        WORKSPACE_NOT_FOUND,
        ExitCode::Failure,
        None,
    );
    report.next("opentide setup", "create a workspace first");
    Some(report)
}

/// Where the object is written: `--path`, or a file of the objects folder.
fn destination_of(
    args: &NewArgs,
    cx: &Context<'_>,
    paths: &Artifacts,
    name: &str,
    uuid: &str,
    style: &str,
) -> PathBuf {
    let given_path = args.path.as_deref().map(|path| cx.cwd.join(path));
    target_path(&paths.objects, name, uuid, given_path.as_deref(), style)
}

/// Whether `file` is directly in `folder`.
fn in_folder(file: &Path, folder: &Path) -> bool {
    file.parent()
        .is_some_and(|parent| dunce_canonical(parent) == dunce_canonical(folder))
}

/// `opentide new <family>`.
pub fn run(args: &NewArgs, cx: &Context<'_>) -> Report {
    let family = args.family.as_str();
    let command = format!("new {family}");
    let (shown_root, options) = placement(cx.repo, cx.env, cx.cwd);
    let given = PathBuf::from(&shown_root);
    let root = dunce_canonical(&if given.is_absolute() {
        given
    } else {
        cx.cwd.join(given)
    });
    if let Some(refused) = missing_workspace(&command, &root) {
        return refused;
    }
    let Start {
        name,
        inert,
        organisation:
            OrganisationChoice {
                organisation,
                left_out: organisation_left_out,
            },
        enabled,
        platforms,
        prepared: Prepared {
            paths,
            generated,
            steps,
        },
        objective_uuid,
        loaded,
    } = match start(args, cx, &command, &root, options) {
        Ok(start) => start,
        Err(report) => return *report,
    };
    let with_steps = |mut report: Report, steps: &[crate::render::progress::Step]| {
        report.steps = steps.to_vec();
        report
    };
    let filenames = &loaded.filenames;

    let object_uuid = uuid::Uuid::new_v4().to_string();
    let destination = destination_of(args, cx, &paths, &name, &object_uuid, &filenames.style);
    if destination.exists() {
        return with_steps(
            already_exists(&command, &destination, cx, &root, args),
            &steps,
        );
    }

    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let author = opentide_compile::git::config_value(&root, "user.name", &lookup)
        .filter(|name| !name.is_empty());
    let values = scaffold_values(
        args,
        &platforms,
        inert,
        &Identity {
            name: &name,
            uuid: &object_uuid,
            schema_id: &loaded.schema_id,
            author: author.as_deref(),
            organisation: organisation.as_ref(),
            objective: objective_uuid.as_deref(),
        },
        today(cx.env),
    );
    let (text, placeholders) = fill_object(
        &loaded,
        &values,
        &platforms,
        family,
        &workspace_relative(&paths.template, &root),
    );
    if let Err(report) = write_object(&command, &destination, &text, cx, &root, args) {
        return with_steps(*report, &steps);
    }

    let shown_path = shown(&destination, cx.cwd, &root);
    // The catalogue reads a family's objects from its folder alone, not
    // from a folder below it or elsewhere (`nested_object_file`).
    let in_catalogue = in_folder(&destination, &paths.objects);
    let created = Created {
        command: &command,
        family,
        name: &name,
        object_uuid: &object_uuid,
        schema_id: &loaded.schema_id,
        destination: &destination,
        paths: &paths,
        root: &root,
        platforms: &platforms,
        enabled: &enabled,
        status: values.status.as_deref(),
        author: author.as_deref(),
        organisation: organisation.as_ref(),
        organisation_left_out: &organisation_left_out,
        filenames,
        generated: &generated,
        placeholders: &placeholders,
        shown_path: &shown_path,
        in_catalogue,
    };
    created_report(&created, cx, steps)
}

/// The folder or file cannot be written: say which, and why.
fn not_writable(
    command: &str,
    destination: &Path,
    cx: &Context<'_>,
    root: &Path,
    error: &std::io::Error,
    args: &NewArgs,
) -> Report {
    let reason = error.to_string();
    let reason = reason
        .rsplit_once(" (os error ")
        .map_or(reason.as_str(), |(text, _)| text)
        .to_owned();
    let mut report = new_error(
        command,
        format!(
            "Could not write {}: {reason}",
            shown(destination, cx.cwd, root)
        ),
        PATH_NOT_WRITABLE,
        ExitCode::Failure,
        args.path.is_some().then_some("--path"),
    );
    report.next(
        &format!("opentide explain {PATH_NOT_WRITABLE}"),
        "how to fix it",
    );
    report
}

#[cfg(test)]
mod tests;

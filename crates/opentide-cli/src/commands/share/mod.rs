//! `opentide share` and its `push`, `preview`, `status`, `retract` and
//! `targets` (UC-4.4b, #834): one
//! MISP Event per Tide object, over MISP's REST API
//! (`opentide_connectors::misp`).
//!
//! The run checks its options, loads `sharing.toml` ([`config`]), picks the
//! destinations, reads the catalogue ([`document`]) and runs the engine
//! ([`engine`]); the result's payload holds `preflight` codes for a
//! run stopped before any object, records per object and destination, and
//! the exit status sharing 1.0 defines (0, 1, 2 for authentication or
//! connectivity failures, 3 for a partial run). A secret never reaches the
//! output: every string is redacted with the blocks' keys.

pub mod config;

pub use opentide_connectors::share::{
    Mode, OBJECT_FAMILIES, TLP_ORDER, document, engine, event, ledger,
};

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use opentide_connectors::Environment;
use opentide_connectors::misp::{Misp, MispCallError, MispClient};
use opentide_workspace::Workspace;

use self::config::{Block, Sharing};
use self::engine::{Filters, Record, ShareRun};
use super::result::{ExitCode, Status};
use super::{Block as BodyBlock, Report, USAGE_INVALID_CHOICE, USAGE_INVALID_VALUE, placement};
use crate::env::Env;
use crate::envelope::{Failure, USAGE_EXIT_CODE};
use crate::json::{Json, Object};
use crate::render::glyphs;
use crate::render::outcome::OutcomeKind;
use crate::render::progress::{columns, plural};
use crate::render::text::Text;
use anstyle::{AnsiColor, Style};

/// A share run's options.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the command line's flags, one field each"
)]
#[derive(Clone, Debug)]
pub struct Args {
    /// The subcommand.
    pub mode: Mode,
    /// `--target`.
    pub targets: Vec<String>,
    /// `--uuid`.
    pub uuids: Vec<String>,
    /// `--type`.
    pub types: Vec<String>,
    /// `--file`.
    pub files: Vec<String>,
    /// `--dry-run`.
    pub dry_run: bool,
    /// `--publish` / `--no-publish`.
    pub publish: Option<bool>,
    /// `--workers`.
    pub workers: i64,
    /// `--delete`.
    pub delete: bool,
    /// `--yes`.
    pub yes: bool,
    /// `--changed`.
    pub changed: bool,
    /// `--since`.
    pub since: Option<String>,
}

impl Args {
    /// The run `opentide share [COMMAND]` names. An option typed on `share`
    /// itself, before a subcommand, is that subcommand's: `group_given` says
    /// which were typed there (the subcommands' own come from their structs).
    pub fn from_cli(group: &crate::tree::ShareArgs, group_given: impl Fn(&str) -> bool) -> Args {
        use crate::tree::{ShareCommand as Command, SharePushArgs, ShareSelection, ShareWorkers};
        // What a subcommand does not take is left unset.
        let unset = |selection: &ShareSelection, workers: i64| SharePushArgs {
            selection: selection.clone(),
            dry_run: false,
            publish: crate::tree::Toggle::default(),
            workers: ShareWorkers { workers },
            changed: false,
            since: None,
        };
        let empty = ShareSelection {
            target: Vec::new(),
            uuid: Vec::new(),
            object_type: Vec::new(),
            file: Vec::new(),
        };
        let (mode, own, delete, yes) = match &group.command {
            None => (Mode::Push, group.push.clone(), false, false),
            Some(Command::Push(push)) => (Mode::Push, push.clone(), false, false),
            Some(Command::Preview(preview)) => (
                Mode::Preview,
                unset(&preview.selection, preview.workers.workers),
                false,
                false,
            ),
            Some(Command::Status(status)) => {
                (Mode::Status, unset(&status.selection, 1), false, false)
            }
            Some(Command::Retract(retract)) => (
                Mode::Retract,
                unset(&retract.selection, retract.workers.workers),
                retract.delete,
                retract.yes,
            ),
            Some(Command::Targets(_)) => (Mode::Targets, unset(&empty, 1), false, false),
        };
        let typed = &group.push;
        let group_wins = |id: &str| group.command.is_some() && group_given(id);
        let pick = |id: &str, own: &Vec<String>, typed: &Vec<String>| {
            if group_wins(id) { typed } else { own }.clone()
        };
        // Each of the pair is the group's or the subcommand's alone.
        let typed_last = |id: &str| {
            if group_wins(id) {
                typed.publish
            } else {
                own.publish
            }
            .get()
        };
        let publish = typed_last("publish") == Some(true);
        let no_publish = typed_last("no_publish") == Some(false);
        Args {
            mode,
            targets: pick("target", &own.selection.target, &typed.selection.target),
            uuids: pick("uuid", &own.selection.uuid, &typed.selection.uuid),
            types: pick(
                "object_type",
                &own.selection.object_type,
                &typed.selection.object_type,
            ),
            files: pick("file", &own.selection.file, &typed.selection.file),
            dry_run: if group_wins("dry_run") {
                typed.dry_run
            } else {
                own.dry_run
            },
            publish: match (publish, no_publish) {
                (true, _) => Some(true),
                (_, true) => Some(false),
                _ => None,
            },
            workers: if group_wins("workers") {
                typed.workers.workers
            } else {
                own.workers.workers
            },
            delete,
            yes,
            changed: if group_wins("changed") {
                typed.changed
            } else {
                own.changed
            },
            since: if group_wins("since") {
                typed.since.clone()
            } else {
                own.since.clone()
            },
        }
    }
}

/// Where a share runs.
pub struct Context<'a> {
    /// The command path (`share push`).
    pub command: &'a str,
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// opentide's version.
    pub version: &'a str,
}

/// What replaces a secret (`REDACTION_MARKER`).
pub const REDACTION_MARKER: &str = "[REDACTED]";

const NO_ENABLED_TARGET: &str = "No enabled sharing target";
const NO_TARGET: &str = "No sharing target is configured";
const NO_CHANGED_OBJECTS: &str = "No changed objects to share";
const ADD_TARGET: &str =
    "add a [[misp]] block to .opentide/configurations/sharing.toml (see docs/cli/share.md)";

/// A preflight's message.
fn preflight_message(code: &str) -> &str {
    match code {
        "scope_no_match" => "No sharing target matched the request",
        "api_key_unset" => "An enabled sharing target has no API key",
        "retract_unconfirmed" => "Pass --yes to delete the remote event",
        "organisation_uuid_mismatch" => "The configured organisation does not match the API key",
        "sharing_config" => "sharing.toml failed validation",
        "changed_outside_ci" => {
            "opentide share push --changed runs only in GitHub Actions, GitLab CI, or Azure \
             Pipelines"
        }
        "changed_on_pull_request" => "opentide share push --changed does not run on a pull request",
        "changed_diff" => "Could not calculate the changed objects",
        other => other,
    }
}

/// The payload a run builds: the message, status and exit code, the
/// command's own keys in order, and the parts the envelope takes from it
/// (the failure code, the summary, the kind of outcome, ...).
#[derive(Clone, Debug, Default)]
struct Payload {
    message: String,
    status: String,
    exit_code: i32,
    warnings: Vec<String>,
    data: Object,
    failure_code: Option<String>,
    failure_argument: Option<String>,
    failure_suggestion: Option<String>,
    summary: Object,
    plan: bool,
    outcome: Option<String>,
    /// The rows the text modes print.
    body: Vec<BodyBlock>,
}

impl Payload {
    fn result(message: &str, exit_code: i32, status: &str, warnings: Vec<String>) -> Self {
        Self {
            message: message.to_owned(),
            status: status.to_owned(),
            exit_code,
            warnings,
            ..Self::default()
        }
    }

    fn put(&mut self, key: &str, value: Json) {
        self.data.insert(key.to_owned(), value);
    }

    /// A usage error the run found itself.
    fn usage(message: &str, code: &str, argument: &str) -> Self {
        let mut payload = Self::result(message, USAGE_EXIT_CODE, "failed", Vec::new());
        payload.put("error", Json::str(message));
        payload.failure_code = Some(code.to_owned());
        payload.failure_argument = Some(argument.to_owned());
        payload
    }

    /// A run stopped before any object.
    fn preflight(code: &str, sharing: &Sharing, records: &[Record], message: Option<&str>) -> Self {
        let mut payload = Self::result(
            message.unwrap_or_else(|| preflight_message(code)),
            1,
            "failed",
            sharing.warnings(),
        );
        payload.put("preflight", Json::str(code));
        payload.put("records", records_json(records));
        payload.failure_code = Some(code.to_owned());
        payload
    }

    /// Nothing to do, and that is fine.
    fn quiet(message: &str, sharing: &Sharing) -> Self {
        let mut payload = Self::result(message, 0, "completed", sharing.warnings());
        payload.put("records", Json::Array(Vec::new()));
        payload
    }

    fn with_warnings(mut self, extra: &[String]) -> Self {
        self.warnings.extend(extra.iter().cloned());
        self
    }

    /// Every string with each secret replaced.
    fn redacted(mut self, secrets: &[String]) -> Self {
        if secrets.is_empty() {
            return self;
        }
        let text = |value: &mut String| *value = mask_secrets(value, secrets);
        text(&mut self.message);
        self.warnings.iter_mut().for_each(text);
        for (_, value) in &mut self.data {
            redact_json(value, secrets);
        }
        if let Some(outcome) = &mut self.outcome {
            text(outcome);
        }
        self
    }

    fn report(self, command: &str) -> Report {
        let mut report = Report::completed(command, self.data);
        report.outcome.message = self.message;
        report.outcome.status = Status::from_text(&self.status);
        report.outcome.exit_code = ExitCode::of_service(self.exit_code);
        report.outcome.summary = Object::from_iter(self.summary);
        report.warnings = self.warnings;
        report.body = self.body;
        if self.exit_code != 0 {
            let code = self.failure_code.unwrap_or_else(|| {
                if self.exit_code == USAGE_EXIT_CODE {
                    USAGE_INVALID_VALUE.to_owned()
                } else {
                    super::COMMAND_FAILED.to_owned()
                }
            });
            let mut failure = Failure::new(&code, report.outcome.message.clone());
            failure.argument = self.failure_argument;
            failure.suggestion = self.failure_suggestion;
            report.outcome.failure = Some(failure);
        }
        if self.plan {
            report.outcome_kind = Some(OutcomeKind::Plan);
        }
        report.outcome_line = self.outcome;
        report
    }
}

/// `text` with each secret replaced by [`REDACTION_MARKER`]: every byte an
/// occurrence of a secret covers is masked, those that overlap one another as
/// one (`opentide_core::mask`, proved, #2632). The sequential replace that
/// was here left `CDEFGH` of `ABCDEFGH` when `12345678AB` was replaced first.
fn mask_secrets(text: &str, secrets: &[String]) -> String {
    let secrets: Vec<&str> = secrets.iter().map(String::as_str).collect();
    opentide_core::mask::mask_secrets(text, &secrets, REDACTION_MARKER)
}

fn redact_json(value: &mut Json, secrets: &[String]) {
    match value {
        Json::Str(text) => *text = mask_secrets(text, secrets),
        Json::Array(items) => items.iter_mut().for_each(|item| redact_json(item, secrets)),
        Json::Object(members) => members
            .iter_mut()
            .for_each(|(_, item)| redact_json(item, secrets)),
        _ => {}
    }
}

fn records_json(records: &[Record]) -> Json {
    Json::Array(records.iter().map(Record::to_json).collect())
}

/// Runs one share command.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    payload(args, cx).report(cx.command)
}

fn payload(args: &Args, cx: &Context<'_>) -> Payload {
    if args.since.is_some() && !args.changed {
        return Payload::usage(
            "--since needs --changed",
            crate::envelope::code::USAGE_MISSING_OPTION,
            "--changed",
        );
    }
    if args
        .since
        .as_deref()
        .is_some_and(|since| since.trim().is_empty())
    {
        return Payload::usage(
            "--since needs a commit SHA or ref",
            USAGE_INVALID_VALUE,
            "--since",
        );
    }
    if args.workers < 1 {
        return Payload::usage(
            "workers must be at least 1",
            USAGE_INVALID_VALUE,
            "--workers",
        );
    }
    let mut unknown: Vec<&String> = args
        .types
        .iter()
        .filter(|kind| !OBJECT_FAMILIES.contains(&kind.as_str()))
        .collect();
    unknown.sort();
    unknown.dedup();
    if !unknown.is_empty() {
        let listed: Vec<&str> = unknown.iter().map(|kind| kind.as_str()).collect();
        return Payload::usage(
            &format!(
                "Unknown object type(s): {}. Choose threat, objective, or rule.",
                listed.join(", ")
            ),
            USAGE_INVALID_CHOICE,
            "--type",
        );
    }
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match super::open_for("share", options) {
        Ok(workspace) => workspace,
        Err(refused) => {
            // A TOML file that does not parse keeps `config_parse`.
            let (code, message, diagnostics) = super::refusal_parts(&refused);
            let mut payload = Payload::result(&message, 1, "failed", Vec::new());
            payload.failure_code = Some(code);
            if let Some(diagnostics) = diagnostics {
                payload.put("diagnostics", diagnostics);
            }
            return payload;
        }
    };
    let sharing = config::load(&workspace, cx.env);
    let secrets = sharing.secrets();
    shared(args, cx, &workspace, &sharing).redacted(&secrets)
}

/// The refusal for a sharing configuration with errors.
fn config_failure(sharing: &Sharing) -> Payload {
    let mut payload = Payload::result(
        preflight_message("sharing_config"),
        1,
        "failed",
        sharing.warnings(),
    );
    payload.put("preflight", Json::str("sharing_config"));
    payload.put(
        "issues",
        Json::Array(
            sharing
                .errors()
                .iter()
                .map(|issue| Json::str(&issue.message))
                .collect(),
        ),
    );
    payload
}

/// The refusal of `--changed` outside a push CI run: not on CI, or on a
/// pull request.
fn changed_refusal(args: &Args, cx: &Context<'_>, sharing: &Sharing) -> Option<Payload> {
    let env_get = |name: &str| cx.env.get(name).map(str::to_owned);
    let ci = opentide_compile::git::ci(&env_get);
    let problem = if ci == opentide_compile::git::Ci::Local {
        args.since.is_none().then_some("changed_outside_ci")
    } else if opentide_compile::git::is_change_request(ci, &env_get) {
        Some("changed_on_pull_request")
    } else {
        None
    };
    problem.map(|problem| Payload::preflight(problem, sharing, &[], None))
}

/// The usage error for a `--target` that is not configured.
fn unknown_target(args: &Args, sharing: &Sharing) -> Option<Payload> {
    let names: Vec<&str> = sharing
        .blocks
        .iter()
        .map(|block| block.name.as_str())
        .collect();
    let missing = args
        .targets
        .iter()
        .find(|name| !names.contains(&name.as_str()))?;
    let listed = if names.is_empty() {
        "none configured".to_owned()
    } else {
        names.join(", ")
    };
    let mut payload = Payload::usage(
        &format!(
            "Unknown sharing target {}. Configured targets: {listed}.",
            opentide_schema::configuration::repr::quote(missing)
        ),
        USAGE_INVALID_CHOICE,
        "--target",
    );
    payload.put("preflight", Json::str("scope_no_match"));
    payload.put("records", Json::Array(Vec::new()));
    payload.warnings = sharing.warnings();
    payload.failure_suggestion =
        opentide_core::suggest::closest(missing, names.iter().copied()).map(str::to_owned);
    Some(payload)
}

/// What a run that selects no destination answers.
fn no_destination(args: &Args, sharing: &Sharing) -> Payload {
    if args.changed && args.mode == Mode::Push && args.targets.is_empty() {
        return Payload::quiet(NO_ENABLED_TARGET, sharing);
    }
    if sharing.blocks.is_empty() {
        let mut payload = Payload::preflight("scope_no_match", sharing, &[], Some(NO_TARGET));
        payload.put("advice", Json::str(ADD_TARGET));
        return payload;
    }
    Payload::preflight("scope_no_match", sharing, &[], None)
}

fn shared(args: &Args, cx: &Context<'_>, workspace: &Workspace, sharing: &Sharing) -> Payload {
    if !sharing.errors().is_empty() {
        return config_failure(sharing);
    }
    if args.mode == Mode::Targets {
        return targets_payload(sharing);
    }
    if args.changed
        && args.mode == Mode::Push
        && let Some(payload) = changed_refusal(args, cx, sharing)
    {
        return payload;
    }
    let effective = if args.dry_run && args.mode == Mode::Push {
        Mode::Preview
    } else {
        args.mode
    };
    if let Some(payload) = unknown_target(args, sharing) {
        return payload;
    }
    let Some(selected) = select_blocks(&sharing.blocks, &args.targets) else {
        return no_destination(args, sharing);
    };
    let documents = document::catalogue(workspace);
    let nested: Vec<String> = super::generate::nested_warning(workspace)
        .into_iter()
        .collect();
    let mut filters = filters(workspace.root(), &args.uuids, &args.types, &args.files);
    if args.changed && args.mode == Mode::Push {
        match changed_files(workspace, cx, args.since.as_deref(), filters.as_ref()) {
            Ok(Some(changed)) => filters = Some(changed),
            Ok(None) => return Payload::quiet(NO_CHANGED_OBJECTS, sharing).with_warnings(&nested),
            Err((message, exit_code)) => {
                let mut payload = Payload::preflight("changed_diff", sharing, &[], Some(&message));
                if exit_code == USAGE_EXIT_CODE {
                    // A wrong OPENTIDE_PUSH_BASE is a usage error.
                    payload.exit_code = exit_code;
                    payload.failure_code = Some("usage_error".to_owned());
                }
                return payload.with_warnings(&nested);
            }
        }
    }
    let ledger = match ledger::Ledger::load(&ledger::path(workspace.root())) {
        Ok(ledger) => ledger,
        Err(error) => {
            let message = format!(
                "Could not read the sharing ledger .opentide/states/sharing.jsonl: {error}"
            );
            return Payload::preflight("command_failed", sharing, &[], Some(&message))
                .with_warnings(&nested);
        }
    };
    let mut validator = None;
    if effective == Mode::Push {
        validator = Some(engine::Validator::new(workspace, &documents));
    }
    let factory = |block: &Block| -> Result<Box<dyn Misp>, MispCallError> {
        let key = block.resolved_api_key().ok_or_else(|| {
            MispCallError::new(
                opentide_connectors::misp::Kind::Other,
                "api_key_unset",
                None,
            )
        })?;
        let environment = Environment::from_pairs(cx.env.iter());
        MispClient::new(
            &block.name,
            &block.url,
            key,
            block.verify_ssl,
            &environment,
            cx.proxy,
            cx.version,
        )
        .map(|client| Box::new(client) as Box<dyn Misp>)
    };
    let outcome = engine::run(
        &documents,
        &selected,
        &engine::Options {
            mode: effective,
            filters: filters.as_ref(),
            publish: args.publish,
            workers: usize::try_from(args.workers).unwrap_or(1),
            delete: args.delete,
            confirmed: args.yes,
            validator: validator.as_ref(),
            stamp: crate::app::utc_now().0,
        },
        ledger,
        &factory,
    );
    let names = object_names(workspace);
    from_run(&outcome, sharing, effective, &names).with_warnings(&nested)
}

/// The destinations the run uses; `None` is
/// `scope_no_match`.
fn select_blocks(blocks: &[Block], targets: &[String]) -> Option<Vec<Block>> {
    if !targets.is_empty() {
        let mut chosen: Vec<Block> = Vec::new();
        for name in targets {
            let block = blocks.iter().find(|block| &block.name == name)?;
            if !block.enabled {
                return None;
            }
            if !chosen.iter().any(|seen| seen.name == block.name) {
                chosen.push(block.clone());
            }
        }
        return Some(chosen);
    }
    let enabled: Vec<Block> = blocks
        .iter()
        .filter(|block| block.enabled)
        .cloned()
        .collect();
    (!enabled.is_empty()).then_some(enabled)
}

/// Narrows `filters` to the push's diff, read up to the checkout's HEAD:
/// the diff starts where the production deploy's starts,
/// or at `since`. `Ok(None)` when the diff selects nothing; the error is the
/// message of the `changed_diff` preflight.
fn changed_files(
    workspace: &Workspace,
    cx: &Context<'_>,
    since: Option<&str>,
    filters: Option<&Filters>,
) -> Result<Option<Filters>, (String, i32)> {
    let root = workspace.root();
    let env_get = |name: &str| cx.env.get(name).map(str::to_owned);
    let changed = opentide_compile::git::changed_through_head(
        &document::resolve(root),
        cx.cwd,
        &env_get,
        since,
    )
    .map_err(|error| {
        let exit_code = error.exit_code();
        let text = match error {
            // Its own words, not deploy's advice.
            opentide_compile::git::GitError::MissingCheckout(searched) => format!(
                "no .git was found from {}",
                document::resolve(&searched).display()
            ),
            opentide_compile::git::GitError::Failed(message)
            | opentide_compile::git::GitError::PushBase(message)
            | opentide_compile::git::GitError::Refused(message) => message,
        };
        let text = text.trim().to_owned();
        if text.is_empty() {
            (preflight_message("changed_diff").to_owned(), exit_code)
        } else {
            (text, exit_code)
        }
    })?;
    let directories = object_directories(workspace);
    let mut paths = direct_object_files(root, &changed, &directories);
    if let Some(filters) = filters {
        if let Some(files) = &filters.files {
            paths.retain(|path| files.contains(path));
        }
        if let Some(types) = &filters.types {
            let allowed: Vec<&PathBuf> = types
                .iter()
                .filter_map(|kind| {
                    directories
                        .iter()
                        .find(|(family, _)| family == kind)
                        .map(|(_, dir)| dir)
                })
                .collect();
            paths.retain(|path| {
                path.parent()
                    .is_some_and(|parent| allowed.iter().any(|dir| *dir == parent))
            });
        }
        if let Some(uuids) = &filters.uuids {
            paths.retain(|path| {
                std::fs::read(path).is_ok_and(|raw| {
                    document::load(&raw, Some(path.clone()))
                        .uuid()
                        .is_some_and(|uuid| uuids.iter().any(|wanted| wanted == uuid))
                })
            });
        }
    }
    if paths.is_empty() {
        return Ok(None);
    }
    Ok(Some(Filters {
        uuids: filters.and_then(|filters| filters.uuids.clone()),
        types: filters.and_then(|filters| filters.types.clone()),
        files: Some(paths),
    }))
}

/// The object folder of each family sharing knows, resolved.
fn object_directories(workspace: &Workspace) -> Vec<(String, PathBuf)> {
    let configuration = workspace.configuration();
    OBJECT_FAMILIES
        .iter()
        .filter_map(|family| {
            configuration
                .folder(family)
                .map(|dir| ((*family).to_owned(), document::resolve(dir)))
        })
        .collect()
}

/// The changed paths that are object files directly in an object folder,
/// each once, resolved: a relative path is read from the workspace root.
fn direct_object_files(
    workspace: &Path,
    changed: &[String],
    directories: &[(String, PathBuf)],
) -> Vec<PathBuf> {
    let mut selected: Vec<PathBuf> = Vec::new();
    for raw in changed {
        if raw.is_empty() {
            continue;
        }
        let path = PathBuf::from(raw);
        let path = if path.is_absolute() {
            path
        } else {
            workspace.join(path)
        };
        let resolved = document::resolve(&path);
        let named = resolved
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(opentide_workspace::discover::is_object_file_name);
        let in_folder = resolved
            .parent()
            .is_some_and(|parent| directories.iter().any(|(_, dir)| dir == parent));
        if !named || !in_folder || !resolved.is_file() || selected.contains(&resolved) {
            continue;
        }
        selected.push(resolved);
    }
    selected
}

/// The filters the run's options make; `None` when none narrows.
fn filters(
    workspace: &Path,
    uuids: &[String],
    types: &[String],
    files: &[String],
) -> Option<Filters> {
    if uuids.is_empty() && types.is_empty() && files.is_empty() {
        return None;
    }
    let files = (!files.is_empty()).then(|| {
        files
            .iter()
            .map(|item| {
                let path = PathBuf::from(item);
                let path = if path.is_absolute() {
                    path
                } else {
                    workspace.join(path)
                };
                document::resolve(&path)
            })
            .collect()
    });
    Some(Filters {
        uuids: (!uuids.is_empty()).then(|| uuids.to_vec()),
        types: (!types.is_empty()).then(|| types.to_vec()),
        files,
    })
}

/// The objects' names by UUID.
fn object_names(workspace: &Workspace) -> BTreeMap<String, String> {
    let mut names = BTreeMap::new();
    for family in workspace.index().objects.values() {
        for (uuid, object) in family {
            if let Some(name) = object
                .root()
                .and_then(|root| root.get("name"))
                .and_then(|name| name.as_str())
                .filter(|name| !name.is_empty())
            {
                names.insert(uuid.clone(), name.to_owned());
            }
        }
    }
    names
}

/// `share targets`' payload.
fn targets_payload(sharing: &Sharing) -> Payload {
    let rows: Vec<Json> = sharing
        .blocks
        .iter()
        .map(|block| {
            Json::object([
                ("integration", Json::str(config::INTEGRATION_MISP)),
                ("name", Json::str(&block.name)),
                ("enabled", Json::Bool(block.enabled)),
                ("max_tlp", Json::str(&block.max_tlp)),
                ("url", Json::str(&block.url)),
            ])
        })
        .collect();
    let count = rows.len();
    let mut payload = Payload::result(
        &format!(
            "{count} sharing target{}",
            if count == 1 { "" } else { "s" }
        ),
        0,
        "completed",
        sharing.warnings(),
    );
    payload.put("targets", Json::Array(rows));
    if count == 0 {
        payload.status = "skipped".into();
        payload.outcome = Some(NO_TARGET.to_owned());
        payload.put("advice", Json::str(ADD_TARGET));
    } else {
        let (bold, dim) = (Style::new().bold(), Style::new().dimmed());
        let rows: Vec<Vec<Text>> = sharing
            .blocks
            .iter()
            .map(|block| {
                vec![
                    Text::styled(&block.name, &bold),
                    Text::styled(config::INTEGRATION_MISP, &dim),
                    Text::styled(if block.enabled { "enabled" } else { "disabled" }, &dim),
                    Text::styled(&format!("max TLP {}", block.max_tlp), &dim),
                    Text::styled(&block.url, &dim),
                ]
            })
            .collect();
        payload.body = vec![BodyBlock::Hanging(
            columns(&rows, 2, 0, &[])
                .into_iter()
                .map(|line| (line, 2))
                .collect(),
        )];
    }
    payload
}

/// The word a record's action counts under.
fn action_word(action: &str) -> &str {
    match action {
        "created" => "new",
        "skipped_tlp" | "skipped_status" | "skipped_type" => "skipped",
        other => other,
    }
}

/// `Shared 4 objects to misp-prod · 3 new, 1 updated`, and the counts
/// behind it (`share_outcome`).
fn share_outcome(mode: Mode, records: &[Record]) -> (String, Object) {
    let mut targets: Vec<&str> = records
        .iter()
        .map(|record| record.target.as_str())
        .collect();
    targets.sort_unstable();
    targets.dedup();
    let targets = if targets.is_empty() {
        "no target".to_owned()
    } else {
        targets.join(", ")
    };
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for record in records {
        *counts.entry(action_word(&record.action)).or_default() += 1;
    }
    let mut sent: Vec<&str> = records
        .iter()
        .filter(|record| matches!(record.action.as_str(), "created" | "updated" | "retracted"))
        .map(|record| record.object_uuid.as_str())
        .collect();
    sent.sort_unstable();
    sent.dedup();
    let done = sent.len();
    let objects = plural(done, "object", None);
    let mut lead = match mode {
        Mode::Push => format!("Shared {objects} to {targets}"),
        Mode::Preview => format!("Would share {objects} to {targets}"),
        Mode::Retract => format!("Retracted {objects} from {targets}"),
        _ => {
            let mut all: Vec<&str> = records
                .iter()
                .map(|record| record.object_uuid.as_str())
                .collect();
            all.sort_unstable();
            all.dedup();
            // Status compares each object with the local ledger only: nothing
            // says an object is on the target. `to create` counts the objects
            // the ledger has no line for (#1661).
            format!(
                "Status of {} for {targets}",
                plural(all.len(), "object", None)
            )
        }
    };
    if done == 0
        && !records.is_empty()
        && matches!(mode, Mode::Push | Mode::Preview | Mode::Retract)
    {
        lead = if mode == Mode::Retract {
            "Nothing to retract".to_owned()
        } else {
            "Nothing to share".to_owned()
        };
    }
    let order = [
        "new",
        "updated",
        "unchanged",
        "retracted",
        "skipped",
        "failed",
    ];
    let facts: Vec<String> = order
        .iter()
        .filter_map(|word| {
            counts.get(word).filter(|count| **count > 0).map(|count| {
                let said = match (mode, *word) {
                    (Mode::Status, "new") => "to create",
                    (Mode::Status, "updated") => "to update",
                    (_, said) => said,
                };
                format!("{count} {said}")
            })
        })
        .collect();
    let mut summary = Object::from([("objects".into(), Json::from(done))]);
    for word in order {
        summary.insert(
            word.into(),
            Json::from(counts.get(word).copied().unwrap_or(0)),
        );
    }
    let message = if facts.is_empty() {
        lead
    } else {
        format!("{lead} · {}", facts.join(", "))
    };
    (message, summary)
}

/// The payload of a run that reached the engine.
fn from_run(
    outcome: &ShareRun,
    sharing: &Sharing,
    mode: Mode,
    names: &BTreeMap<String, String>,
) -> Payload {
    if let Some(preflight) = &outcome.preflight {
        let mut payload = Payload::preflight(preflight, sharing, &outcome.records, None);
        payload.body = rows(&outcome.records, Rows::Done, names);
        return payload;
    }
    let code = outcome.exit_code();
    let failed = code != 0;
    let (message, summary) = share_outcome(mode, &outcome.records);
    let mut payload = Payload::result(
        &message,
        code,
        if failed { "failed" } else { "completed" },
        sharing.warnings(),
    );
    payload.put("records", records_json(&outcome.records));
    payload.summary = summary;
    if failed {
        payload.failure_code = Some(
            match code {
                2 => "share_unreachable",
                3 => "share_partial",
                _ => "share_failed",
            }
            .to_owned(),
        );
    } else if mode == Mode::Preview {
        payload.plan = true;
    }
    // A preview sends nothing, with or without a failure: its rows always
    // use the planned words and the dry-run note, even when a failure makes
    // the run a result rather than a plan. Status sends
    // nothing either: its rows compare each object with the local ledger
    // (#1661).
    let words = if payload.plan || mode == Mode::Preview {
        Rows::Preview
    } else if mode == Mode::Status {
        Rows::Status
    } else {
        Rows::Done
    };
    payload.body = rows(&outcome.records, words, names);
    payload
}

/// A record's glyph, labels and style.
fn row_style(action: &str) -> (&'static str, &str, &str, Style) {
    match action {
        "created" => (
            "+",
            "create",
            "created",
            AnsiColor::Green.on_default().bold(),
        ),
        "updated" => (
            "~",
            "update",
            "updated",
            AnsiColor::Yellow.on_default().bold(),
        ),
        "unchanged" => (
            glyphs::SKIP,
            "unchanged",
            "unchanged",
            Style::new().dimmed(),
        ),
        "retracted" => (
            "×",
            "retract",
            "retracted",
            AnsiColor::Red.on_default().bold(),
        ),
        "skipped_tlp" | "skipped_status" | "skipped_type" => {
            (glyphs::SKIP, "skip", "skipped", Style::new().dimmed())
        }
        "failed" => (
            glyphs::FAILED,
            "fail",
            "failed",
            AnsiColor::Red.on_default().bold(),
        ),
        other => (glyphs::SKIP, other, other, Style::new().dimmed()),
    }
}

/// Why an object was skipped, in words.
fn skip_reason(reason: &str) -> String {
    match reason {
        "max_tlp" => "TLP above max_tlp".to_owned(),
        "object_type" => "type not shared".to_owned(),
        "rule_status" => "status not shared".to_owned(),
        other => other.replace('_', " "),
    }
}

/// Which words a share's rows use.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rows {
    /// What a run did: `created`, `updated`, ...
    Done,
    /// What a push would do, in a preview: `create`, `update`, ...
    Preview,
    /// Each object compared with the local ledger (`share status`): `create`
    /// where the ledger has no line for it, `update` where its content
    /// changed since. Not a prediction of a push, which `share preview` is.
    Status,
}

/// The records as plan rows, by destination.
fn rows(records: &[Record], words: Rows, names: &BTreeMap<String, String>) -> Vec<BodyBlock> {
    let planned_words = words != Rows::Done;
    let mut targets: Vec<(&str, Vec<&Record>)> = Vec::new();
    for record in records {
        match targets.iter_mut().find(|(name, _)| *name == record.target) {
            Some((_, members)) => members.push(record),
            None => targets.push((&record.target, vec![record])),
        }
    }
    let (bold, dim) = (Style::new().bold(), Style::new().dimmed());
    let mut body = Vec::new();
    for (target, members) in targets {
        let mut title = Text::styled(target, &bold);
        let note = match words {
            Rows::Done => None,
            Rows::Preview => Some("dry run, nothing is sent"),
            Rows::Status => Some("local ledger, no remote call"),
        };
        if let Some(note) = note {
            title.append(&format!(" {} {note}", glyphs::SEPARATOR), &bold.dimmed());
        }
        body.push(BodyBlock::Hanging(vec![(title, 0)]));
        let lines: Vec<Vec<Text>> = members
            .iter()
            .map(|record| {
                let (mark, planned, done, style) = row_style(&record.action);
                let why = record
                    .reason
                    .as_deref()
                    .map(skip_reason)
                    .unwrap_or_default();
                vec![
                    Text::styled(
                        &format!("{mark} {}", if planned_words { planned } else { done }),
                        &style,
                    ),
                    Text::styled(
                        names
                            .get(&record.object_uuid)
                            .map_or(record.object_uuid.as_str(), String::as_str),
                        &bold,
                    ),
                    Text::styled(&super::deploy::short_uuid(&record.object_uuid), &dim),
                    Text::styled(&why, &dim),
                ]
            })
            .collect();
        body.push(BodyBlock::Hanging(
            columns(&lines, 2, 2, &[])
                .into_iter()
                .map(|line| (line, 6))
                .collect(),
        ));
        body.push(BodyBlock::Hanging(vec![(Text::plain(""), 0)]));
    }
    body
}

#[cfg(test)]
mod from_cli_tests {
    use clap::Parser as _;

    use std::collections::BTreeMap;

    use super::engine::Record;
    use super::{Args, BodyBlock, Mode, Rows, rows, share_outcome};
    use crate::render::text::Colour;
    use crate::tree::{Cli, RootCommand};

    /// `args` as `Args::from_cli` reads them; `group` names the options
    /// typed on `share` itself, before its subcommand.
    fn parse(words: &[&str], group: &[&str]) -> Args {
        let words = std::iter::once("opentide").chain(words.iter().copied());
        match Cli::try_parse_from(words).map(|cli| cli.command) {
            Ok(Some(RootCommand::Share(share))) => Args::from_cli(&share, |id| group.contains(&id)),
            other => panic!("not a share command: {other:?}"),
        }
    }

    #[test]
    fn the_bare_group_is_a_push_with_its_own_options() {
        let args = parse(
            &["share", "--target", "a", "--dry-run", "--workers", "4"],
            &["target", "dry_run", "workers"],
        );
        assert_eq!(args.mode, Mode::Push);
        assert_eq!(args.targets, ["a"]);
        assert!(args.dry_run);
        assert_eq!(args.workers, 4);
        assert_eq!(args.publish, None);
    }

    #[test]
    fn an_option_typed_before_the_subcommand_is_the_subcommands() {
        let args = parse(
            &["share", "--target", "a", "--workers", "3", "preview"],
            &["target", "workers"],
        );
        assert_eq!(args.mode, Mode::Preview);
        assert_eq!(args.targets, ["a"]);
        assert_eq!(args.workers, 3);
    }

    #[test]
    fn what_narrows_a_push_is_the_subcommands_when_typed_before_it() {
        let dry = parse(&["share", "--dry-run", "push"], &["dry_run"]);
        assert!(dry.dry_run && !dry.changed);
        let changed = parse(
            &["share", "--changed", "--since", "abc123", "push"],
            &["changed", "since"],
        );
        assert!(changed.changed && !changed.dry_run);
        assert_eq!(changed.since.as_deref(), Some("abc123"));
    }

    #[test]
    fn a_subcommand_takes_its_own_options_and_leaves_the_rest_unset() {
        let args = parse(
            &["share", "retract", "--uuid", "u", "--delete", "--yes"],
            &[],
        );
        assert_eq!(args.mode, Mode::Retract);
        assert_eq!(args.uuids, ["u"]);
        assert!(args.delete && args.yes);
        assert_eq!(args.workers, 1);
        assert!(!args.dry_run && !args.changed && args.since.is_none());
        let status = parse(&["share", "status"], &[]);
        assert_eq!(status.mode, Mode::Status);
        assert_eq!(status.workers, 1);
    }

    #[test]
    fn publish_and_no_publish_each_come_from_where_they_were_typed() {
        // `--no-publish` before `push` and `--publish` after it: each is read
        // from where it was typed, and `--publish` is looked at first.
        let args = parse(
            &["share", "--no-publish", "push", "--publish"],
            &["no_publish"],
        );
        assert_eq!(args.publish, Some(true));
        let args = parse(&["share", "push", "--no-publish"], &[]);
        assert_eq!(args.publish, Some(false));
        assert_eq!(parse(&["share", "push"], &[]).publish, None);
    }

    #[test]
    fn publish_is_read_as_its_two_flags_were_for_every_spelling() {
        // #1967: `--publish` / `--no-publish` typed on the group, on `push`,
        // or both, in every spelling clap accepts, give what the two
        // booleans gave: `--publish` from where it was looked for first,
        // then `--no-publish` from where it was.
        use crate::tree::Publish;
        use crate::tree::toggle::Pair as _;
        use crate::tree::toggle::spellings::SPELLINGS;
        use clap::FromArgMatches as _;
        let flags = |typed: &[bool]| -> Vec<String> {
            typed
                .iter()
                .map(|on| {
                    format!(
                        "--{}",
                        if *on {
                            Publish::ON_LONG
                        } else {
                            Publish::OFF_LONG
                        }
                    )
                })
                .collect()
        };
        for (group, _) in SPELLINGS {
            for (push, _) in SPELLINGS {
                let line: Vec<String> = ["opentide", "share"]
                    .into_iter()
                    .map(str::to_owned)
                    .chain(flags(group))
                    .chain(["push".to_owned()])
                    .chain(flags(push))
                    .collect();
                let matches = crate::catalog::root().try_get_matches_from(&line).unwrap();
                let share_matches = matches.subcommand_matches("share").unwrap();
                let given = |id: &str| {
                    share_matches.value_source(id) == Some(clap::parser::ValueSource::CommandLine)
                };
                let Ok(Some(RootCommand::Share(share))) =
                    Cli::from_arg_matches(&matches).map(|cli| cli.command)
                else {
                    panic!("not a share command: {line:?}");
                };
                let args = Args::from_cli(&share, given);
                // The two booleans: each true when its flag was typed last
                // where it is read from.
                let last = |typed: &[bool], on: bool| typed.last() == Some(&on);
                let publish = if given("publish") {
                    last(group, true)
                } else {
                    last(push, true)
                };
                let no_publish = if given("no_publish") {
                    last(group, false)
                } else {
                    last(push, false)
                };
                let want = match (publish, no_publish) {
                    (true, _) => Some(true),
                    (_, true) => Some(false),
                    _ => None,
                };
                assert_eq!(args.publish, want, "{line:?}");
            }
        }
    }

    fn record(uuid: &str, action: &str) -> Record {
        Record {
            object_uuid: uuid.to_owned(),
            target: "misp-prod".to_owned(),
            action: action.to_owned(),
            remote_event_uuid: None,
            remote_event_id: None,
            reason: None,
            notes: Vec::new(),
            kind: None,
        }
    }

    fn plain(body: &[BodyBlock]) -> String {
        body.iter()
            .flat_map(|block| match block {
                BodyBlock::Hanging(lines) => lines
                    .iter()
                    .map(|(line, _)| line.render(Colour::None, false))
                    .collect(),
                _ => Vec::new(),
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// #1661: `share status` reads the ledger only, so an object with no
    /// ledger line is one a push would create, never one already created on
    /// the target.
    #[test]
    fn status_never_says_an_unshared_object_was_created() {
        let records = [record("a", "created"), record("b", "updated")];
        let (message, _) = share_outcome(Mode::Status, &records);
        assert_eq!(
            message,
            "Status of 2 objects for misp-prod · 1 to create, 1 to update"
        );
        let body = plain(&rows(&records, Rows::Status, &BTreeMap::new()));
        assert!(body.contains("local ledger, no remote call"), "{body}");
        assert!(body.contains("+ create"), "{body}");
        assert!(body.contains("~ update"), "{body}");
        assert!(!body.contains("created"), "{body}");
        // A push still says what it did.
        let (message, _) = share_outcome(Mode::Push, &records);
        assert_eq!(message, "Shared 2 objects to misp-prod · 1 new, 1 updated");
        let body = plain(&rows(&records, Rows::Done, &BTreeMap::new()));
        assert!(body.contains("+ created"), "{body}");
    }
}

#[cfg(test)]
mod mask_tests {
    use super::{Json, Object, Payload, REDACTION_MARKER, mask_secrets, redact_json};

    fn secrets(values: &[&str]) -> Vec<String> {
        values.iter().map(|value| (*value).to_owned()).collect()
    }

    #[test]
    fn secrets_that_overlap_are_masked_whole() {
        // The sequential replace left `CDEFGH` of `ABCDEFGH` once
        // `12345678AB` was replaced first (#2632).
        let masked = mask_secrets("12345678ABCDEFGH", &secrets(&["12345678AB", "ABCDEFGH"]));
        assert_eq!(masked, REDACTION_MARKER);
    }

    #[test]
    fn secrets_in_any_order_are_masked_whole() {
        // The configuration lists secrets in no order: a shorter one first
        // left the longer one's tail in clear.
        let masked = mask_secrets("x abcdef y", &secrets(&["abc", "abcdef"]));
        assert_eq!(masked, format!("x {REDACTION_MARKER} y"));
        let masked = mask_secrets("abcdef", &secrets(&["cdef", "abcd"]));
        assert_eq!(masked, REDACTION_MARKER);
    }

    #[test]
    fn a_mask_never_re_forms_a_secret() {
        // `zz` masked after `tok` made `tok[RED`, a secret.
        let masked = mask_secrets("tokzz", &secrets(&["tok[RED", "zz"]));
        assert!(!masked.contains("tok[RED"), "{masked}");
    }

    fn object(members: Vec<(&str, Json)>) -> Json {
        let mut object = Object::new();
        for (key, value) in members {
            object.put(key.to_owned(), value);
        }
        Json::Object(object)
    }

    #[test]
    fn redact_json_masks_a_string_however_deep_it_sits() {
        // A secret in the JSON a share run prints must not reach the output:
        // in a string, in an array's elements and in an object's members,
        // nested; what is not a string is left as it is.
        let marked = format!("key={REDACTION_MARKER}");
        let mut value = object(vec![
            ("token", Json::str("key=s3cret")),
            (
                "list",
                Json::Array(vec![
                    Json::str("s3cret"),
                    Json::Int(7),
                    object(vec![
                        ("inner", Json::str("a s3cret b")),
                        ("flag", Json::Bool(true)),
                    ]),
                ]),
            ),
            ("none", Json::Null),
        ]);
        redact_json(&mut value, &secrets(&["s3cret"]));
        let expected = object(vec![
            ("token", Json::str(marked)),
            (
                "list",
                Json::Array(vec![
                    Json::str(REDACTION_MARKER),
                    Json::Int(7),
                    object(vec![
                        ("inner", Json::str(format!("a {REDACTION_MARKER} b"))),
                        ("flag", Json::Bool(true)),
                    ]),
                ]),
            ),
            ("none", Json::Null),
        ]);
        assert_eq!(value, expected);
    }

    #[test]
    fn a_payload_masks_secrets_in_its_data() {
        let mut payload = Payload::default();
        payload.put("error", Json::str("denied for s3cret"));
        let payload = payload.redacted(&secrets(&["s3cret"]));
        assert_eq!(
            payload.data.get("error"),
            Some(&Json::str(format!("denied for {REDACTION_MARKER}")))
        );
    }

    #[test]
    fn a_payload_result_carries_its_message_status_exit_code_and_warnings() {
        // `exit_code` is the exit status of `opentide share`.
        let payload = Payload::result("shared", 3, "failed", vec!["careful".to_owned()]);
        assert_eq!(payload.message, "shared");
        assert_eq!(payload.status, "failed");
        assert_eq!(payload.exit_code, 3);
        assert_eq!(payload.warnings, ["careful"]);
        assert!(payload.data.is_empty());
        assert!(payload.failure_code.is_none() && payload.outcome.is_none());
        let payload = Payload::result("", 0, "completed", Vec::new());
        assert_eq!(
            (payload.status.as_str(), payload.exit_code),
            ("completed", 0)
        );
        assert!(payload.warnings.is_empty());
    }
}

#[cfg(test)]
mod run_tests {
    use std::path::Path;

    use super::{Context, Json, Mode, Payload, Report, run, share_outcome};
    use crate::commands::result::ExitCode;
    use crate::env::Env;

    const SHARING: &str = "[[misp]]\nname = \"misp-prod\"\nenabled = true\nurl = \"https://misp.invalid\"\n\
                           max_tlp = \"amber\"\napi_key = \"${MISP_KEY}\"\n";

    fn put(dir: &Path, relative: &str, text: &str) {
        let path = dir.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    /// A workspace with one destination and no object.
    fn workspace() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        put(dir.path(), ".opentide/configurations/sharing.toml", SHARING);
        std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
        dir
    }

    fn rule(dir: &Path, file: &str, uuid: &str, name: &str) {
        put(
            dir,
            &format!("objects/rules/{file}"),
            &format!(
                "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
                 created: 2026-01-01\n  modified: 2026-01-02\n  tlp: green\n\
                 description: A rule.\nconfigurations:\n  sentinel:\n    status: PRODUCTION\n"
            ),
        );
    }

    fn args(words: &[&str]) -> super::Args {
        use clap::Parser as _;
        let words = ["opentide", "share"]
            .into_iter()
            .chain(words.iter().copied());
        match crate::tree::Cli::try_parse_from(words).map(|cli| cli.command) {
            Ok(Some(crate::tree::RootCommand::Share(share))) => {
                super::Args::from_cli(&share, |_| false)
            }
            other => panic!("not a share command: {other:?}"),
        }
    }

    fn share(dir: &Path, words: &[&str], variables: &[(&str, &str)]) -> Report {
        let home = dir.display().to_string();
        let env = Env::from_pairs(
            std::iter::once(("HOME", home.as_str())).chain(variables.iter().copied()),
        );
        run(
            &args(words),
            &Context {
                command: "share push",
                repo: None,
                env: &env,
                cwd: dir,
                proxy: None,
                version: "0",
            },
        )
    }

    fn git(dir: &Path, words: &[&str]) {
        let status = std::process::Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
            .args(words)
            .current_dir(dir)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .output()
            .unwrap();
        assert!(status.status.success(), "git {words:?}: {status:?}");
    }

    /// The exit code, the failure's code and the message.
    fn said(report: &Report) -> (ExitCode, Option<&str>, &str) {
        (
            report.outcome.exit_code,
            report
                .outcome
                .failure
                .as_ref()
                .map(|failure| failure.code.as_str()),
            report.outcome.message.as_str(),
        )
    }

    #[test]
    fn a_blank_since_is_refused_before_anything_is_read() {
        let dir = tempfile::tempdir().unwrap();
        let report = share(dir.path(), &["push", "--changed", "--since", "  "], &[]);
        assert_eq!(
            said(&report),
            (
                ExitCode::Usage,
                Some(crate::envelope::code::USAGE_INVALID_VALUE),
                "--since needs a commit SHA or ref"
            )
        );
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.argument.as_deref(), Some("--since"));
    }

    #[test]
    fn changed_is_refused_on_a_pull_request() {
        let dir = workspace();
        let report = share(
            dir.path(),
            &["push", "--changed"],
            &[
                ("GITHUB_ACTIONS", "true"),
                ("GITHUB_EVENT_NAME", "pull_request"),
            ],
        );
        assert_eq!(
            said(&report),
            (
                ExitCode::Failure,
                Some("changed_on_pull_request"),
                "opentide share push --changed does not run on a pull request"
            )
        );
    }

    #[test]
    fn a_diff_that_cannot_be_read_says_why() {
        let dir = workspace();
        let changed = ["push", "--changed", "--since", "HEAD"];
        let report = share(dir.path(), &changed, &[]);
        let root = dunce::canonicalize(dir.path()).unwrap();
        assert_eq!(
            said(&report),
            (
                ExitCode::Failure,
                Some("changed_diff"),
                format!("no .git was found from {}", root.display()).as_str()
            )
        );
        git(dir.path(), &["init", "-q"]);
        let report = share(dir.path(), &changed, &[]);
        assert_eq!(
            said(&report),
            (
                ExitCode::Failure,
                Some("changed_diff"),
                format!(
                    "The git repository at {} has no commits yet",
                    root.display()
                )
                .as_str()
            )
        );
    }

    #[test]
    fn a_push_base_that_names_no_commit_is_a_usage_error() {
        let dir = workspace();
        git(dir.path(), &["init", "-q"]);
        git(dir.path(), &["add", "."]);
        git(dir.path(), &["commit", "-qm", "one"]);
        let report = share(
            dir.path(),
            &["push", "--changed"],
            &[
                ("GITHUB_ACTIONS", "true"),
                ("GITHUB_EVENT_NAME", "push"),
                ("GITHUB_SHA", "HEAD"),
                ("OPENTIDE_PUSH_BASE", "nowhere"),
            ],
        );
        let (exit, code, message) = said(&report);
        assert_eq!((exit, code), (ExitCode::Usage, Some("usage_error")));
        assert!(
            message.contains("OPENTIDE_PUSH_BASE") && message.contains("nowhere"),
            "{message}"
        );
        assert_eq!(
            report.outcome.data.get("preflight"),
            Some(&Json::str("changed_diff"))
        );
    }

    #[test]
    fn file_takes_an_absolute_path() {
        let dir = workspace();
        rule(
            dir.path(),
            "a.yaml",
            "00000000-0000-4000-8048-00000000000a",
            "Alpha",
        );
        rule(
            dir.path(),
            "b.yaml",
            "00000000-0000-4000-8048-00000000000b",
            "Beta",
        );
        let file = dir.path().join("objects/rules/b.yaml");
        let report = share(
            dir.path(),
            &["preview", "--file", &file.display().to_string()],
            &[],
        );
        let Some(Json::Array(records)) = report.outcome.data.get("records") else {
            panic!("{report:?}")
        };
        let shared: Vec<&str> = records
            .iter()
            .filter_map(|record| record.get("object_uuid").and_then(Json::as_str))
            .collect();
        assert_eq!(shared, ["00000000-0000-4000-8048-00000000000b"]);
    }

    #[test]
    fn a_run_with_no_record_names_no_target() {
        let (message, _) = share_outcome(Mode::Status, &[]);
        assert_eq!(message, "Status of 0 objects for no target");
    }

    #[test]
    fn the_outcome_line_is_redacted_too() {
        let payload = Payload {
            outcome: Some("denied for s3cret".to_owned()),
            ..Payload::default()
        };
        let payload = payload.redacted(&["s3cret".to_owned()]);
        assert_eq!(payload.outcome.as_deref(), Some("denied for [REDACTED]"));
    }
}

//! `opentide setup ci <provider>`: writes the CI pipeline
//! `opentide-compile`'s `ci` templates render for the platforms the
//! repository enables, and the `[promotion]` override
//! `deploy` reads when `--promotion` or `--promotion-target` asks for one.
//!
//! `--plan` lists the files the step would write (`create` or `merge`)
//! and writes nothing; without `--yes` a person confirms the write at a
//! terminal, and anything that cannot answer (`--json`, an agent, no
//! terminal) is refused with `usage_needs_input`.

pub mod args;
pub mod desktop;
mod exclusions;
pub use exclusions::ExclusionsFlags;
pub mod files;
pub mod hooks;
pub mod jsonc;
pub mod run;
pub mod skills;
pub mod stage;
pub mod vscode;
pub mod wizard;

use std::io::{BufRead as _, IsTerminal as _, Write as _};
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_compile::ci::{self, Provider};
use opentide_core::text::unique;
use opentide_schema::configuration::checks;
use opentide_schema::configuration::resolve::{self, Resolved};
use opentide_schema::configuration::toml::ParseError;
use opentide_schema::tree::{Node, Value};

use super::{Block, Report, USAGE_INVALID_VALUE};
use crate::commands::result::{ExitCode, Status};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::mode::Mode;
use crate::render::outcome::OutcomeKind;
use crate::render::table::columns;
use crate::render::text::Text;
use anstyle::Style;

const COMMAND: &str = "setup ci";

/// `path` relative to `base`, through `..` when it is
/// outside it, with `/` between parts; `.` for `base` itself.
pub(crate) fn shown_relative(path: &Path, base: &Path) -> String {
    match pathdiff::diff_paths(path, base) {
        Some(relative) if relative.as_os_str().is_empty() => ".".to_owned(),
        Some(relative) => relative.to_string_lossy().replace('\\', "/"),
        None => path.to_string_lossy().replace('\\', "/"),
    }
}

/// `failure.code` of a prompt nobody can answer.
pub const USAGE_NEEDS_INPUT: &str = "usage_needs_input";

/// `setup ci`'s arguments, the `setup` group's handed down.
#[derive(Debug, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the command's switches, one field each"
)]
pub struct CiArgs {
    /// The CI provider to write the pipeline for (`setup ci <provider>`).
    pub provider: Provider,
    /// `--path`, when given to the command.
    pub path: Option<String>,
    /// `--path` of the `setup` group, when given there.
    pub group_path: Option<String>,
    /// `--staging/--no-staging`.
    pub staging: bool,
    /// `--inflight/--no-inflight`.
    pub inflight: bool,
    /// `--sharing/--no-sharing`.
    pub sharing: bool,
    /// `--lint-changed/--lint-all`.
    pub lint_changed: bool,
    /// `--promotion/--no-promotion`; `None` keeps the repository's setting.
    pub promotion: Option<bool>,
    /// `--promotion-target`; `None` keeps the repository's setting.
    pub promotion_target: Option<String>,
    /// `--python-version`.
    pub python_version: String,
    /// `--explorer-pages/--no-explorer-pages`.
    pub explorer_pages: bool,
    /// `--variable-group`, in order.
    pub variable_group: Vec<String>,
    /// `--app-token/--no-app-token`; `None` keeps the existing pipeline's.
    pub app_token: Option<bool>,
    /// `--prune/--no-prune`; `None` keeps the existing pipeline's.
    pub prune: Option<bool>,
    /// `--drift/--no-drift`; `None` keeps the existing pipeline's.
    pub drift: Option<bool>,
    /// `--drift-strategy`, `--drift-platform`, `--drift-schedule`,
    /// `--drift-issue` and `--drift-fix-pr`.
    pub drift_flags: DriftFlags,
    /// `--exclusions/--no-exclusions`; `None` keeps the existing pipeline's.
    pub exclusions: Option<bool>,
    /// `--exclusions-schedule`, `--exclusions-rearm`, `--exclusions-pr` and
    /// `--exclusions-issue`.
    pub exclusions_flags: ExclusionsFlags,
    /// `--backtest/--no-backtest`; `None` is on for a new pipeline, else what
    /// the existing pipeline opentide wrote records.
    pub backtest: Option<bool>,
    /// `--stdout`: print the pipeline, write nothing.
    pub stdout: bool,
    /// `--default-branch`; `None` detects it.
    pub default_branch: Option<String>,
    /// `--plan`, here or on the group.
    pub plan: bool,
    /// `--yes`, here or on the group.
    pub yes: bool,
    /// The `setup` group's own options given on the command line, which
    /// `setup ci` would ignore.
    pub group_only: Vec<String>,
}

/// Where the run is.
pub struct Context<'a> {
    /// `--repo`, as typed on the command line.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// The output mode.
    pub mode: Mode,
    /// opentide's version, which the pipeline pins.
    pub version: &'a str,
    /// `--quiet`: no summary of the files written.
    pub quiet: bool,
    /// The streams' styles and widths: what a step prints as it runs (the
    /// wizard's screens, `setup vscode`'s recommendation).
    pub terminal: crate::commands::Terminal,
    /// Ctrl-C for this run: a wizard question answered with Ctrl-C stops the
    /// run as Ctrl-C does elsewhere (`error: interrupted`, exit 130).
    pub interrupt: crate::app::Interrupt,
    /// stderr, shared with the log lines: what a step prints there as it
    /// runs comes before the log lines it writes after (`setup vscode`'s
    /// recommendation).
    pub stderr: crate::logging::Sink,
    /// `--proxy`: how `setup skills` reaches the skills repository.
    pub proxy: Option<&'a str>,
}

/// A usage error found after parsing: `message`, after the options at
/// fault (`hint`) when there are any (`--promotion-target: …`).
pub(crate) fn bad_parameter(message: &str, hint: &[&str], argument: Option<&str>) -> Box<Report> {
    let shown = if hint.is_empty() {
        message.to_owned()
    } else {
        format!("{}: {message}", hint.join(", "))
    };
    let mut failure = Failure::new(USAGE_INVALID_VALUE, shown);
    failure.argument = argument.map(str::to_owned);
    Box::new(Report::failed(COMMAND, ExitCode::Usage, failure))
}

/// A prompt nobody can answer: exit 2 naming the flag that answers it.
/// A prompt nobody can answer in `command`: exit 2 naming the flag that answers it.
pub(crate) fn needs_input_for(command: &str, message: String) -> Box<Report> {
    Box::new(Report::failed(
        command,
        ExitCode::Usage,
        Failure::new(USAGE_NEEDS_INPUT, message),
    ))
}

/// `text` in double quotes with Rust's escapes (its `Debug` form), for the
/// messages that quote a value.
pub(crate) fn repr(text: &str) -> String {
    opentide_schema::configuration::repr::quote(text)
}

/// Whether a branch name can be written into the pipelines
/// (`is_valid_branch_name`): letters, digits, `.`, `_`, `/` and `-`,
/// starting with a letter or digit, and read by YAML as that string.
pub fn is_valid_branch_name(name: &str) -> bool {
    let mut chars = name.chars();
    let shaped = chars.next().is_some_and(|c| c.is_ascii_alphanumeric())
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '/' | '-'));
    shaped
        && opentide_schema::node::load(&format!("k: {name}\n"))
            .ok()
            .and_then(|document| {
                document
                    .root_node()
                    .and_then(|root| root.get("k"))
                    .and_then(|value| value.as_str().map(str::to_owned))
            })
            .is_some_and(|read| read == name)
}

/// `path` made absolute against `cwd`: the
/// links of its existing part resolved (before the `..` that follow them),
/// `.` and `..` folded, the part that does not exist yet kept.
pub(crate) fn resolved(cwd: &Path, path: &Path) -> PathBuf {
    real(&cwd.join(path))
}

/// An absolute `path` resolved as [`resolved`] does (soft_canonicalize:
/// it need not exist); kept as given when resolving fails.
pub(crate) fn real(path: &Path) -> PathBuf {
    soft_canonicalize::soft_canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// The repository `setup ci` writes to: the one path the
/// command and its group name, `.` by default, which an explicit `--repo`
/// replaces.
fn target(args: &CiArgs, cx: &Context<'_>) -> Result<PathBuf, Box<Report>> {
    let setup_path = |given: &str| -> PathBuf {
        let path = Path::new(given);
        match cx.repo {
            Some(repo)
                if path == Path::new(".")
                    && resolved(cx.cwd, Path::new(repo)) != resolved(cx.cwd, cx.cwd) =>
            {
                cx.cwd.join(repo)
            }
            _ => path.to_path_buf(),
        }
    };
    let named: Vec<&str> = [args.group_path.as_deref(), args.path.as_deref()]
        .into_iter()
        .flatten()
        .collect();
    let mut targets: Vec<PathBuf> = named
        .iter()
        .map(|path| resolved(cx.cwd, &setup_path(path)))
        .collect();
    targets.dedup();
    if targets.len() > 1 {
        return Err(bad_parameter(
            &format!(
                "Pass the repository path once: {} name different targets.",
                named.join(" and ")
            ),
            &[],
            None,
        ));
    }
    Ok(setup_path(named.last().copied().unwrap_or(".")))
}

/// Asks a person to confirm the write, at the terminal.
/// `Ok(false)` when they decline.
fn confirm(shown: &Path, absolute: &Path, cx: &Context<'_>) -> Result<bool, Box<Report>> {
    confirm_write(
        COMMAND,
        shown,
        absolute,
        cx,
        "Write this CI/CD configuration?",
    )
}

/// Asks a person to confirm a write to `absolute` with `question`;
/// refuses where nobody can answer.
pub(crate) fn confirm_write(
    command: &str,
    shown: &Path,
    absolute: &Path,
    cx: &Context<'_>,
    question: &str,
) -> Result<bool, Box<Report>> {
    if cx.mode == Mode::Json {
        return Err(needs_input_for(
            command,
            format!(
                "--json cannot prompt for confirmation. Add --yes to write to '{}'.",
                shown.to_string_lossy().replace('\\', "/")
            ),
        ));
    }
    if cx.mode == Mode::Agent {
        let reader = crate::mode::detect_agent(cx.env).map_or_else(
            || "agent output mode".to_owned(),
            |agent| format!("a coding agent ({agent})"),
        );
        return Err(needs_input_for(
            command,
            format!(
                "Interactive setup does not prompt in {reader}. Add --yes to confirm this write."
            ),
        ));
    }
    if !std::io::stdin().is_terminal() {
        return Err(needs_input_for(
            command,
            "Interactive setup requires a terminal. Add --yes to confirm this write.".to_owned(),
        ));
    }
    let mut stdout = std::io::stdout();
    let _ = write!(
        stdout,
        "Target: {}\n? {question} (Y/n) ",
        absolute.display()
    );
    let _ = stdout.flush();
    let mut answer = String::new();
    if std::io::stdin().lock().read_line(&mut answer).is_err() {
        return Ok(false);
    }
    let answer = answer.trim().to_ascii_lowercase();
    Ok(answer.is_empty() || answer == "y" || answer == "yes")
}

/// The bundled `[promotion]` table `deploy` uses when a repository sets none.
pub(crate) fn promotion_defaults() -> toml::Table {
    opentide_schema::configuration::bundled::FILES
        .iter()
        .find(|(path, _)| *path == "deployment.toml")
        .and_then(|(_, text)| text().parse::<toml::Table>().ok())
        .and_then(|table| {
            table
                .get("promotion")
                .and_then(toml::Value::as_table)
                .cloned()
        })
        .unwrap_or_default()
}

/// The `deployment.toml` a promotion flag writes, with its new text.
#[derive(Debug)]
pub(crate) struct PromotionOverride {
    pub(crate) path: PathBuf,
    /// `None` when the file already says what was asked.
    pub(crate) content: Option<String>,
}

/// The flags' names, as the refusals name them.
const PROMOTION_TARGET_FLAG: &str = "--promotion-target";

/// The text of `deployment.toml` (empty when absent) and its parse; a file
/// that cannot be read or parsed is refused.
fn read_deployment(
    path: &Path,
    relative: &str,
    hint: &[&str],
) -> Result<(String, toml::Table), Box<Report>> {
    // A file that cannot be read is refused: read as empty, the override
    // would replace everything in it.
    let existing = if path.is_file() {
        std::fs::read_to_string(path).map_err(|error| {
            bad_parameter(
                &format!("{relative} cannot be read ({error}); fix it, then re-run setup."),
                hint,
                None,
            )
        })?
    } else {
        String::new()
    };
    let parsed = match existing.parse::<toml::Table>() {
        Ok(parsed) => parsed,
        Err(error) => {
            let reason = error.message().to_owned();
            return Err(bad_parameter(
                &format!("{relative} is not valid TOML ({reason}); fix it, then re-run setup."),
                hint,
                None,
            ));
        }
    };
    Ok((existing, parsed))
}

/// Refuses a `--promotion-target` that is not a status of the repository.
fn check_promotion_target(
    root: &Path,
    status: &str,
    statuses: impl FnOnce() -> Result<Vec<String>, String>,
) -> Result<(), Box<Report>> {
    let known = statuses().map_err(|problem| {
        bad_parameter(
            &format!("cannot read the statuses of {}: {problem}", root.display()),
            &[PROMOTION_TARGET_FLAG],
            None,
        )
    })?;
    if !known.iter().any(|known| known == status) {
        return Err(bad_parameter(
            &format!(
                "{} is not a status in this repository's deployment.toml; use one of: {}",
                repr(status),
                known.join(", ")
            ),
            &[PROMOTION_TARGET_FLAG],
            None,
        ));
    }
    Ok(())
}

/// What `.opentide/configurations/deployment.toml` needs so `deploy`
/// promotes as asked.
pub(crate) fn promotion_override(
    root: &Path,
    promotion: Option<bool>,
    promotion_target: Option<&str>,
    statuses: impl FnOnce() -> Result<Vec<String>, String>,
) -> Result<Option<PromotionOverride>, Box<Report>> {
    let defaults = promotion_defaults();
    let mut requested = toml::Table::new();
    let mut hint = Vec::new();
    if let Some(enabled) = promotion {
        requested.insert("enabled".into(), toml::Value::Boolean(enabled));
        hint.push(if enabled {
            "--promotion"
        } else {
            "--no-promotion"
        });
    }
    if let Some(status) = promotion_target {
        requested.insert(
            "promotion_target".into(),
            toml::Value::String(status.to_owned()),
        );
        hint.push(PROMOTION_TARGET_FLAG);
    }
    if requested.is_empty() {
        return Ok(None);
    }
    let relative = ".opentide/configurations/deployment.toml";
    let path = root.join(relative);
    let (existing, parsed) = read_deployment(&path, relative, &hint)?;
    if let Some(status) = promotion_target {
        check_promotion_target(root, status, statuses)?;
    }
    match parsed.get("promotion") {
        None => {
            let table: toml::Table = requested
                .into_iter()
                .filter(|(key, value)| defaults.get(key) != Some(value))
                .collect();
            if table.is_empty() {
                return Ok(None);
            }
            let mut document = toml::Table::new();
            document.insert("promotion".into(), toml::Value::Table(table));
            let block = toml::to_string(&document).unwrap_or_default();
            let content = if existing.is_empty() || existing.ends_with("\n\n") {
                format!("{existing}{block}")
            } else if existing.ends_with('\n') {
                format!("{existing}\n{block}")
            } else {
                format!("{existing}\n\n{block}")
            };
            Ok(Some(PromotionOverride {
                path,
                content: Some(content),
            }))
        }
        Some(toml::Value::Table(current))
            if requested.iter().all(|(key, value)| {
                current.get(key).or_else(|| defaults.get(key)) == Some(value)
            }) =>
        {
            Ok(Some(PromotionOverride {
                path,
                content: None,
            }))
        }
        Some(_) => {
            let assignments: Vec<String> = requested
                .iter()
                .map(|(key, value)| format!("{key} = {value}"))
                .collect();
            Err(bad_parameter(
                &format!(
                    "{relative} already has a [promotion] table, which setup does not rewrite. Set {} in it, or delete it and re-run setup.",
                    assignments.join(", ")
                ),
                &hint,
                None,
            ))
        }
    }
}

/// The report of the configuration file at `path` that cannot be read or is
/// not TOML: the pipeline would silently leave out what the file says.
fn unread(root: &Path, path: &Path, problem: &str, parse: Option<&ParseError>) -> Box<Report> {
    Box::new(super::config_unread(
        COMMAND,
        root,
        &super::ConfigFault {
            path: &path.to_string_lossy(),
            problem,
            line: parse.and_then(|error| error.line),
            column: parse.and_then(|error| error.column),
            unreadable: parse.is_none(),
        },
    ))
}

/// The text of the configuration file at `path`, `None` when there is none.
fn configuration_text(
    stage: &stage::Stage,
    root: &Path,
    path: &Path,
) -> Result<Option<String>, Box<Report>> {
    let bytes = stage
        .read(path)
        .map_err(|error| unread(root, path, &error.to_string(), None))?;
    bytes
        .map(String::from_utf8)
        .transpose()
        .map_err(|_| unread(root, path, "the file is not UTF-8 text", None))
}

/// The platforms whose file under `.opentide/configurations/platforms/`
/// enables them ([`resolve::file_enables`]), by file name.
///
/// # Errors
///
/// A platform's file cannot be read or is not TOML: whether the pipeline
/// needs its steps and credentials is not known.
fn enabled_platforms(stage: &stage::Stage, root: &Path) -> Result<Vec<String>, Box<Report>> {
    let dir = root.join(".opentide/configurations/platforms");
    let mut enabled = Vec::new();
    for name in stage.entries(&dir) {
        let Some(platform) = name.strip_suffix(".toml") else {
            continue;
        };
        // 1.3.0's file, never read: `validate` refuses it (#3560).
        if format!("platforms/{name}") == checks::MOVED_FALCO_FILE_KEY {
            continue;
        }
        let path = dir.join(&name);
        let Some(text) = configuration_text(stage, root, &path)? else {
            continue;
        };
        if resolve::file_enables(&text)
            .map_err(|error| unread(root, &path, &error.message, Some(&error)))?
        {
            enabled.push(platform.to_owned());
        }
    }
    Ok(enabled)
}

/// How every pipeline `setup ci` writes starts, since v0.1.0 (`OpenTide`
/// through v0.16.0): an existing file that does not is the user's own.
const GENERATED_HEADER: &str = "# Generated by opentide — regenerate with";

/// Where `share` reads its destinations, from the repository.
const SHARING_FILE: &str = ".opentide/configurations/sharing.toml";

/// A file names `$name`, which the CI runner sets itself: the pipeline does
/// not map it.
fn runner_owned_warning(file: &str, name: &str) -> String {
    format!(
        "{file} reads ${name}, a variable the CI runner sets itself: the pipeline does not map it from the CI secret store. Rename the variable."
    )
}

/// A file names `$name`, which a GitHub Actions job gets only with
/// `permissions: id-token: write`: the pipeline does not map it, and `setup ci`
/// does not write the permission yet.
fn identity_token_warning(file: &str, name: &str) -> String {
    format!(
        "{file} reads ${name}, which GitHub gives only a job with `permissions: id-token: write`: the pipeline does not map it, and `setup ci` does not write that permission yet. Add `id-token: write` to the jobs that reach the tenant."
    )
}

const NO_PLATFORMS_WARNING: &str = "No enabled platforms found under .opentide/configurations/platforms/. Run `opentide setup platforms` (e.g. `--sentinel`) before `setup ci` so validate query jobs are included in the generated pipeline.";
const GITLAB_DEFAULT_BRANCH: &str = "$CI_DEFAULT_BRANCH";
const FALLBACK_DEFAULT_BRANCH: &str = "main";

/// The first folder of `path` and its parents that exists.
fn repository_dir(path: &Path) -> PathBuf {
    path.ancestors()
        .find(|candidate| candidate.is_dir())
        .map_or_else(|| path.to_path_buf(), Path::to_path_buf)
}

/// The branch GitHub and Azure jobs deploy from, and which setting named it:
/// `origin/HEAD`, the checked-out branch, then
/// `init.defaultBranch`, else `main`. The repository is read with gix, so
/// git need not be installed; the configuration files are found through the
/// run's environment, as git would find them.
fn detect_default_branch(env: &Env, path: &Path) -> (String, &'static str) {
    use opentide_compile::git;
    let dir = repository_dir(path);
    let checkout = git::checkout(&dir, &env.os_lookup());
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    for (source, branch) in [
        (
            "origin/HEAD",
            checkout
                .as_ref()
                .and_then(|checkout| checkout.default_branch.clone()),
        ),
        (
            "HEAD",
            checkout.and_then(|checkout| checkout.current_branch),
        ),
        (
            "init.defaultBranch",
            git::config_value(&dir, "init.defaultBranch", &lookup),
        ),
    ] {
        let branch = branch.unwrap_or_default();
        if is_valid_branch_name(&branch) {
            return (branch, source);
        }
    }
    (FALLBACK_DEFAULT_BRANCH.to_owned(), "fallback")
}

/// A detected branch that is likely not the one that deploys.
fn default_branch_warnings(env: &Env, path: &Path, branch: &str, source: &str) -> Vec<String> {
    use opentide_compile::git;
    let dir = repository_dir(path);
    let local = git::local_branches(&dir, &env.os_lookup());
    let quoted = repr(branch);
    if source == "fallback" && !git::in_repository(&dir, &env.os_lookup()) {
        return vec![format!(
            "This folder is not a git repository yet, so the pipeline targets {quoted}; create it on that branch with 'git init -b {branch}', or write the pipeline for another one with 'opentide setup ci <provider> --default-branch <branch>'."
        )];
    }
    if source == "fallback" && !local.iter().any(|name| name == branch) {
        return vec![format!(
            "Found no origin/HEAD, checked-out branch or init.defaultBranch; the pipeline targets {quoted}, which is not a branch of this repository. Re-run with --default-branch <branch>."
        )];
    }
    if source == "HEAD" && local.iter().any(|name| name != branch) {
        return vec![format!(
            "origin/HEAD is not set, so the pipeline targets the checked-out branch {quoted}. Re-run with --default-branch <branch> if another branch deploys."
        )];
    }
    Vec::new()
}

/// Where `setup ci` finds the workspace at `root`.
pub(crate) fn root_options(root: &Path, cx: &Context<'_>) -> opentide_workspace::RootOptions {
    opentide_workspace::RootOptions {
        repo: Some(root.to_path_buf()),
        repo_root_env: Some(root.to_path_buf()),
        tide_workspace_env: Some(root.to_path_buf()),
        cwd: cx.cwd.to_path_buf(),
        ceilings: crate::commands::ceilings(cx.env),
    }
}

/// The rules folder of the workspace at `root`, from the repository root,
/// links resolved.
fn rules_folder(root: &Path, cx: &Context<'_>) -> String {
    super::open(root_options(root, cx))
        .ok()
        .and_then(|workspace| {
            workspace
                .configuration()
                .folder("rule")
                .map(Path::to_path_buf)
        })
        .and_then(|folder| {
            let folder = std::fs::canonicalize(folder).ok()?;
            let base = std::fs::canonicalize(root).ok()?;
            let relative = folder.strip_prefix(base).ok()?;
            let text = relative
                .to_string_lossy()
                .replace('\\', "/")
                .trim_matches('/')
                .to_owned();
            (!text.is_empty() && text != ".").then_some(text)
        })
        .unwrap_or_else(|| ci::DEFAULT_RULES_FOLDER.to_owned())
}

/// The statuses `deployment.toml` defines in the workspace at `root`, read
/// from the merged files without checking them against their models: a
/// `paths.toml` its model refuses does not hide them (#957).
pub(crate) fn statuses(root: &Path, cx: &Context<'_>) -> Result<Vec<String>, String> {
    let fs = opentide_workspace::OsFs;
    let roots = opentide_workspace::root::resolve(&fs, &root_options(root, cx));
    opentide_workspace::config::resolve_only(&fs, &roots)
        .map(|resolved| deployment_statuses(&resolved))
        .map_err(|error| error.to_string())
}

/// The names of the statuses `deployment.toml` defines, in order.
fn deployment_statuses(resolved: &Resolved) -> Vec<String> {
    let Some(Value::Seq(entries)) = resolved
        .get("deployment")
        .and_then(|deployment| deployment.get("statuses"))
        .map(Node::value)
    else {
        return Vec::new();
    };
    entries
        .iter()
        .map(|entry| {
            entry.get("name").map_or_else(
                || "(no name)".to_owned(),
                |name| match name.value() {
                    Value::Str(text) => text.to_owned(),
                    _ => opentide_schema::configuration::repr::node(name),
                },
            )
        })
        .collect()
}

/// The Library variable groups the pipeline links: the `--variable-group`
/// names, or, when none is given, the groups the existing Azure pipeline
/// opentide wrote links (they hold the tenants' secrets), which `warnings`
/// names. Only Azure has them.
fn variable_groups(
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> Vec<String> {
    if args.provider != Provider::Azure {
        return Vec::new();
    }
    let given = group_names(&args.variable_group);
    if !given.is_empty() {
        return given;
    }
    let Ok(Some(old)) = before else {
        return Vec::new();
    };
    if !generated(old) {
        return Vec::new();
    }
    // A name read from the file gets the checks a flag value gets: one with a
    // control character (a `\n` would break the header comment) is dropped.
    let (kept, unusable): (Vec<String>, Vec<String>) = group_names(&ci::variable_groups(old))
        .into_iter()
        .partition(|name| is_valid_group_name(name));
    if !unusable.is_empty() {
        warnings.push(format!(
            "dropping variable group {} from {pipeline}: not a name `--variable-group` accepts",
            unusable
                .iter()
                .map(|name| repr(name))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    if !kept.is_empty() {
        let many = kept.len() > 1;
        warnings.push(format!(
            "keeping variable {} {} from {pipeline}; pass --variable-group to replace {}",
            if many { "groups" } else { "group" },
            kept.join(", "),
            if many { "them" } else { "it" },
        ));
    }
    kept
}

/// Whether `name` can be a `--variable-group`: something besides spaces,
/// with no control character (the header comment holds it on one line).
fn is_valid_group_name(name: &str) -> bool {
    let name = name.trim();
    !name.is_empty() && !name.chars().any(char::is_control)
}

/// `--variable-group` names as the pipeline writes them: trimmed, each once,
/// in the order given.
fn group_names(given: &[String]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for name in given.iter().map(|name| name.trim()) {
        if !names.iter().any(|seen| seen == name) {
            names.push(name.to_owned());
        }
    }
    names
}

/// Whether the pipeline is written with `--app-token`: the flag or
/// `--no-app-token`, or, when neither is given, what the existing GitHub
/// pipeline opentide wrote records (`warnings` says so). Only GitHub has it.
fn app_token(
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> bool {
    if args.provider != Provider::GitHub {
        return false;
    }
    if let Some(choice) = args.app_token {
        return choice;
    }
    let kept = matches!(before, Ok(Some(old)) if generated(old) && ci::app_token(old));
    if kept {
        warnings.push(format!(
            "keeping --app-token from {pipeline}: the jobs that push to the default branch still use the GitHub App token; pass --no-app-token to turn it off"
        ));
    }
    kept
}

/// The options of the nightly drift run as the command line gave them: what
/// is not given keeps the existing pipeline's (its header records each).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DriftFlags {
    /// `--drift-strategy`.
    pub strategy: Option<ci::DriftStrategy>,
    /// `--drift-strategy all`, which is refused: one job holds one
    /// environment's credentials and one deploy lock.
    pub strategy_all: bool,
    /// `--drift-platform`, in order; empty keeps the existing pipeline's.
    pub platforms: Vec<String>,
    /// `--drift-schedule`.
    pub schedule: Option<String>,
    /// `--drift-issue/--no-drift-issue`.
    pub issue: Option<bool>,
    /// `--drift-fix-pr/--no-drift-fix-pr`.
    pub fix_pr: Option<bool>,
}

impl DriftFlags {
    /// The spellings of the flags that were given, for a warning.
    fn given(&self) -> Vec<&'static str> {
        let mut given = Vec::new();
        if self.strategy.is_some() || self.strategy_all {
            given.push("--drift-strategy");
        }
        if !self.platforms.is_empty() {
            given.push("--drift-platform");
        }
        if self.schedule.is_some() {
            given.push("--drift-schedule");
        }
        match self.issue {
            Some(true) => given.push("--drift-issue"),
            Some(false) => given.push("--no-drift-issue"),
            None => {}
        }
        match self.fix_pr {
            Some(true) => given.push("--drift-fix-pr"),
            Some(false) => given.push("--no-drift-fix-pr"),
            None => {}
        }
        given
    }
}

const DRIFT_STRATEGY_ALL: &str = "`all` is not a drift strategy: one job holds one environment's credentials and one deploy lock, so it cannot read production and staging tenants safely. Use RELEASE or PREVIEW, and check the other strategy with `opentide drift --strategy ...`";

/// The options of the nightly drift run: what the flags give over what the
/// existing pipeline opentide wrote records (`warnings` says what is kept),
/// or the defaults. A usage error for a `--drift-platform` the repository
/// does not enable.
fn drift_options(
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    enabled: &[String],
    on: bool,
    warnings: &mut Vec<String>,
) -> Result<ci::DriftOptions, Box<Report>> {
    let flags = &args.drift_flags;
    // With the run off its recorded options are dropped, and not validated.
    let recorded = match before {
        Ok(Some(old)) if on && generated(old) && ci::drift(old) => ci::drift_options(old),
        _ => ci::DriftOptions::default(),
    };
    if matches!(before, Ok(Some(old)) if on && generated(old) && ci::records_drift_strategy_all(old))
        && flags.strategy.is_none()
    {
        return Err(bad_parameter(
            &format!("{pipeline} records --drift-strategy all. {DRIFT_STRATEGY_ALL}"),
            &["--drift-strategy"],
            Some("--drift-strategy"),
        ));
    }
    let mut options = recorded.clone();
    if let Some(strategy) = flags.strategy {
        options.strategy = strategy;
    }
    if let Some(cron) = &flags.schedule {
        options.schedule = ci::validate_cron(cron).map_err(|reason| {
            bad_parameter(
                &format!("{} is not a schedule: {reason}", repr(cron)),
                &["--drift-schedule"],
                Some("--drift-schedule"),
            )
        })?;
    }
    if let Some(issue) = flags.issue {
        options.issue = issue;
    }
    if args.provider == Provider::Azure {
        // Azure never files an issue: the run fails and publishes its reports.
        if flags.issue == Some(false) {
            warnings.push(
                "--no-drift-issue has no effect on azure: the drift run never files an issue there, it fails and publishes the reports"
                    .to_owned(),
            );
        }
        options.issue = true;
    }
    if let Some(fix_pr) = flags.fix_pr {
        options.fix_pr = fix_pr;
    }
    if flags.platforms.is_empty() {
        // What the pipeline recorded, as far as the repository still enables it.
        let (kept, dropped): (Vec<String>, Vec<String>) = recorded
            .platforms
            .into_iter()
            .partition(|platform| enabled.contains(platform));
        if !dropped.is_empty() {
            warnings.push(format!(
                "dropping --drift-platform {} from {pipeline}: the repository no longer enables {}",
                dropped.join(", "),
                if dropped.len() > 1 { "them" } else { "it" }
            ));
        }
        options.platforms = kept;
    } else {
        let mut given: Vec<String> = Vec::new();
        for platform in &flags.platforms {
            if !enabled.contains(platform) {
                return Err(bad_parameter(
                    &format!(
                        "{} is not an enabled platform of this repository (enabled: {}); enable it with `opentide setup platforms --{}`",
                        repr(platform),
                        if enabled.is_empty() {
                            "none".to_owned()
                        } else {
                            enabled.join(", ")
                        },
                        platform.replace('_', "-")
                    ),
                    &["--drift-platform"],
                    Some("--drift-platform"),
                ));
            }
            if !given.contains(platform) {
                given.push(platform.clone());
            }
        }
        options.platforms = given;
    }
    Ok(options)
}

/// What the flags and the existing pipeline say, for the switches that a
/// regenerate keeps: the variable groups, `--app-token`, `--prune` and the
/// nightly drift run (`options.platforms` is what the repository enables).
fn apply_existing(
    options: &mut ci::Options,
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> Result<(), Box<Report>> {
    options.variable_groups = variable_groups(args, pipeline, before, warnings);
    options.app_token = app_token(args, pipeline, before, warnings);
    options.prune = prune(args, pipeline, before, warnings);
    options.drift = drift(args, pipeline, before, warnings);
    options.backtest = backtest(args, pipeline, before, warnings);
    options.drift_options = drift_options(
        args,
        pipeline,
        before,
        &options.platforms,
        options.drift,
        warnings,
    )?;
    drift_warnings(args, pipeline, options, before, warnings);
    exclusions::apply(options, args, pipeline, before, warnings)
}

/// What a regenerate says about the drift options it keeps from the
/// pipeline, and about drift flags given with the run off.
fn drift_warnings(
    args: &CiArgs,
    pipeline: &str,
    options: &ci::Options,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) {
    let flags = args.drift_flags.given();
    if !options.drift {
        if !flags.is_empty() {
            warnings.push(format!(
                "{} {} ignored: the nightly drift run is off; pass --drift",
                flags.join(", "),
                if flags.len() > 1 { "were" } else { "was" }
            ));
        }
        return;
    }
    let Ok(Some(old)) = before else { return };
    if !generated(old) || !ci::drift(old) {
        return;
    }
    let recorded = ci::drift_flags(&ci::drift_options(old));
    let kept = ci::drift_flags(&ci::DriftOptions {
        strategy: if args.drift_flags.strategy.is_some() {
            ci::DriftStrategy::default()
        } else {
            options.drift_options.strategy
        },
        platforms: if args.drift_flags.platforms.is_empty() {
            options.drift_options.platforms.clone()
        } else {
            Vec::new()
        },
        schedule: if args.drift_flags.schedule.is_some() {
            ci::DRIFT_CRON.to_owned()
        } else {
            options.drift_options.schedule.clone()
        },
        issue: if args.drift_flags.issue.is_some() {
            true
        } else {
            options.drift_options.issue
        },
        fix_pr: if args.drift_flags.fix_pr.is_some() {
            false
        } else {
            options.drift_options.fix_pr
        },
    });
    if !recorded.is_empty() && !kept.is_empty() {
        warnings.push(format!(
            "keeping{kept} from {pipeline}: the nightly drift run keeps these options; pass the flag again to change one, or --no-drift and then --drift to start over"
        ));
    }
}

/// Whether the pipeline has the nightly drift run: `--drift` or
/// `--no-drift`, or, when neither is given, what the existing pipeline
/// opentide wrote records (`warnings` says so when it is kept).
fn drift(
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> bool {
    if let Some(choice) = args.drift {
        return choice;
    }
    let kept = matches!(before, Ok(Some(old)) if generated(old) && ci::drift(old));
    if kept {
        warnings.push(format!(
            "keeping --drift from {pipeline}: the nightly drift run stays; pass --no-drift to turn it off"
        ));
    }
    kept
}

/// Whether the pipeline has the backtest step: `--backtest` or
/// `--no-backtest`, or, when neither is given, what the existing pipeline
/// opentide wrote records; a new pipeline (none, or one opentide did not
/// write) has it. `warnings` says so when the recorded choice is kept.
fn backtest(
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> bool {
    if let Some(choice) = args.backtest {
        return choice;
    }
    match before {
        Ok(Some(old)) if generated(old) => {
            let kept = ci::backtest(old);
            if kept {
                warnings.push(format!(
                    "keeping --backtest from {pipeline}: the backtest steps stay; pass --no-backtest to turn them off"
                ));
            }
            kept
        }
        _ => true,
    }
}

/// Whether the production job passes `--prune` (#1713): `--prune` or
/// `--no-prune`, or, when neither is given, what the existing pipeline
/// opentide wrote records (`warnings` says so when that is `--no-prune`).
fn prune(
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> bool {
    if let Some(choice) = args.prune {
        return choice;
    }
    let kept = matches!(before, Ok(Some(old)) if generated(old) && ci::no_prune(old));
    if kept {
        warnings.push(format!(
            "keeping --no-prune from {pipeline}: the production deploy only warns about rules whose file the push deleted; pass --prune to retire them"
        ));
    }
    !kept
}

/// What the existing pipeline holds between its user-owned region's markers
/// (`ci::user_region`), which the regenerated one keeps: `Err` when the
/// markers cannot be read, which is why. Only a pipeline opentide wrote has
/// a region.
fn user_region(before: &Result<Option<String>, String>) -> Result<Option<String>, String> {
    match before {
        Ok(Some(old)) if generated(old) => ci::user_region(old).map_err(|error| error.to_string()),
        _ => Ok(None),
    }
}

/// What `--no-drift` removes: the drift pipeline's own file, when opentide
/// generated it. That file belongs to opentide only while it says so: one that
/// does not start with opentide's header is the user's, never overwritten (a
/// `--drift` run refuses) and never removed.
fn drift_file_removal(
    stage: &stage::Stage,
    args: &CiArgs,
    root: &Path,
    options: &ci::Options,
) -> Result<Vec<String>, Box<Report>> {
    own_file_removal(
        stage,
        args,
        root,
        options.provider.drift_path(),
        options.drift,
    )
}

/// What `--no-staging` removes: the staging cleanup's own file (GitHub,
/// Azure), when opentide generated it; as [`drift_file_removal`]. The
/// cleanup goes with the pipeline: when the pipeline is the user's and kept
/// (`pipeline_written` false), the cleanup's file is neither written,
/// refused nor removed.
fn cleanup_file_removal(
    stage: &stage::Stage,
    args: &CiArgs,
    root: &Path,
    options: &ci::Options,
    pipeline_written: bool,
) -> Result<Vec<String>, Box<Report>> {
    if !pipeline_written && !args.stdout {
        return Ok(Vec::new());
    }
    own_file_removal(
        stage,
        args,
        root,
        options.provider.cleanup_path(),
        options.staging,
    )
}

/// The removal of a file of its own opentide writes beside the pipeline
/// (`path`) when the run no longer `wanted` it; a file there that opentide
/// did not write refuses a run that wants it, and is never removed.
fn own_file_removal(
    stage: &stage::Stage,
    args: &CiArgs,
    root: &Path,
    path: Option<&str>,
    wanted: bool,
) -> Result<Vec<String>, Box<Report>> {
    let Some(path) = path else {
        return Ok(Vec::new());
    };
    let ours = files::read_text(stage, &root.join(path))
        .ok()
        .flatten()
        .map(|text| generated(&text));
    match (wanted, ours) {
        (true, Some(false)) => Err(Box::new(Report::error(
            COMMAND,
            format!(
                "{path} exists and was not generated by opentide (it does not start with \
                 `# Generated by opentide`): refusing to overwrite it. Move it, or remove it \
                 and run again"
            ),
        ))),
        (false, Some(true)) if !args.stdout => Ok(vec![path.to_owned()]),
        _ => Ok(Vec::new()),
    }
}

/// What `setup ci` writes at `pipeline`, which holds `before` (as
/// `files::read_text` read it): `text`, or nothing when the file there is the
/// user's own or cannot be read as text; `warnings` says which.
fn pipeline_bytes(
    provider: Provider,
    pipeline: &str,
    before: Result<Option<String>, String>,
    text: String,
    warnings: &mut Vec<String>,
) -> Option<Vec<u8>> {
    let keep = "so it was kept as it is; to write opentide's pipeline, move or delete it and run the command again.";
    match before {
        // Not UTF-8 (a Latin-1 byte, UTF-16), or not readable: not a file
        // opentide wrote, and nothing to compare.
        Err(_) => {
            warnings.push(format!(
                "{pipeline} is not UTF-8 text, or cannot be read, {keep}"
            ));
            None
        }
        // A pipeline opentide did not write is the user's own: kept.
        Ok(Some(before)) if !generated(&before) => {
            warnings.push(format!(
                "{pipeline} was not written by opentide (it does not start with '{GENERATED_HEADER}'), {keep}"
            ));
            None
        }
        Ok(Some(before)) if before != text => {
            warnings.push(format!(
                "{pipeline} differs from what this run generates; it is replaced, and any hand edits in it are replaced too (`git diff -- {pipeline}` shows them after the write)."
            ));
            let dropped = ci::dropped_jobs(provider, &before, &text);
            if !dropped.is_empty() {
                warnings.push(format!(
                    "replacing {pipeline} drops {} that this run does not generate",
                    dropped.join("; ")
                ));
            }
            Some(text.into_bytes())
        }
        _ => Some(text.into_bytes()),
    }
}

/// Whether `text` starts with the line every pipeline opentide wrote starts
/// with ([`GENERATED_HEADER`]), in any case: through v0.16.0 it read
/// `# Generated by OpenTide — regenerate with`.
fn generated(text: &str) -> bool {
    text.trim_start_matches('\u{feff}')
        .get(..GENERATED_HEADER.len())
        .is_some_and(|start| start.eq_ignore_ascii_case(GENERATED_HEADER))
}

/// The variables the pipeline's jobs map: each enabled platform's tenants'
/// (`credentials`; a platform without tenants has no entry, and its jobs fall
/// back to the names its bundled platform file references), and with
/// `sharing`, `sharing.toml`'s destinations'.
/// A name the CI runner sets itself is warned about in `warnings`.
///
/// # Errors
///
/// A file the names come from cannot be read, or `sharing.toml` is not TOML.
fn pipeline_variables(
    stage: &stage::Stage,
    root: &Path,
    platforms: &[String],
    sharing: bool,
    warnings: &mut Vec<String>,
) -> Result<PipelineVariables, Box<Report>> {
    // Every enabled platform's tenants: the jobs that reach a tenant map
    // these from the CI secret store, whatever names they chose.
    let mut credentials = IndexMap::new();
    let mut backtest = IndexMap::new();
    let mut shared = Vec::new();
    for platform in platforms {
        let file = root
            .join(".opentide/configurations/platforms")
            .join(format!("{platform}.toml"));
        let text = configuration_text(stage, root, &file)?;
        // A platform with no tenants has no entry: its jobs fall back to the
        // names its bundled platform file references.
        let Some(text) = text.filter(|text| ci::has_tenants(text)) else {
            continue;
        };
        let names = ci::tenant_variables(&text);
        for name in &names {
            if ci::identity_token_request(name) {
                // The runner's own, named on purpose by a tenant that signs in
                // with OpenID Connect: never mapped, but the job needs a permission.
                warnings.push(identity_token_warning(
                    &format!(".opentide/configurations/platforms/{platform}.toml"),
                    name,
                ));
            } else if ci::runner_owned(name) {
                warnings.push(runner_owned_warning(
                    &format!(".opentide/configurations/platforms/{platform}.toml"),
                    name,
                ));
            }
        }
        backtest.insert(platform.clone(), backtest_variables(platform, &text));
        shared.extend(ci::tenants_accepting_both(platform, &text));
        credentials.insert(platform.clone(), names);
    }
    // The destinations `share push` reaches: the share job maps their
    // variables.
    let sharing_credentials = if sharing {
        let path = root.join(SHARING_FILE);
        let names = match configuration_text(stage, root, &path)? {
            Some(text) => {
                opentide_schema::configuration::toml::parse(&text)
                    .map_err(|error| unread(root, &path, &error.message, Some(&error)))?;
                ci::env_references(&text)
            }
            None => Vec::new(),
        };
        for name in names.iter().filter(|name| ci::runner_owned(name)) {
            warnings.push(runner_owned_warning(SHARING_FILE, name));
        }
        names
    } else {
        Vec::new()
    };
    Ok(PipelineVariables {
        credentials,
        backtest,
        sharing: sharing_credentials,
        shared,
    })
}

/// The variables a backtest of `platform`'s tenants needs: each tenant's
/// `setup` with its `[tenants.backtest]` credential in place of the one it
/// replaces (the connectors' merge), so a read-only credential is mapped and
/// the deploy one is not; a tenant with no table, or a table that does not
/// merge (`opentide validate` says why), keeps its `setup`'s.
fn backtest_variables(platform: &str, text: &str) -> Vec<String> {
    let object = |value: Option<&toml::Value>| {
        value
            .and_then(|value| opentide_core::json::Json::from_serialize(value).ok())
            .and_then(|json| json.as_object().cloned())
    };
    let mut names: Vec<String> = Vec::new();
    for tenant in ci::tenants_of(text) {
        let Some(setup) = object(tenant.get("setup")) else {
            continue;
        };
        let name = tenant
            .get("name")
            .and_then(toml::Value::as_str)
            .unwrap_or_default();
        let merged = match object(tenant.get("backtest")) {
            Some(table) => {
                opentide_connectors::tenant::backtest_setup(platform, name, &setup, &table)
                    .map_or_else(|_| setup.clone(), |(merged, _)| merged)
            }
            None => setup,
        };
        names.extend(
            merged
                .values()
                .filter_map(opentide_core::json::Json::as_str)
                .filter_map(opentide_workspace::info::env_reference)
                .map(str::to_owned),
        );
    }
    names.sort();
    names.dedup();
    names
}

/// What the pipeline's jobs map from the CI secret store.
struct PipelineVariables {
    /// The tenants that accept both strategies, `<platform>/<tenant>`.
    shared: Vec<String>,
    /// Each platform's tenants' `setup` variables.
    credentials: IndexMap<String, Vec<String>>,
    /// Each platform's tenants' backtest variables ([`backtest_variables`]).
    backtest: IndexMap<String, Vec<String>>,
    /// `sharing.toml`'s destinations'.
    sharing: Vec<String>,
}

/// What a run did, or would do.
pub(crate) struct Run {
    /// The files written, relative to the repository, in order.
    pub(crate) files: Vec<(String, Option<Vec<u8>>, bool)>,
    /// The generated files a run removes: the drift pipeline's own file when
    /// `--no-drift` turns the run off.
    pub(crate) removals: Vec<String>,
    pub(crate) warnings: Vec<String>,
    pub(crate) platforms: Vec<String>,
    pub(crate) branch: String,
    /// The pipeline as rendered, whether or not it is written.
    pub(crate) pipeline: String,
}

/// What `setup ci` writes at `pipeline`: `None` for `--stdout`, which writes
/// nothing, and for a region that cannot be read, which is not replaced, as
/// a file that is not opentide's is not; else [`pipeline_bytes`].
fn written_bytes(
    args: &CiArgs,
    pipeline: &str,
    region: &Result<Option<String>, String>,
    before: Result<Option<String>, String>,
    text: String,
    warnings: &mut Vec<String>,
) -> Option<Vec<u8>> {
    match (args.stdout, region) {
        (true, Err(why)) => {
            warnings.push(format!(
                "the user-owned region of {pipeline} cannot be read ({why}), so this output has none"
            ));
            None
        }
        (true, Ok(_)) => None,
        (false, Err(why)) => {
            warnings.push(format!(
                "the user-owned region of {pipeline} cannot be read ({why}), so it was kept as it is; mark the region with one `{}` line and one `{}` line, or move the file, and run the command again.",
                ci::USER_BEGIN,
                ci::USER_END
            ));
            None
        }
        (false, Ok(_)) => pipeline_bytes(args.provider, pipeline, before, text, warnings),
    }
}

/// The provider-specific flags the provider does not have, each warned about.
fn ignored_flag_warnings(args: &CiArgs, warnings: &mut Vec<String>) {
    if args.explorer_pages && args.provider != Provider::GitHub {
        warnings.push(format!(
            "Explorer pages were not written for {}",
            args.provider.name()
        ));
    }
    if !args.variable_group.is_empty() && args.provider != Provider::Azure {
        warnings.push(format!(
            "--variable-group was ignored: only Azure Pipelines links Library variable groups, not {}",
            args.provider.name()
        ));
    }
    if args.app_token == Some(true) && args.provider != Provider::GitHub {
        warnings.push(format!(
            "--app-token was ignored: only GitHub Actions creates a GitHub App token, not {}",
            args.provider.name()
        ));
    }
}

/// The branch the pipeline deploys from: GitLab's `$CI_DEFAULT_BRANCH`, the
/// `--default-branch` given, or the one detected (`warnings` says how).
fn pipeline_branch(
    args: &CiArgs,
    root: &Path,
    cx: &Context<'_>,
    warnings: &mut Vec<String>,
) -> String {
    match (&args.provider, &args.default_branch) {
        (Provider::GitLab, given) => {
            if given.is_some() {
                warnings.push(format!(
                    "GitLab pipelines publish to {GITLAB_DEFAULT_BRANCH}; --default-branch is ignored."
                ));
            }
            GITLAB_DEFAULT_BRANCH.to_owned()
        }
        (_, Some(given)) => given.clone(),
        (_, None) => {
            let (branch, source) = detect_default_branch(cx.env, root);
            warnings.extend(default_branch_warnings(cx.env, root, &branch, source));
            branch
        }
    }
}

/// The files of their own opentide writes beside the pipeline (GitHub,
/// Azure): the nightly drift run's and the staging cleanup's, written whole,
/// as opentide owns them; `--stdout` prints only the pipeline. The cleanup
/// belongs to the staging job, so it is written only with the pipeline
/// (`pipeline_written`): a pipeline the user owns keeps no cleanup of ours.
fn own_files(
    args: &CiArgs,
    root: &Path,
    options: &ci::Options,
    pipeline_written: bool,
    files: &mut Vec<(String, Option<Vec<u8>>, bool)>,
) -> Result<(), Box<Report>> {
    let fail = |error: ci::RenderError| Box::new(Report::error(COMMAND, error.to_string()));
    let cleanup = if pipeline_written || args.stdout {
        ci::render_cleanup(options).map_err(fail)?
    } else {
        None
    };
    let rendered = [
        ci::render_drift(options).map_err(fail)?,
        ci::render_exclusions(options).map_err(fail)?,
        cleanup,
    ];
    for (path, text) in rendered.into_iter().flatten() {
        let target = root.join(path);
        files.push((
            path.to_owned(),
            (!args.stdout).then(|| text.into_bytes()),
            target.exists(),
        ));
    }
    Ok(())
}

/// The files of their own jobs that this run removes: a job turned off.
fn file_removals(
    stage: &stage::Stage,
    args: &CiArgs,
    root: &Path,
    options: &ci::Options,
    pipeline_written: bool,
) -> Result<Vec<String>, Box<Report>> {
    let mut removals = drift_file_removal(stage, args, root, options)?;
    removals.extend(own_file_removal(
        stage,
        args,
        root,
        options.provider.exclusions_path(),
        options.exclusions,
    )?);
    removals.extend(cleanup_file_removal(
        stage,
        args,
        root,
        options,
        pipeline_written,
    )?);
    Ok(removals)
}

/// `setup ci`: everything but the writing.
pub(crate) fn prepare(
    stage: &stage::Stage,
    args: &CiArgs,
    root: &Path,
    cx: &Context<'_>,
) -> Result<Run, Box<Report>> {
    let promotion = promotion_override(
        root,
        args.promotion,
        args.promotion_target.as_deref(),
        || statuses(root, cx),
    )?;
    let platforms = enabled_platforms(stage, root)?;
    let mut warnings = Vec::new();
    if platforms.is_empty() {
        warnings.push(NO_PLATFORMS_WARNING.to_owned());
    }
    ignored_flag_warnings(args, &mut warnings);
    let branch = pipeline_branch(args, root, cx, &mut warnings);
    let PipelineVariables {
        credentials,
        backtest: backtest_credentials,
        sharing: sharing_credentials,
        shared: shared_tenants,
    } = pipeline_variables(stage, root, &platforms, args.sharing, &mut warnings)?;
    let mut options = ci::Options {
        provider: args.provider,
        platforms: platforms.clone(),
        staging: args.staging,
        inflight: args.inflight,
        sharing: args.sharing,
        lint_changed: args.lint_changed,
        explorer_pages: args.explorer_pages,
        python_version: args.python_version.clone(),
        opentide_version: cx.version.to_owned(),
        default_branch: branch.clone(),
        docs_output: "docs".to_owned(),
        rules_folder: rules_folder(root, cx),
        credentials,
        sharing_credentials,
        backtest_credentials,
        variable_groups: Vec::new(),
        app_token: false,
        prune: true,
        drift: false,
        drift_options: ci::DriftOptions::default(),
        exclusions: false,
        exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
        backtest: false,
        backtest_platforms: ci::backtest_platforms()
            .into_iter()
            .map(str::to_owned)
            .collect(),
        shared_tenants,
        user_region: None,
    };
    let pipeline = args.provider.path();
    let existing = root.join(pipeline);
    let before = files::read_text(stage, &existing);
    apply_existing(&mut options, args, pipeline, &before, &mut warnings)?;
    warnings.extend(ci::shared_tenants_warning(&options));
    let region = user_region(&before);
    options.user_region = region.clone().unwrap_or(None);
    let text = ci::render(&options)
        .map_err(|error| Box::new(Report::error(COMMAND, error.to_string())))?;
    let exists = existing.exists() || !matches!(before, Ok(None));
    let rendered = text.clone();
    let bytes = written_bytes(args, pipeline, &region, before, text, &mut warnings);
    let mut files = vec![(pipeline.to_owned(), bytes, exists)];
    let pipeline_written = files[0].1.is_some();
    let removals = file_removals(stage, args, root, &options, pipeline_written)?;
    own_files(args, root, &options, pipeline_written, &mut files)?;
    if let Some(promotion) = promotion
        && let Some(content) = promotion.content
    {
        let relative = promotion
            .path
            .strip_prefix(root)
            .map_or_else(|_| promotion.path.clone(), Path::to_path_buf)
            .to_string_lossy()
            .replace('\\', "/");
        files.push((
            relative,
            Some(content.into_bytes()),
            promotion.path.exists(),
        ));
    }
    Ok(Run {
        files,
        removals,
        warnings,
        platforms,
        branch,
        pipeline: rendered,
    })
}

fn strings(items: &[String]) -> Json {
    Json::Array(items.iter().map(Json::str).collect())
}

/// The values `setup ci` writes into a pipeline as they are: a usage error
/// (exit 2) for a `--default-branch` or `--python-version` the pipeline
/// cannot hold.
pub(crate) fn check_pipeline_values(args: &CiArgs) -> Result<(), Box<Report>> {
    if let Some(branch) = &args.default_branch
        && !is_valid_branch_name(branch)
    {
        return Err(bad_parameter(
            &format!(
                "{} cannot be written into a pipeline; use letters, digits, '.', '_', '/' and '-'",
                repr(branch)
            ),
            &["--default-branch"],
            Some("--default-branch"),
        ));
    }
    if let Some(group) = args
        .variable_group
        .iter()
        .find(|group| !is_valid_group_name(group))
    {
        return Err(bad_parameter(
            &format!(
                "{} is not a variable group name; give the Library group's name as it is in Azure DevOps",
                repr(group)
            ),
            &["--variable-group"],
            Some("--variable-group"),
        ));
    }
    if args.drift_flags.strategy_all {
        return Err(bad_parameter(
            DRIFT_STRATEGY_ALL,
            &["--drift-strategy"],
            Some("--drift-strategy"),
        ));
    }
    if let Some(cron) = &args.drift_flags.schedule
        && let Err(reason) = ci::validate_cron(cron)
    {
        return Err(bad_parameter(
            &format!("{} is not a schedule: {reason}", repr(cron)),
            &["--drift-schedule"],
            Some("--drift-schedule"),
        ));
    }
    exclusions::check(&args.exclusions_flags)?;
    if !is_supported_python(&args.python_version, args.provider) {
        let hint = if args.provider == Provider::GitLab {
            "use 3.11 or later, as 3.12 or 3.12.4 (GitLab's job image `python:<version>-slim` needs a version, not 3.x)"
        } else {
            "use 3.11 or later, as 3.12, 3.12.4 or 3.x"
        };
        return Err(bad_parameter(
            &format!(
                "{} is not a Python version opentide installs on; {hint}",
                repr(&args.python_version)
            ),
            &["--python-version"],
            Some("--python-version"),
        ));
    }
    Ok(())
}

/// A Python version the jobs of `provider` can install opentide on, as the
/// provider reads it: `3.<minor>` or `3.<minor>.<patch>` in digits without
/// a leading zero, minor 11 or later (the package's `requires-python`), or
/// `3.x` (the latest 3) on GitHub and Azure, whose setup steps take it; a
/// GitLab job runs the image `python:<version>-slim`, and `python:3.x-slim`
/// does not exist.
pub fn is_supported_python(version: &str, provider: Provider) -> bool {
    if version == "3.x" {
        return provider != Provider::GitLab;
    }
    let parts: Vec<&str> = version.split('.').collect();
    let number = |part: &&str| {
        !part.is_empty()
            && part.len() <= 4
            && part.bytes().all(|byte| byte.is_ascii_digit())
            && (*part == "0" || !part.starts_with('0'))
    };
    matches!(parts.len(), 2 | 3)
        && parts.iter().all(number)
        && parts[0] == "3"
        && parts[1].parse::<u16>().is_ok_and(|minor| minor >= 11)
}

/// `opentide setup ci <provider>`.
pub fn ci(args: &CiArgs, cx: &Context<'_>) -> Report {
    if let Err(report) = check_pipeline_values(args) {
        return *report;
    }
    if let Err(report) = check_ci_flags(args, cx) {
        return *report;
    }
    let shown = match target(args, cx) {
        Ok(shown) => shown,
        Err(report) => return *report,
    };
    let root = resolved(cx.cwd, &shown);
    if args.stdout {
        return stdout_report(args, &root, cx);
    }
    if !args.plan && !args.yes {
        match confirm(&shown, &root, cx) {
            Ok(true) => {}
            Ok(false) => {
                let mut report = Report::completed(COMMAND, Object::new());
                report.outcome.status = Status::Skipped;
                report.outcome.message = "CI/CD setup cancelled".into();
                return report;
            }
            Err(report) => return *report,
        }
    }
    let run = match prepare(&stage::Stage::new(), args, &root, cx) {
        Ok(run) => run,
        Err(report) => return *report,
    };
    if args.plan {
        return plan(&root, &run);
    }
    if let Err(report) = write_ci_files(&root, &run) {
        return *report;
    }
    ci_report(args, &root, cx, run)
}

/// The flag combinations `setup ci` refuses before it does anything.
fn check_ci_flags(args: &CiArgs, cx: &Context<'_>) -> Result<(), Box<Report>> {
    if !args.group_only.is_empty() {
        let verb = if args.group_only.len() == 1 {
            "configures"
        } else {
            "configure"
        };
        return Err(bad_parameter(
            &format!(
                "{} {verb} `opentide setup` itself and would be ignored by `opentide setup ci`.",
                args.group_only.join(", ")
            ),
            &[],
            None,
        ));
    }
    if args.stdout && cx.mode == Mode::Json {
        return Err(bad_parameter(
            "--stdout prints the pipeline as text, which --json cannot carry; drop one of them",
            &["--stdout"],
            Some("--stdout"),
        ));
    }
    if args.stdout && args.plan {
        return Err(bad_parameter(
            "--stdout and --plan cannot be combined: --plan lists the files, --stdout prints the pipeline",
            &["--stdout"],
            Some("--stdout"),
        ));
    }
    Ok(())
}

/// Writes the files of `run` under `root`; the first failure is the
/// report.
fn write_ci_files(root: &Path, run: &Run) -> Result<(), Box<Report>> {
    for (relative, bytes, _) in &run.files {
        let Some(bytes) = bytes else { continue };
        let path = root.join(relative);
        let written = path
            .parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|()| std::fs::write(&path, bytes));
        if let Err(error) = written {
            return Err(Box::new(Report::error(
                COMMAND,
                format!("{}: {error}", path.display()),
            )));
        }
    }
    for relative in &run.removals {
        let path = root.join(relative);
        if let Err(error) = std::fs::remove_file(&path)
            && error.kind() != std::io::ErrorKind::NotFound
        {
            return Err(Box::new(Report::error(
                COMMAND,
                format!("{}: {error}", path.display()),
            )));
        }
    }
    Ok(())
}

/// The report of a `setup ci` run whose files are written.
fn ci_report(args: &CiArgs, root: &Path, cx: &Context<'_>, run: Run) -> Report {
    let files: Vec<String> = run
        .files
        .iter()
        .filter(|(_, bytes, _)| bytes.is_some())
        .map(|(path, _, _)| path.clone())
        .collect();
    // A pipeline the user wrote, kept (`prepare`), as `setup --ci` reports it.
    let skipped: Vec<String> = run
        .files
        .iter()
        .filter(|(_, bytes, _)| bytes.is_none())
        .map(|(path, _, _)| path.clone())
        .collect();
    let mut fields = vec![
        (
            "path".into(),
            Json::str(root.to_string_lossy().into_owned()),
        ),
        ("ci".into(), Json::str(args.provider.name())),
        ("platforms".into(), strings(&run.platforms)),
        ("default_branch".into(), Json::str(&run.branch)),
        ("files".into(), strings(&files)),
    ];
    if !skipped.is_empty() {
        fields.push(("skipped".into(), strings(&skipped)));
    }
    if !run.removals.is_empty() {
        fields.push(("removed".into(), strings(&run.removals)));
    }
    let mut report = Report::completed(COMMAND, fields);
    report.outcome.message = match files.as_slice() {
        [] if !run.removals.is_empty() => format!("Removed {}", run.removals.join(", ")),
        [] => {
            report.outcome.status = Status::Skipped;
            "Nothing written".to_owned()
        }
        [one] => format!("Wrote {one}"),
        many => format!("Wrote {} files", many.len()),
    };
    report.warnings = unique(run.warnings);
    if cx.mode != Mode::Json {
        let rows: Vec<Vec<Text>> = files
            .iter()
            .map(|path| {
                vec![
                    Text::styled(path, &Style::new().bold()),
                    Text::styled(purpose(path), &Style::new().dimmed()),
                ]
            })
            .collect();
        let mut lines: Vec<Text> = columns(&rows, 3, &[])
            .into_iter()
            .map(|row| {
                let mut line = Text::plain("  ");
                line.append_text(&row);
                line
            })
            .collect();
        lines.push(Text::default());
        report.body = vec![Block::Lines(lines)];
    }
    report
}

/// `--stdout`: the pipeline the run would write, on stdout and nothing else;
/// the warnings go to stderr as always.
fn stdout_report(args: &CiArgs, root: &Path, cx: &Context<'_>) -> Report {
    let run = match prepare(&stage::Stage::new(), args, root, cx) {
        Ok(run) => run,
        Err(report) => return *report,
    };
    let mut report = Report::completed(COMMAND, Object::new());
    report.outcome.message = format!("Printed the {} pipeline", args.provider.label());
    // `body_only` skips the result's own warnings, so they go to stderr here.
    let warnings = unique(run.warnings);
    if !cx.quiet {
        report
            .body
            .push(Block::Stderr(cx.terminal.stderr.warnings(&warnings)));
    }
    report.body_only = true;
    report.body.push(Block::Raw(run.pipeline));
    report.warnings = warnings;
    report
}

/// What a written file is for, as the summary lists it.
fn purpose(path: &str) -> &'static str {
    const PURPOSES: [(&str, &str); 9] = [
        (
            ".github/workflows/opentide-exclusions.yml",
            "GitHub Actions nightly exclusions job",
        ),
        (
            "opentide-exclusions.yml",
            "Azure Pipelines nightly exclusions job",
        ),
        (
            ".github/workflows/opentide-drift.yml",
            "GitHub Actions nightly drift run",
        ),
        ("opentide-drift.yml", "Azure Pipelines nightly drift run"),
        (
            ".github/workflows/opentide-staging-cleanup.yml",
            "GitHub Actions staging cleanup",
        ),
        (
            "opentide-staging-cleanup.yml",
            "Azure Pipelines staging cleanup",
        ),
        (".github/workflows/", "GitHub Actions pipeline"),
        (".gitlab-ci.yml", "GitLab CI pipeline"),
        ("azure-pipelines", "Azure Pipelines pipeline"),
    ];
    PURPOSES
        .iter()
        .find(|(prefix, _)| path.starts_with(prefix) || path == prefix.trim_end_matches('/'))
        .map_or("", |(_, purpose)| purpose)
}

/// What the plan says of a file: `skip` when it is kept as it is, `merge`
/// when the step writes over it, `create` when it is new.
fn plan_action(written: bool, existed: bool) -> &'static str {
    match (written, existed) {
        (false, _) => "skip",
        (true, true) => "merge",
        (true, false) => "create",
    }
}

/// The `--plan` document: the step's files, the counts and the outcome line
/// (`plan_payload`).
fn plan(root: &Path, run: &Run) -> Report {
    let mut created = 0;
    let mut merged = 0;
    let mut skipped = 0;
    let files: Vec<Json> = run
        .files
        .iter()
        .map(|(path, bytes, existed)| {
            let action = plan_action(bytes.is_some(), *existed);
            match action {
                "skip" => skipped += 1,
                "merge" => merged += 1,
                _ => created += 1,
            }
            Json::object([("path", Json::str(path)), ("action", Json::str(action))])
        })
        .collect();
    let removed = i64::try_from(run.removals.len()).unwrap_or(i64::MAX);
    let mut files = files;
    files.extend(
        run.removals
            .iter()
            .map(|path| Json::object([("path", Json::str(path)), ("action", Json::str("delete"))])),
    );
    let warnings = unique(run.warnings.clone());
    let writes = created + merged;
    let noun = if writes == 1 { "file" } else { "files" };
    let step = Json::object([
        ("step", Json::str("ci")),
        ("files", Json::Array(files)),
        ("warnings", strings(&warnings)),
    ]);
    let mut report = Report::completed(
        COMMAND,
        vec![
            ("plan".into(), Json::Bool(true)),
            (
                "path".into(),
                Json::str(root.to_string_lossy().into_owned()),
            ),
            ("steps".into(), Json::Array(vec![step])),
        ],
    );
    report.outcome.message = format!(
        "Plan: {writes} {noun} to write ({created} new, {merged} changed) · nothing written"
    );
    report.outcome.summary = Object::from([
        ("create".into(), Json::Int(created)),
        ("merge".into(), Json::Int(merged)),
        ("skip".into(), Json::Int(skipped)),
        ("delete".into(), Json::Int(removed)),
        ("steps".into(), Json::Int(1)),
    ]);
    report.outcome_kind = Some(OutcomeKind::Plan);
    report.warnings = warnings;
    let bold = Style::new().bold();
    let mut lines = vec![Text::styled("ci", &bold)];
    if run.files.is_empty() {
        lines.push(Text::styled("  nothing to write", &Style::new().dimmed()));
    } else {
        let rows: Vec<Vec<Text>> = run
            .files
            .iter()
            .map(|(path, bytes, existed)| {
                vec![
                    Text::plain(plan_action(bytes.is_some(), *existed)),
                    Text::styled(path, &bold),
                ]
            })
            .collect();
        lines.extend(columns(&rows, 2, &[]).into_iter().map(|row| {
            let mut line = Text::plain("  ");
            line.append_text(&row);
            line
        }));
    }
    lines.push(Text::default());
    report.body = vec![Block::Lines(lines)];
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The pipelines every release wrote are opentide's, `OpenTide` or
    /// `opentide`; a user's file that merely starts alike is not (#1656).
    #[test]
    fn generated_pipelines_are_known_by_their_first_line() {
        for ours in [
            "# Generated by opentide — regenerate with `opentide setup ci github`\nname: x\n",
            "# Generated by OpenTide — regenerate with `opentide setup ci gitlab`\n",
            "\u{feff}# GENERATED BY OPENTIDE — REGENERATE WITH x\n",
        ] {
            assert!(generated(ours), "{ours:?}");
        }
        for theirs in [
            "# generated by opentide-sync\nstages: [test]\n",
            "# GENERATED BY OPENTIDE TEAM\n",
            "# Generated by opentide - regenerate with `opentide setup ci github`\n",
            "stages: [test]\n",
            "",
        ] {
            assert!(!generated(theirs), "{theirs:?}");
        }
    }

    /// `--python-version` goes into the pipeline as written (#1656).
    #[test]
    fn python_versions_the_pipeline_can_hold() {
        let all = [Provider::GitHub, Provider::GitLab, Provider::Azure];
        for good in ["3.11", "3.12", "3.13.1", "3.14", "3.15", "3.12.0"] {
            assert!(all.iter().all(|p| is_supported_python(good, *p)), "{good}");
        }
        // 3.x is the latest 3 to setup-python and UsePythonVersion, as in
        // 0.28.1; GitLab has no `python:3.x-slim` image.
        assert!(is_supported_python("3.x", Provider::GitHub));
        assert!(is_supported_python("3.x", Provider::Azure));
        assert!(!is_supported_python("3.x", Provider::GitLab));
        for bad in [
            "2.7",
            "3.9",
            "3.10",
            "3",
            "3.",
            "3.X",
            "3.12.1.2",
            "abc\"; x",
            "3.12\nevil: true",
            "",
            " 3.12",
            "3.12-slim",
            "3.13t",
            "4.0x",
            "03.12",
            "3.010",
            "3.12.01",
            "3.99999",
        ] {
            assert!(all.iter().all(|p| !is_supported_python(bad, *p)), "{bad:?}");
        }
    }

    #[test]
    fn resolved_joins_folds_and_keeps_the_missing_tail() {
        let dir = tempfile::tempdir().unwrap();
        let root = soft_canonicalize::soft_canonicalize(dir.path()).unwrap();
        std::fs::create_dir(root.join("a")).unwrap();
        assert_eq!(
            resolved(&root, Path::new("a/./b/../new/file")),
            root.join("a").join("new").join("file")
        );
        assert_eq!(resolved(&root, Path::new(".")), root);
        assert_eq!(resolved(&root, &root.join("a")), root.join("a"));
    }

    /// `..` after a link climbs from where the link points, not from the
    /// link's own folder.
    #[cfg(unix)]
    #[test]
    fn resolved_follows_a_link_before_its_parent_step() {
        let dir = tempfile::tempdir().unwrap();
        let root = soft_canonicalize::soft_canonicalize(dir.path()).unwrap();
        std::fs::create_dir_all(root.join("real").join("deep")).unwrap();
        std::os::unix::fs::symlink(root.join("real").join("deep"), root.join("link")).unwrap();
        assert_eq!(
            resolved(&root, Path::new("link/../ws")),
            root.join("real").join("ws")
        );
    }

    fn backtest_args(choice: Option<bool>) -> CiArgs {
        CiArgs {
            provider: Provider::GitHub,
            path: None,
            group_path: None,
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            promotion: None,
            promotion_target: None,
            python_version: "3.12".into(),
            explorer_pages: false,
            variable_group: Vec::new(),
            app_token: None,
            prune: None,
            drift: None,
            drift_flags: DriftFlags::default(),
            exclusions: None,
            exclusions_flags: ExclusionsFlags::default(),
            backtest: choice,
            stdout: false,
            default_branch: None,
            plan: false,
            yes: true,
            group_only: Vec::new(),
        }
    }

    /// `--backtest` / `--no-backtest` win; a new pipeline has the step; an
    /// existing pipeline opentide wrote keeps what its header records (and
    /// says so); a file that is not opentide's counts as a new pipeline.
    #[test]
    fn the_backtest_toggle_is_on_for_a_new_pipeline_and_kept_from_an_old_one() {
        let recorded =
            "# Generated by opentide — regenerate with `opentide setup ci github --backtest`
";
        let unrecorded = "# Generated by opentide — regenerate with `opentide setup ci github`
";
        let theirs = "# regenerate with `opentide setup ci github --backtest`
name: mine
";
        let kept_note = "keeping --backtest from p.yml: the backtest steps stay; pass --no-backtest to turn them off";
        type Case = (Option<bool>, Result<Option<String>, String>, bool, bool);
        let cases: [Case; 9] = [
            (None, Ok(None), true, false),
            (None, Err("unreadable".to_owned()), true, false),
            (None, Ok(Some(recorded.to_owned())), true, true),
            (None, Ok(Some(unrecorded.to_owned())), false, false),
            (None, Ok(Some(theirs.to_owned())), true, false),
            (Some(false), Ok(Some(recorded.to_owned())), false, false),
            (Some(true), Ok(Some(unrecorded.to_owned())), true, false),
            (Some(true), Ok(None), true, false),
            (Some(false), Ok(None), false, false),
        ];
        for (choice, before, wanted, noted) in cases {
            let mut warnings = Vec::new();
            let got = backtest(&backtest_args(choice), "p.yml", &before, &mut warnings);
            assert_eq!(got, wanted, "{choice:?} {before:?}");
            let expected: Vec<&str> = if noted { vec![kept_note] } else { Vec::new() };
            assert_eq!(warnings, expected, "{choice:?} {before:?}");
        }
    }

    fn po(
        root: &Path,
        args: &CiArgs,
        statuses: impl FnOnce() -> Result<Vec<String>, String>,
    ) -> Result<Option<PromotionOverride>, Box<Report>> {
        promotion_override(
            root,
            args.promotion,
            args.promotion_target.as_deref(),
            statuses,
        )
    }

    #[test]
    fn branch_names_are_checked_as_the_pipelines_need() {
        for good in ["main", "release/v1.2", "feature_x-1", "on", "yes"] {
            assert!(is_valid_branch_name(good), "{good}");
        }
        for bad in [
            "", "a b", "-x", "$x", "2024", "1.0", "true", "null", "ma'in",
        ] {
            assert!(!is_valid_branch_name(bad), "{bad}");
        }
    }

    /// The groups an old Azure pipeline links get the checks a flag value
    /// gets: trimmed, each once, and one that would break the header comment
    /// is dropped with a warning; only plain `- group:` entries are read.
    #[test]
    fn groups_kept_from_the_old_file_are_checked_like_flag_values() {
        let args = CiArgs {
            provider: Provider::Azure,
            path: None,
            group_path: None,
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            promotion: None,
            promotion_target: None,
            python_version: "3.12".into(),
            explorer_pages: false,
            variable_group: Vec::new(),
            app_token: None,
            prune: None,
            drift: None,
            drift_flags: DriftFlags::default(),
            exclusions: None,
            exclusions_flags: ExclusionsFlags::default(),
            backtest: None,
            stdout: false,
            default_branch: None,
            plan: false,
            yes: true,
            group_only: Vec::new(),
        };
        let old = "# Generated by opentide — regenerate with `opentide setup ci azure`\nvariables:\n  - group: \" a \"\n  - group: \"bad\\nname\"\n  - group: a\n  - group: \"  \"\n  - group: ok\n";
        let mut warnings = Vec::new();
        let kept = variable_groups(
            &args,
            "azure-pipelines.yml",
            &Ok(Some(old.to_owned())),
            &mut warnings,
        );
        assert_eq!(kept, ["a", "ok"]);
        assert_eq!(
            warnings,
            [
                "dropping variable group \"bad\\nname\", \"\" from azure-pipelines.yml: not a name `--variable-group` accepts",
                "keeping variable groups a, ok from azure-pipelines.yml; pass --variable-group to replace them",
            ]
        );
        // A flag replaces them; another provider has none.
        let mut flagged = args.clone();
        flagged.variable_group = vec!["x".into()];
        assert_eq!(
            variable_groups(
                &flagged,
                "azure-pipelines.yml",
                &Ok(Some(old.to_owned())),
                &mut Vec::new()
            ),
            ["x"]
        );
        let mut github = args;
        github.provider = Provider::GitHub;
        assert!(
            variable_groups(
                &github,
                ".github/workflows/opentide.yml",
                &Ok(Some(old.to_owned())),
                &mut Vec::new()
            )
            .is_empty()
        );
    }

    #[test]
    fn a_promotion_flag_appends_the_table_deploy_reads() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let args = |promotion: Option<bool>, target: Option<&str>| CiArgs {
            provider: Provider::GitHub,
            path: None,
            group_path: None,
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            promotion,
            promotion_target: target.map(str::to_owned),
            python_version: "3.12".into(),
            explorer_pages: false,
            variable_group: Vec::new(),
            app_token: None,
            prune: None,
            drift: None,
            drift_flags: DriftFlags::default(),
            exclusions: None,
            exclusions_flags: ExclusionsFlags::default(),
            backtest: None,
            stdout: false,
            default_branch: None,
            plan: false,
            yes: true,
            group_only: Vec::new(),
        };
        let statuses = || Ok(vec!["STAGING".to_owned(), "PRODUCTION".to_owned()]);
        // The defaults already say so: nothing to write.
        assert!(
            po(root, &args(Some(true), None), statuses)
                .unwrap()
                .is_none()
        );
        let written = po(root, &args(Some(false), Some("STAGING")), statuses)
            .unwrap()
            .unwrap();
        assert_eq!(
            written.content.as_deref(),
            Some("[promotion]\nenabled = false\npromotion_target = \"STAGING\"\n")
        );
        let config = root.join(".opentide/configurations");
        std::fs::create_dir_all(&config).unwrap();
        std::fs::write(config.join("deployment.toml"), "[x]\na = 1\n").unwrap();
        let appended = po(root, &args(Some(false), None), statuses)
            .unwrap()
            .unwrap();
        assert_eq!(
            appended.content.as_deref(),
            Some("[x]\na = 1\n\n[promotion]\nenabled = false\n")
        );
        std::fs::write(
            config.join("deployment.toml"),
            "[promotion]\nenabled = false\n",
        )
        .unwrap();
        let same = po(root, &args(Some(false), None), statuses)
            .unwrap()
            .unwrap();
        assert!(same.content.is_none());
        let refused = po(root, &args(Some(true), None), statuses).unwrap_err();
        assert_eq!(
            refused.outcome.message,
            "--promotion: .opentide/configurations/deployment.toml already has a [promotion] table, which setup does not rewrite. Set enabled = true in it, or delete it and re-run setup."
        );
        let unknown = po(root, &args(None, Some("NOPE")), statuses).unwrap_err();
        assert_eq!(
            unknown.outcome.message,
            "--promotion-target: \"NOPE\" is not a status in this repository's deployment.toml; use one of: STAGING, PRODUCTION"
        );
        assert_eq!(unknown.outcome.exit_code, ExitCode::Usage);
    }

    /// A `deployment.toml` that cannot be read is refused and left as it
    /// is: read as empty, the override would replace the whole file.
    #[test]
    fn an_unreadable_deployment_file_is_refused_not_replaced() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let config = root.join(".opentide/configurations");
        std::fs::create_dir_all(&config).unwrap();
        let path = config.join("deployment.toml");
        let bytes = b"# caf\xe9\n[x]\na = 1\n".to_vec();
        std::fs::write(&path, &bytes).unwrap();
        let args = CiArgs {
            provider: Provider::GitHub,
            path: None,
            group_path: None,
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            promotion: Some(false),
            promotion_target: None,
            python_version: "3.12".into(),
            explorer_pages: false,
            variable_group: Vec::new(),
            app_token: None,
            prune: None,
            drift: None,
            drift_flags: DriftFlags::default(),
            exclusions: None,
            exclusions_flags: ExclusionsFlags::default(),
            backtest: None,
            stdout: false,
            default_branch: None,
            plan: false,
            yes: true,
            group_only: Vec::new(),
        };
        let refused = po(root, &args, || Ok(Vec::new())).unwrap_err();
        assert_eq!(refused.outcome.exit_code, ExitCode::Usage);
        assert!(
            refused.outcome.message.starts_with(
                "--no-promotion: .opentide/configurations/deployment.toml cannot be read ("
            ),
            "{}",
            refused.outcome.message
        );
        assert!(
            refused
                .outcome
                .message
                .ends_with("); fix it, then re-run setup."),
            "{}",
            refused.outcome.message
        );
        assert_eq!(std::fs::read(&path).unwrap(), bytes);
    }

    /// A removal that is already done is not an error; one that cannot be
    /// done is.
    #[test]
    fn a_removal_already_done_is_fine_and_one_that_fails_is_reported() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::write(root.join("gone.yml"), "x").unwrap();
        std::fs::create_dir(root.join("a-directory")).unwrap();
        let run = |removals: &[&str]| Run {
            files: Vec::new(),
            removals: removals.iter().map(|path| (*path).to_owned()).collect(),
            warnings: Vec::new(),
            platforms: Vec::new(),
            branch: "main".into(),
            pipeline: String::new(),
        };
        assert!(write_ci_files(root, &run(&["gone.yml"])).is_ok());
        assert!(!root.join("gone.yml").exists());
        // Already removed: still fine.
        assert!(write_ci_files(root, &run(&["gone.yml", "never-was.yml"])).is_ok());
        // `remove_file` on a directory fails with something else.
        let failed = write_ci_files(root, &run(&["a-directory"])).unwrap_err();
        assert!(
            failed.outcome.message.contains("a-directory"),
            "{}",
            failed.outcome.message
        );
    }

    /// `--stdout` writes nothing, so the run plans no removal either: a
    /// generated drift file is listed for removal only when files are written.
    #[test]
    fn a_stdout_run_plans_no_removal_of_the_generated_drift_file() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let path = Provider::GitHub.drift_path().unwrap();
        std::fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
        std::fs::write(
            root.join(path),
            "# Generated by opentide \u{2014} regenerate with `opentide setup ci github`\n",
        )
        .unwrap();
        let options = ci::Options {
            provider: Provider::GitHub,
            platforms: Vec::new(),
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            explorer_pages: false,
            python_version: "3.12".into(),
            opentide_version: "0.0.0".into(),
            default_branch: "main".into(),
            docs_output: "docs".into(),
            rules_folder: String::new(),
            credentials: IndexMap::new(),
            sharing_credentials: Vec::new(),
            variable_groups: Vec::new(),
            app_token: false,
            prune: true,
            drift: false,
            drift_options: ci::DriftOptions::default(),
            exclusions: false,
            exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
            backtest: false,
            backtest_platforms: Vec::new(),
            backtest_credentials: IndexMap::new(),
            shared_tenants: Vec::new(),
            user_region: None,
        };
        let mut args = backtest_args(None);
        let stage = stage::Stage::new();
        assert_eq!(
            drift_file_removal(&stage, &args, root, &options).unwrap(),
            vec![path.to_owned()]
        );
        args.stdout = true;
        assert!(
            drift_file_removal(&stage, &args, root, &options)
                .unwrap()
                .is_empty()
        );
    }

    /// The staging cleanup's file goes with the pipeline: a file there that
    /// is the user's refuses a run that writes the pipeline, but not one
    /// that keeps the user's own pipeline, which writes no cleanup either.
    #[test]
    fn a_users_cleanup_file_refuses_only_a_run_that_writes_the_pipeline() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let path = Provider::GitHub.cleanup_path().unwrap();
        std::fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
        std::fs::write(root.join(path), "name: mine\n").unwrap();
        let options = ci::Options {
            provider: Provider::GitHub,
            platforms: Vec::new(),
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            explorer_pages: false,
            python_version: "3.12".into(),
            opentide_version: "0.0.0".into(),
            default_branch: "main".into(),
            docs_output: "docs".into(),
            rules_folder: String::new(),
            credentials: IndexMap::new(),
            sharing_credentials: Vec::new(),
            variable_groups: Vec::new(),
            app_token: false,
            prune: true,
            drift: false,
            drift_options: ci::DriftOptions::default(),
            exclusions: false,
            exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
            backtest: false,
            backtest_platforms: Vec::new(),
            backtest_credentials: IndexMap::new(),
            shared_tenants: Vec::new(),
            user_region: None,
        };
        let mut args = backtest_args(None);
        let stage = stage::Stage::new();
        let refused = cleanup_file_removal(&stage, &args, root, &options, true).unwrap_err();
        assert!(
            refused
                .outcome
                .message
                .contains("was not generated by opentide"),
            "{}",
            refused.outcome.message
        );
        assert!(
            cleanup_file_removal(&stage, &args, root, &options, false)
                .unwrap()
                .is_empty()
        );
        // `--stdout` prints the cleanup whatever the pipeline: still refused.
        args.stdout = true;
        assert!(cleanup_file_removal(&stage, &args, root, &options, false).is_err());
    }

    /// A drift option set in the existing pipeline's header is kept only
    /// when some option the run keeps is recorded there as well: a flag
    /// that overrides every recorded option, or an old pipeline that
    /// recorded none, keeps nothing to warn about.
    #[test]
    fn the_kept_drift_options_are_warned_about_only_when_both_the_header_and_the_run_have_some() {
        let with = |old: &str| {
            format!(
                "# Generated by opentide \u{2014} regenerate with `opentide setup ci github --drift{old}`\n"
            )
        };
        let options = |drift_options: ci::DriftOptions| ci::Options {
            provider: Provider::GitHub,
            platforms: Vec::new(),
            staging: true,
            inflight: true,
            sharing: false,
            lint_changed: false,
            explorer_pages: false,
            python_version: "3.12".into(),
            opentide_version: "0.0.0".into(),
            default_branch: "main".into(),
            docs_output: "docs".into(),
            rules_folder: String::new(),
            credentials: IndexMap::new(),
            sharing_credentials: Vec::new(),
            variable_groups: Vec::new(),
            app_token: false,
            prune: true,
            drift: true,
            drift_options,
            exclusions: false,
            exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
            backtest: false,
            backtest_platforms: Vec::new(),
            backtest_credentials: IndexMap::new(),
            shared_tenants: Vec::new(),
            user_region: None,
        };
        let fix_pr = ci::DriftOptions {
            fix_pr: true,
            ..ci::DriftOptions::default()
        };
        let warn = |args: &CiArgs, old: &str, options: &ci::Options| {
            let mut warnings = Vec::new();
            drift_warnings(args, "p.yml", options, &Ok(Some(with(old))), &mut warnings);
            warnings
        };
        let plain = backtest_args(None);
        // Recorded and kept: warned.
        assert_eq!(
            warn(&plain, " --drift-fix-pr", &options(fix_pr.clone())),
            [
                "keeping --drift-fix-pr from p.yml: the nightly drift run keeps these options; pass the flag again to change one, or --no-drift and then --drift to start over"
            ]
        );
        // Recorded, but a flag replaces it: nothing is kept.
        let mut flagged = backtest_args(None);
        flagged.drift_flags.fix_pr = Some(false);
        assert!(
            warn(
                &flagged,
                " --drift-fix-pr",
                &options(ci::DriftOptions::default())
            )
            .is_empty()
        );
        // Nothing recorded: nothing to keep, whatever the run holds.
        assert!(warn(&plain, "", &options(fix_pr)).is_empty());
    }

    /// The context of a `--json` run from `cwd`.
    fn context<'a>(env: &'a Env, cwd: &'a Path) -> Context<'a> {
        Context {
            repo: None,
            env,
            cwd,
            mode: Mode::Json,
            version: "0.0.0",
            quiet: false,
            terminal: crate::commands::Terminal::plain(Mode::Json),
            interrupt: crate::app::Interrupt::default(),
            stderr: std::sync::Arc::new(std::sync::Mutex::new(std::io::sink())),
            proxy: None,
        }
    }

    fn bare_env() -> Env {
        Env::from_pairs([("GIT_CONFIG_NOSYSTEM", "1")])
    }

    /// `files` written under `root`, their folders made.
    fn holding(root: &Path, files: &[(&str, &str)]) {
        for (path, text) in files {
            let path = root.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
    }

    fn texts(values: &[&str]) -> Vec<String> {
        values.iter().map(|value| (*value).to_owned()).collect()
    }

    // `/r` is not an absolute path on Windows.
    #[cfg(unix)]
    #[test]
    fn a_relative_path_under_an_absolute_base_is_shown_as_given() {
        assert_eq!(shown_relative(Path::new("a/b"), Path::new("/r")), "a/b");
    }

    /// An explicit `--repo` replaces the default `.`, never a path that was
    /// named.
    #[test]
    fn the_repo_flag_replaces_only_the_default_path() {
        let dir = tempfile::tempdir().unwrap();
        let env = bare_env();
        let cases = [
            (Some("elsewhere"), ".", dir.path().join("elsewhere")),
            (Some("."), ".", PathBuf::from(".")),
            (Some("elsewhere"), "named", PathBuf::from("named")),
            (None, ".", PathBuf::from(".")),
        ];
        for (repo, path, wanted) in cases {
            let mut cx = context(&env, dir.path());
            cx.repo = repo;
            let mut args = backtest_args(None);
            args.path = Some(path.to_owned());
            assert_eq!(target(&args, &cx).unwrap(), wanted, "{repo:?} {path}");
        }
    }

    #[test]
    fn an_agent_is_told_to_add_yes_instead_of_being_asked() {
        for (vars, reader) in [
            (vec![("CLAUDECODE", "1")], "a coding agent (claudecode)"),
            (Vec::new(), "agent output mode"),
        ] {
            let env = Env::from_pairs(vars);
            let mut cx = context(&env, Path::new("/w"));
            cx.mode = Mode::Agent;
            let refused = confirm(Path::new("."), Path::new("/w"), &cx).unwrap_err();
            assert_eq!(refused.outcome.exit_code, ExitCode::Usage);
            assert_eq!(
                refused.outcome.failure.as_ref().unwrap().code,
                USAGE_NEEDS_INPUT
            );
            assert_eq!(
                refused.outcome.message,
                format!(
                    "Interactive setup does not prompt in {reader}. Add --yes to confirm this write."
                )
            );
        }
    }

    #[test]
    fn a_deployment_file_that_is_not_toml_is_refused_with_the_parsers_reason() {
        let dir = tempfile::tempdir().unwrap();
        holding(
            dir.path(),
            &[(".opentide/configurations/deployment.toml", "[x\n")],
        );
        let reason = "[x\n".parse::<toml::Table>().unwrap_err();
        let refused =
            promotion_override(dir.path(), Some(false), None, || Ok(Vec::new())).unwrap_err();
        assert_eq!(
            refused.outcome.message,
            format!(
                "--no-promotion: .opentide/configurations/deployment.toml is not valid TOML ({}); fix it, then re-run setup.",
                reason.message()
            )
        );
    }

    #[test]
    fn statuses_that_cannot_be_read_refuse_the_promotion_target() {
        let dir = tempfile::tempdir().unwrap();
        let refused =
            promotion_override(dir.path(), None, Some("STAGING"), || Err("boom".to_owned()))
                .unwrap_err();
        assert_eq!(
            refused.outcome.message,
            format!(
                "--promotion-target: cannot read the statuses of {}: boom",
                dir.path().display()
            )
        );
    }

    #[test]
    fn the_promotion_table_is_set_off_by_a_blank_line_whatever_the_file_ends_with() {
        let dir = tempfile::tempdir().unwrap();
        for before in ["[x]\na = 1", "[x]\na = 1\n", "[x]\na = 1\n\n"] {
            holding(
                dir.path(),
                &[(".opentide/configurations/deployment.toml", before)],
            );
            let written = promotion_override(dir.path(), Some(false), None, || Ok(Vec::new()))
                .unwrap()
                .unwrap();
            assert_eq!(
                written.content.as_deref(),
                Some("[x]\na = 1\n\n[promotion]\nenabled = false\n"),
                "{before:?}"
            );
        }
    }

    /// 1.3.0's Falco file is never read, and a folder is no platform file.
    #[test]
    fn only_platform_files_that_are_read_enable_a_platform() {
        let dir = tempfile::tempdir().unwrap();
        let enabled = "[platform]\nenabled = true\n";
        holding(
            dir.path(),
            &[
                (".opentide/configurations/platforms/elastic.toml", enabled),
                (
                    ".opentide/configurations/platforms/sysdig-falco.toml",
                    enabled,
                ),
                (".opentide/configurations/platforms/splunk.toml/keep", ""),
            ],
        );
        assert_eq!(
            enabled_platforms(&stage::Stage::new(), dir.path()).unwrap(),
            ["elastic"]
        );
    }

    /// A detached checkout names no branch to deploy from.
    #[test]
    fn a_repository_that_names_no_branch_is_warned_about_the_fallback() {
        let dir = tempfile::tempdir().unwrap();
        holding(
            dir.path(),
            &[
                (".git/HEAD", "0123456789012345678901234567890123456789\n"),
                (".git/objects/info/keep", ""),
                (".git/refs/heads/keep/keep", ""),
            ],
        );
        std::fs::remove_dir_all(dir.path().join(".git/refs/heads/keep")).unwrap();
        let env = bare_env();
        let (branch, source) = detect_default_branch(&env, dir.path());
        assert_eq!((branch.as_str(), source), ("main", "fallback"));
        assert_eq!(
            default_branch_warnings(&env, dir.path(), &branch, source),
            [
                "Found no origin/HEAD, checked-out branch or init.defaultBranch; the pipeline targets \"main\", which is not a branch of this repository. Re-run with --default-branch <branch>."
            ]
        );
    }

    /// The statuses a refused `--promotion-target` lists, as the merged
    /// configuration holds them.
    #[test]
    fn statuses_without_a_text_name_are_still_listed() {
        let env = bare_env();
        for (text, wanted) in [
            (
                "[[statuses]]\nname = 3\n\n[[statuses]]\nrank = 1\n",
                texts(&["3", "(no name)"]),
            ),
            ("statuses = \"PRODUCTION\"\n", Vec::new()),
        ] {
            let dir = tempfile::tempdir().unwrap();
            holding(
                dir.path(),
                &[(".opentide/configurations/deployment.toml", text)],
            );
            let cx = context(&env, dir.path());
            let got = statuses(dir.path(), &cx).unwrap();
            assert!(got.ends_with(&wanted), "{text:?}: {got:?}");
            assert_eq!(got.is_empty(), wanted.is_empty(), "{text:?}: {got:?}");
        }
    }

    #[test]
    fn only_a_pipeline_opentide_wrote_hands_on_its_variable_groups() {
        let mut args = backtest_args(None);
        args.provider = Provider::Azure;
        let mut warnings = Vec::new();
        let theirs = "variables:\n  - group: mine\n".to_owned();
        assert!(variable_groups(&args, "p.yml", &Ok(Some(theirs)), &mut warnings).is_empty());
        assert!(warnings.is_empty());
    }

    #[test]
    fn a_tenant_without_setup_asks_for_no_backtest_variable() {
        let text = "[[tenants]]\nname = \"bare\"\n\n[[tenants]]\nname = \"a\"\n[tenants.setup]\ntoken = \"$SENTINEL_TOKEN\"\n";
        assert_eq!(backtest_variables("sentinel", text), ["SENTINEL_TOKEN"]);
    }

    /// `ci` over an empty folder, with `change` made to the arguments.
    fn run_ci(root: &Path, change: impl FnOnce(&mut CiArgs)) -> Report {
        let env = bare_env();
        let mut args = backtest_args(None);
        args.path = Some(".".to_owned());
        args.default_branch = Some("main".to_owned());
        change(&mut args);
        ci(&args, &context(&env, root))
    }

    #[test]
    fn a_drift_flag_the_repository_cannot_take_is_a_usage_error() {
        let dir = tempfile::tempdir().unwrap();
        let schedule = run_ci(dir.path(), |args| {
            args.drift = Some(true);
            args.drift_flags.schedule = Some("nope".to_owned());
        });
        let reason = ci::validate_cron("nope").unwrap_err();
        assert_eq!(
            schedule.outcome.message,
            format!("--drift-schedule: \"nope\" is not a schedule: {reason}")
        );
        let platform = run_ci(dir.path(), |args| {
            args.drift = Some(true);
            args.drift_flags.platforms = texts(&["sentinel"]);
        });
        assert_eq!(
            platform.outcome.message,
            "--drift-platform: \"sentinel\" is not an enabled platform of this repository (enabled: none); enable it with `opentide setup platforms --sentinel`"
        );
        assert_eq!(platform.outcome.exit_code, ExitCode::Usage);
        assert!(!dir.path().join(".github").exists());
    }

    /// `--drift-platform` replaces the recorded platforms: they are not
    /// among the options said to be kept.
    #[test]
    fn a_drift_platform_flag_is_not_reported_as_kept() {
        let dir = tempfile::tempdir().unwrap();
        holding(
            dir.path(),
            &[
                (
                    ".opentide/configurations/platforms/elastic.toml",
                    "[platform]\nenabled = true\n",
                ),
                (
                    ".github/workflows/opentide.yml",
                    "# Generated by opentide \u{2014} regenerate with `opentide setup ci github --drift --drift-fix-pr`\n",
                ),
            ],
        );
        let report = run_ci(dir.path(), |args| {
            args.plan = true;
            args.drift_flags.platforms = texts(&["elastic"]);
        });
        let kept: Vec<&String> = report
            .warnings
            .iter()
            .filter(|warning| warning.starts_with("keeping --drift-"))
            .collect();
        assert_eq!(
            kept,
            [
                "keeping --drift-fix-pr from .github/workflows/opentide.yml: the nightly drift run keeps these options; pass the flag again to change one, or --no-drift and then --drift to start over"
            ]
        );
    }

    #[test]
    fn a_runner_owned_variable_in_the_sharing_file_is_warned_about() {
        let dir = tempfile::tempdir().unwrap();
        holding(
            dir.path(),
            &[(
                ".opentide/configurations/sharing.toml",
                "token = \"$GITHUB_TOKEN\"\n",
            )],
        );
        let report = run_ci(dir.path(), |args| {
            args.plan = true;
            args.sharing = true;
        });
        let wanted = runner_owned_warning(SHARING_FILE, "GITHUB_TOKEN");
        assert!(report.warnings.contains(&wanted), "{:?}", report.warnings);
    }

    #[test]
    fn explorer_pages_are_said_to_be_left_out_of_a_gitlab_pipeline() {
        let dir = tempfile::tempdir().unwrap();
        let report = run_ci(dir.path(), |args| {
            args.plan = true;
            args.provider = Provider::GitLab;
            args.explorer_pages = true;
        });
        assert!(
            report
                .warnings
                .contains(&"Explorer pages were not written for gitlab".to_owned()),
            "{:?}",
            report.warnings
        );
    }

    #[test]
    fn several_group_flags_are_named_as_configuring_setup_itself() {
        let dir = tempfile::tempdir().unwrap();
        let report = run_ci(dir.path(), |args| {
            args.group_only = texts(&["--ai", "--mcp"]);
        });
        assert_eq!(
            report.outcome.message,
            "--ai, --mcp configure `opentide setup` itself and would be ignored by `opentide setup ci`."
        );
    }

    /// A pipeline that cannot be written fails the run and says which.
    #[test]
    fn a_pipeline_that_cannot_be_written_fails_with_its_path() {
        let dir = tempfile::tempdir().unwrap();
        holding(dir.path(), &[(".github", "a file, not a folder")]);
        let report = run_ci(dir.path(), |_| {});
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        let path = resolved(dir.path(), Path::new(".")).join(".github/workflows/");
        assert!(
            report
                .outcome
                .message
                .starts_with(&path.display().to_string()),
            "{}",
            report.outcome.message
        );
    }

    #[test]
    fn stdout_prints_no_pipeline_over_a_platform_file_that_cannot_be_read() {
        let dir = tempfile::tempdir().unwrap();
        holding(
            dir.path(),
            &[(
                ".opentide/configurations/platforms/elastic.toml",
                "[platform\n",
            )],
        );
        let env = bare_env();
        let mut args = backtest_args(None);
        args.stdout = true;
        let mut cx = context(&env, dir.path());
        cx.mode = Mode::Plain;
        let report = ci(&args, &cx);
        assert_ne!(report.outcome.exit_code, ExitCode::Success);
        assert!(
            report.outcome.message.contains("elastic.toml"),
            "{}",
            report.outcome.message
        );
        assert!(report.body.is_empty());
    }

    /// An exclusions flag the job cannot take, and no file written.
    #[test]
    fn an_exclusions_flag_the_job_cannot_take_is_a_usage_error() {
        let recorded = "# Generated by opentide \u{2014} regenerate with `opentide setup ci github --exclusions --exclusions-unused 30d`\n";
        let not_both = "the job needs its tenant credentials to measure what the exclusions removed: give --exclusions-unused or --no-exclusions-rearm, not both (--no-exclusions and then --exclusions starts over)";
        type Change = fn(&mut CiArgs);
        let cases: [(Option<&str>, Change, String); 4] = [
            (
                None,
                |args| {
                    args.exclusions = Some(true);
                    args.exclusions_flags.unused = Some("0d".to_owned());
                },
                "--exclusions-unused: \"0d\" is not a window: give whole days from 1d to 90d, such as 30d".to_owned(),
            ),
            (
                None,
                |args| args.exclusions_flags.pr = Some(true),
                "--exclusions-pr: --exclusions-pr sets the nightly exclusions job: give --exclusions with it".to_owned(),
            ),
            (
                None,
                |args| {
                    args.exclusions = Some(true);
                    args.exclusions_flags.rearm = Some(false);
                    args.exclusions_flags.unused = Some("30d".to_owned());
                },
                format!("--exclusions-unused: {not_both}"),
            ),
            (
                Some(recorded),
                |args| args.exclusions_flags.rearm = Some(false),
                format!("--no-exclusions-rearm: {not_both}"),
            ),
        ];
        for (pipeline, change, message) in cases {
            let dir = tempfile::tempdir().unwrap();
            if let Some(pipeline) = pipeline {
                holding(dir.path(), &[(".github/workflows/opentide.yml", pipeline)]);
            }
            let report = run_ci(dir.path(), change);
            assert_eq!(report.outcome.message, message);
            assert_eq!(report.outcome.exit_code, ExitCode::Usage, "{message}");
        }
    }

    #[test]
    fn a_regenerated_pipeline_says_what_it_keeps_of_the_exclusions_job() {
        let dir = tempfile::tempdir().unwrap();
        holding(
            dir.path(),
            &[(
                ".github/workflows/opentide.yml",
                "# Generated by opentide \u{2014} regenerate with `opentide setup ci github --exclusions --exclusions-unused 30d`\n",
            )],
        );
        let report = run_ci(dir.path(), |args| args.plan = true);
        let kept: Vec<&String> = report
            .warnings
            .iter()
            .filter(|warning| warning.starts_with("keeping --exclusions"))
            .collect();
        assert_eq!(
            kept,
            [
                "keeping --exclusions from .github/workflows/opentide.yml: the nightly exclusions job stays; pass --no-exclusions to turn it off",
                "keeping --exclusions-unused 30d from .github/workflows/opentide.yml: the nightly exclusions job keeps these options; pass the flag again to change one, or --no-exclusions and then --exclusions to start over",
            ]
        );
    }
}

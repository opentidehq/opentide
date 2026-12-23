//! `opentide migrate` with no subcommand: rewrite the Sentinel and Microsoft
//! Defender `exclusions` written before exclusions 1.0 (`query`, `tenant`),
//! which `validate` refuses (exclusions 1.0, "Upgrade").
//!
//! The edits are `opentide_schema::migration::exclusions`; this module reads
//! the rules of the workspace's rule folder, takes the names of
//! `exclusions.toml` and its `max_lifetime`, and writes. Every file is read
//! before any is written: while an entry needs `--exclusions-owner` or
//! `--exclusions-expire-in`, nothing is written and the run exits 2, so an
//! owner or an end is never invented.
//!
//! Verus: out of scope (rule 3): reads files, adds a number of days to a date and reports

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use opentide_schema::configuration::backtest::today_utc;
use opentide_schema::migration::exclusions::{Fill, Migrated, migrate};
use opentide_workspace::{OsFs, root};

use super::migrate::NEEDS_HUMAN_DECISION;
use super::result::{ExitCode, Status};
use super::{ISSUES_FOUND, Report, placement};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::outcome::OutcomeKind;

/// The command's name.
pub const COMMAND: &str = "migrate";

const OWNER: &str = "--exclusions-owner";
const EXPIRE_IN: &str = "--exclusions-expire-in";

/// The parsed options.
#[derive(Debug, Clone, Default)]
pub struct Args {
    /// `--apply`: write the files (default: report only).
    pub apply: bool,
    /// `--exclusions-owner`.
    pub owner: Option<String>,
    /// `--exclusions-expire-in`, in days.
    pub expire_in: Option<i32>,
}

impl From<&crate::tree::MigrateArgs> for Args {
    fn from(args: &crate::tree::MigrateArgs) -> Self {
        Self {
            apply: args.apply,
            owner: args.exclusions_owner.clone(),
            expire_in: args.exclusions_expire_in,
        }
    }
}

/// `--exclusions-owner`: the text an entry's `owner` takes.
///
/// # Errors
///
/// A blank name, or one with a control character.
pub fn owner(text: &str) -> Result<String, String> {
    if text.trim().is_empty() || text.chars().any(char::is_control) {
        return Err("expected a team or person, on one line".to_owned());
    }
    Ok(text.to_owned())
}

/// `--exclusions-expire-in`: `<n>d`, a whole number of days from 1.
///
/// # Errors
///
/// Anything else.
pub fn days(text: &str) -> Result<i32, String> {
    text.strip_suffix('d')
        .filter(|digits| digits.bytes().all(|byte| byte.is_ascii_digit()))
        .and_then(|digits| digits.parse::<i32>().ok())
        .filter(|days| *days >= 1)
        .ok_or_else(|| "expected a whole number of days from 1, such as 90d".to_owned())
}

/// Runs the command in the workspace `repo`, `env` and `cwd` place.
pub fn run(args: &Args, repo: Option<&str>, env: &Env, cwd: &Path) -> Report {
    run_on(args, repo, env, cwd, today_utc())
}

/// [`run`] on the date `today`, which `--exclusions-expire-in` counts from.
fn run_on(
    args: &Args,
    repo: Option<&str>,
    env: &Env,
    cwd: &Path,
    today: jiff::civil::Date,
) -> Report {
    if let Some(refused) = super::no_workspace(COMMAND, repo, env, cwd) {
        return refused;
    }
    let (_, options) = placement(repo, env, cwd);
    let roots = root::resolve(&OsFs, &options);
    let config = match opentide_workspace::config::load(&OsFs, &roots) {
        Ok(config) => config,
        Err(error) => return Report::error(COMMAND, error.to_string()),
    };
    let shared = &config.resolved.exclusions;
    let longest = shared.settings.max_lifetime_days;
    let expires = match args.expire_in {
        Some(days) if days > longest => {
            return Report::usage(
                COMMAND,
                format!(
                    "{EXPIRE_IN} {days}d is longer than the workspace's max_lifetime ({longest}d): \
                     validate would refuse the entries (exclusion_lifetime)"
                ),
                crate::envelope::code::USAGE_ERROR,
                EXPIRE_IN,
                None,
                &[],
            );
        }
        Some(days) => match jiff::Span::new()
            .try_days(days)
            .and_then(|span| today.checked_add(span))
        {
            Ok(date) => Some(date.to_string()),
            Err(error) => return Report::error(COMMAND, format!("{EXPIRE_IN}: {error}")),
        },
        None => None,
    };
    // Where the rules are: `paths.toml`'s rule folder, else `objects/rules`.
    let rules = config.folder("rule").map_or_else(
        || roots.workspace.join("objects").join("rules"),
        Path::to_path_buf,
    );
    let taken: BTreeSet<String> = shared
        .entries
        .iter()
        .map(|entry| entry.name.clone())
        .collect();
    let fill = Fill {
        owner: args.owner.as_deref(),
        expires: expires.as_deref(),
        taken: &taken,
    };
    match rewrite(&roots.workspace, &rules, &fill, args.apply) {
        Ok(migration) => report(&migration, args),
        Err(message) => Report::error(COMMAND, message),
    }
}

/// A whole run's outcome.
#[derive(Debug, Default)]
struct Migration {
    scanned: usize,
    entries: usize,
    changed_files: Vec<String>,
    /// Relative path and why it was left alone, in the order found.
    failed_files: Vec<(String, String)>,
    /// The options an entry needs and the run was not given.
    missing: Vec<&'static str>,
    /// The files whose entries need them.
    waiting: Vec<String>,
}

/// A rule file's text: its bytes as UTF-8.
fn read_text(path: &Path) -> Result<String, String> {
    opentide_workspace::read_bounded(path)
        .map_err(|error| error.to_string())
        .and_then(|bytes| String::from_utf8(bytes).map_err(|_| "not UTF-8".to_owned()))
}

/// Every rule file under `rules`, in path order, rewritten where it holds an
/// old entry; written only with `apply`, and only when no entry lacks what
/// `fill` does not give. Paths are shown relative to `root`.
fn rewrite(root: &Path, rules: &Path, fill: &Fill<'_>, apply: bool) -> Result<Migration, String> {
    let mut paths: Vec<PathBuf> = walkdir::WalkDir::new(rules)
        .min_depth(1)
        .into_iter()
        .filter_map(Result::ok)
        .map(walkdir::DirEntry::into_path)
        .filter(|path| {
            path.extension()
                .is_some_and(|ext| ext == "yaml" || ext == "yml")
                && path.is_file()
        })
        .collect();
    paths.sort_by(|a, b| a.components().cmp(b.components()));
    let mut migration = Migration::default();
    let mut writes: Vec<(PathBuf, String)> = Vec::new();
    let (mut needs_owner, mut needs_expires) = (false, false);
    for path in paths {
        let relative = relative(&path, root);
        let text = match read_text(&path) {
            Ok(text) => text,
            Err(reason) => {
                migration
                    .failed_files
                    .push((relative, format!("unreadable: {reason}")));
                continue;
            }
        };
        migration.scanned += 1;
        // Only a file that names the key can hold an entry.
        if !text.contains("exclusions") {
            continue;
        }
        let (bom, body) = match text.strip_prefix('\u{feff}') {
            Some(body) => (Some('\u{feff}'), body),
            None => (None, text.as_str()),
        };
        match migrate(body, fill) {
            Ok(None) => {}
            Ok(Some(Migrated {
                text,
                entries,
                needs_owner: owner,
                needs_expires: expires,
            })) => {
                migration.entries += entries;
                needs_owner |= owner;
                needs_expires |= expires;
                if let Some(text) = text {
                    let mut written = String::from_iter(bom);
                    written.push_str(&text);
                    writes.push((path, written));
                    migration.changed_files.push(relative);
                } else {
                    migration.waiting.push(relative);
                }
            }
            Err(reason) => migration.failed_files.push((relative, reason)),
        }
    }
    migration.missing = [(needs_owner, OWNER), (needs_expires, EXPIRE_IN)]
        .into_iter()
        .filter_map(|(needed, option)| needed.then_some(option))
        .collect();
    if !migration.missing.is_empty() {
        // Nothing is written while a part of the run cannot be.
        migration.waiting.append(&mut migration.changed_files);
        migration.waiting.sort();
        return Ok(migration);
    }
    if apply {
        for (path, text) in &writes {
            opentide_workspace::fs::write_durable(path, text)
                .map_err(|error| format!("{}: {error}", path.display()))?;
        }
        if !writes.is_empty() {
            tracing::info!(files = writes.len(), "exclusions_migration");
        }
    }
    Ok(migration)
}

fn relative(path: &Path, root: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .components()
        .map(|part| part.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

fn int(count: usize) -> Json {
    Json::Int(i64::try_from(count).unwrap_or(i64::MAX))
}

fn strings<'a>(items: impl IntoIterator<Item = &'a str>) -> Json {
    Json::Array(items.into_iter().map(Json::str).collect())
}

fn report(migration: &Migration, args: &Args) -> Report {
    let blocked = !migration.missing.is_empty();
    let data = vec![
        ("applied".to_owned(), Json::Bool(args.apply && !blocked)),
        ("scanned".to_owned(), int(migration.scanned)),
        ("entries".to_owned(), int(migration.entries)),
        (
            "changed_files".to_owned(),
            strings(migration.changed_files.iter().map(String::as_str)),
        ),
        (
            "failed_files".to_owned(),
            Json::Object(
                migration
                    .failed_files
                    .iter()
                    .map(|(path, reason)| (path.clone(), Json::str(reason)))
                    .collect(),
            ),
        ),
        (
            "missing_options".to_owned(),
            strings(migration.missing.iter().copied()),
        ),
        (
            "waiting_files".to_owned(),
            strings(migration.waiting.iter().map(String::as_str)),
        ),
    ];
    let mut report = Report::completed(COMMAND, data);
    report.warnings = migration
        .failed_files
        .iter()
        .map(|(path, reason)| format!("{path}: {reason}"))
        .collect();
    let verb = if args.apply {
        "Rewrote"
    } else {
        "Would rewrite"
    };
    let files = super::counted(migration.changed_files.len(), "file");
    report.outcome.message = format!("{verb} {files} · {} scanned", migration.scanned);
    report.outcome.summary = Object::from([
        ("files".to_owned(), int(migration.changed_files.len())),
        ("scanned".to_owned(), int(migration.scanned)),
    ]);
    if blocked {
        let message = format!(
            "Old exclusion entries in {} need {}. Nothing was written: an owner or an end is \
             never invented.",
            super::counted(migration.waiting.len(), "file"),
            migration.missing.join(" and ")
        );
        issues(&mut report, message, ExitCode::Usage, NEEDS_HUMAN_DECISION);
    } else if !migration.failed_files.is_empty() {
        let message = format!(
            "{} file(s) could not be migrated safely and were left unchanged.",
            migration.failed_files.len()
        );
        issues(&mut report, message, ExitCode::Failure, ISSUES_FOUND);
    } else if !args.apply {
        // A dry run wrote nothing: its line takes no glyph.
        report.outcome_kind = Some(OutcomeKind::Plan);
    }
    report
}

/// The run found what it could not do: `issues`, with its exit code and
/// failure, and the document still `ok`.
fn issues(report: &mut Report, message: String, exit: ExitCode, code: &str) {
    report.outcome.status = Status::Issues;
    report.outcome.message.clone_from(&message);
    report.outcome.exit_code = exit;
    report.outcome.failure = Some(Failure::new(code, message));
}

#[cfg(test)]
mod tests;

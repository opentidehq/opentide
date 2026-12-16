//! `opentide migrate carbon-black-report` (#3619): take the Carbon Black
//! Cloud block's `report` key, removed in platform-carbon-black-cloud 1.4,
//! out of every rule under `objects/`.
//!
//! Each rule is its own report now, titled with its `name`; a block that
//! still sets `report` fails `carbon_black_report_removed`. The edit is
//! `opentide_workspace::state::migrate::remove_block_keys`: the key's lines are
//! deleted and nothing else, and the edited file must read back as the rule
//! without the key, or it is left as it is and reported.

use std::path::{Path, PathBuf};

use opentide_schema::objects::platform::carbon_black::REMOVED_REPORT_KEY;

use super::result::{ExitCode, Status};
use super::{ISSUES_FOUND, Report, placement};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::outcome::OutcomeKind;

const COMMAND: &str = "migrate carbon-black-report";

/// The parsed options.
#[derive(Debug, Clone, Copy, Default)]
pub struct Args {
    /// `--apply`: write the files (default: report only).
    pub apply: bool,
}

impl From<&crate::tree::MigrateCarbonBlackReportArgs> for Args {
    fn from(args: &crate::tree::MigrateCarbonBlackReportArgs) -> Self {
        Self { apply: args.apply }
    }
}

/// Whether *key* of the *platform* block is the removed one.
fn removed(platform: &str, key: &str) -> bool {
    platform == "carbon_black_cloud" && key == REMOVED_REPORT_KEY
}

/// A whole run's outcome.
#[derive(Debug, Default)]
struct Migration {
    scanned: usize,
    changed_files: Vec<String>,
    /// Relative path and why it was left alone, in the order found.
    failed_files: Vec<(String, String)>,
}

/// Runs the command in the workspace `repo`, `env` and `cwd` place.
pub fn run(args: Args, repo: Option<&str>, env: &Env, cwd: &Path) -> Report {
    if let Some(refused) = super::no_workspace(COMMAND, repo, env, cwd) {
        return refused;
    }
    let (shown, _) = placement(repo, env, cwd);
    let root = cwd.join(&shown);
    match migrate(&root, args.apply) {
        Ok(migration) => report(&migration, args),
        Err(message) => Report::error(COMMAND, message),
    }
}

/// Every rule file under `objects/`, in path order, edited where it sets the
/// key; written only with `apply`.
fn migrate(root: &Path, apply: bool) -> Result<Migration, String> {
    let mut paths: Vec<PathBuf> = walkdir::WalkDir::new(root.join("objects"))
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
    for path in paths {
        let relative = relative(&path, root);
        let text = match opentide_workspace::read_bounded(&path)
            .map_err(|error| error.to_string())
            .and_then(|bytes| String::from_utf8(bytes).map_err(|_| "not UTF-8".to_owned()))
        {
            Ok(text) => text,
            Err(reason) => {
                migration
                    .failed_files
                    .push((relative, format!("unreadable: {reason}")));
                continue;
            }
        };
        migration.scanned += 1;
        // Only a file that names the key can hold it.
        if !text.contains(REMOVED_REPORT_KEY) {
            continue;
        }
        match opentide_workspace::state::migrate::remove_block_keys(&text, &removed) {
            Ok(None) => {}
            Ok(Some(edited)) => {
                if apply {
                    opentide_workspace::fs::write_durable(&path, &edited)
                        .map_err(|error| format!("{}: {error}", path.display()))?;
                }
                migration.changed_files.push(relative);
            }
            Err(reason) => migration.failed_files.push((relative, reason)),
        }
    }
    if !migration.changed_files.is_empty() {
        tracing::info!(
            applied = apply,
            files = migration.changed_files.len(),
            "carbon_black_report_migration"
        );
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

fn report(migration: &Migration, args: Args) -> Report {
    let data = vec![
        ("applied".to_owned(), Json::Bool(args.apply)),
        ("scanned".to_owned(), int(migration.scanned)),
        (
            "changed_files".to_owned(),
            Json::Array(migration.changed_files.iter().map(Json::str).collect()),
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
    if migration.failed_files.is_empty() {
        if !args.apply {
            // A dry run wrote nothing: its line takes no glyph.
            report.outcome_kind = Some(OutcomeKind::Plan);
        }
    } else {
        let message = format!(
            "{} file(s) could not be migrated safely and were left unchanged; remove the key by \
             hand.",
            migration.failed_files.len()
        );
        report.outcome.status = Status::Issues;
        report.outcome.message.clone_from(&message);
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.failure = Some(Failure::new(ISSUES_FOUND, message));
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn workspace(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("objects")).unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    fn run_in(dir: &Path, apply: bool) -> Report {
        let env = Env::from_pairs(Vec::<(String, String)>::new());
        run(Args { apply }, Some("."), &env, dir)
    }

    fn data<'r>(report: &'r Report, key: &str) -> &'r Json {
        report.outcome.data.get(key).unwrap()
    }

    /// A rule with the key, a comment, CRLF line endings and multi-byte text.
    const RULE: &str = "name: Règle é😀\r\nconfigurations:\r\n  carbon_black_cloud:\r\n    \
                        status: STAGING  # stays\r\n    report: Partagé 😀\r\n    query: \
                        process_name:cmd.exe\r\n  sentinel:\r\n    report: not ours\r\n";
    const MIGRATED: &str = "name: Règle é😀\r\nconfigurations:\r\n  carbon_black_cloud:\r\n    \
                            status: STAGING  # stays\r\n    query: process_name:cmd.exe\r\n  \
                            sentinel:\r\n    report: not ours\r\n";

    #[test]
    fn a_dry_run_reports_the_files_and_writes_nothing() {
        let dir = workspace(&[
            ("objects/rules/a.yaml", RULE),
            (
                "objects/rules/b.yaml",
                "name: b\nconfigurations:\n  carbon_black_cloud:\n    query: q\n",
            ),
        ]);
        let report = run_in(dir.path(), false);
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        assert_eq!(report.outcome.message, "Would rewrite 1 file · 2 scanned");
        assert_eq!(report.outcome_kind, Some(OutcomeKind::Plan));
        assert_eq!(data(&report, "applied"), &Json::Bool(false));
        assert_eq!(
            data(&report, "changed_files"),
            &Json::Array(vec![Json::str("objects/rules/a.yaml")])
        );
        let kept = std::fs::read_to_string(dir.path().join("objects/rules/a.yaml")).unwrap();
        assert_eq!(kept, RULE);
    }

    #[test]
    fn apply_deletes_the_key_and_keeps_everything_else() {
        let dir = workspace(&[("objects/rules/a.yaml", RULE)]);
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        assert_eq!(report.outcome.message, "Rewrote 1 file · 1 scanned");
        assert_eq!(report.outcome_kind, None);
        let written = std::fs::read_to_string(dir.path().join("objects/rules/a.yaml")).unwrap();
        assert_eq!(written, MIGRATED);
        // Done: a second run finds nothing.
        let again = run_in(dir.path(), true);
        assert_eq!(again.outcome.message, "Rewrote 0 files · 1 scanned");
    }

    #[test]
    fn a_block_scalar_and_a_mapping_value_go_with_their_key() {
        let text = "name: r\nconfigurations:\n  carbon_black_cloud:\n    report: |\n      one\n      \
                    two\n    query: q\n";
        let dir = workspace(&[("objects/rules/a.yaml", text)]);
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        let written = std::fs::read_to_string(dir.path().join("objects/rules/a.yaml")).unwrap();
        assert_eq!(
            written,
            "name: r\nconfigurations:\n  carbon_black_cloud:\n    query: q\n"
        );
    }

    #[test]
    fn a_flow_block_is_left_as_it_is_and_fails_the_run() {
        let text = "name: r\nconfigurations:\n  carbon_black_cloud: {query: q, report: r}\n";
        let dir = workspace(&[("objects/rules/a.yaml", text)]);
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(report.outcome.status, Status::Issues);
        assert_eq!(
            report
                .outcome
                .failure
                .as_ref()
                .map(|failure| failure.code.as_str()),
            Some(ISSUES_FOUND)
        );
        let Json::Object(failed) = data(&report, "failed_files") else {
            panic!("failed_files is an object");
        };
        let reason = failed
            .get("objects/rules/a.yaml")
            .and_then(Json::as_str)
            .unwrap();
        assert!(
            reason.starts_with("configurations.carbon_black_cloud.report cannot be removed"),
            "{reason}"
        );
        let kept = std::fs::read_to_string(dir.path().join("objects/rules/a.yaml")).unwrap();
        assert_eq!(kept, text);
    }

    #[test]
    fn only_the_carbon_black_blocks_report_is_the_removed_key() {
        assert!(removed("carbon_black_cloud", "report"));
        assert!(!removed("carbon_black_cloud", "watchlist"));
        assert!(!removed("sentinel", "report"));
    }
}

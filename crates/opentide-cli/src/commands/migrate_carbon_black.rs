//! `opentide migrate carbon-black-report` (#3619): take the Carbon Black
//! Cloud block's `report` key, removed in platform-carbon-black-cloud 1.4,
//! out of every rule of the workspace's rule folder (`paths.toml`'s, else
//! `objects/rules`), and out of every `[[modifiers]]` entry of
//! `.opentide/configurations/platforms/carbon_black_cloud.toml`.
//!
//! Each rule is its own report now, titled with its `name`; a block that
//! still sets `report` fails `carbon_black_report_removed`. The edit is
//! `opentide_workspace::state::migrate::remove_block_keys`: the key's lines are
//! deleted and nothing else, and the edited file must read back as the rule
//! without the key, or it is left as it is and reported. The platform file is
//! edited by toml_edit and held the same way: it must read back as the file
//! without the key in any modifier.

use std::path::{Path, PathBuf};

use opentide_core::json::TomlTable;
use opentide_schema::configuration::modifiers::OPERATIONS;
use opentide_schema::objects::platform::carbon_black::REMOVED_REPORT_KEY;
use opentide_workspace::{OsFs, root};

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

/// The platform file whose `[[modifiers]]` may write the key, under the
/// workspace.
const PLATFORM_FILE: &str = ".opentide/configurations/platforms/carbon_black_cloud.toml";

/// Runs the command in the workspace `repo`, `env` and `cwd` place.
pub fn run(args: Args, repo: Option<&str>, env: &Env, cwd: &Path) -> Report {
    if let Some(refused) = super::no_workspace(COMMAND, repo, env, cwd) {
        return refused;
    }
    let (_, options) = placement(repo, env, cwd);
    let roots = root::resolve(&OsFs, &options);
    // Where the rules are: `paths.toml`'s rule folder, else `objects/rules`.
    let rules = opentide_workspace::config::load(&OsFs, &roots)
        .ok()
        .and_then(|config| config.folder("rule").map(Path::to_path_buf))
        .unwrap_or_else(|| roots.workspace.join("objects").join("rules"));
    match migrate(&roots.workspace, &rules, args.apply) {
        Ok(migration) => report(&migration, args),
        Err(message) => Report::error(COMMAND, message),
    }
}

/// `text`, a platform file, without the key in any operation table of its
/// `[[modifiers]]` (an operation left empty goes too), its other text, line
/// endings included, as it is; `None` when no modifier writes it.
fn strip_modifiers(text: &str) -> Result<Option<String>, String> {
    let mut document: toml_edit::DocumentMut = text
        .parse()
        .map_err(|error: toml_edit::TomlError| format!("cannot parse: {}", error.message()))?;
    let Some(modifiers) = document
        .get_mut("modifiers")
        .and_then(toml_edit::Item::as_array_of_tables_mut)
    else {
        return Ok(None);
    };
    let mut removed = false;
    for modifier in modifiers.iter_mut() {
        for operation in OPERATIONS {
            let Some(edits) = modifier
                .get_mut(operation)
                .and_then(toml_edit::Item::as_table_like_mut)
            else {
                continue;
            };
            if edits.remove(REMOVED_REPORT_KEY).is_some() {
                removed = true;
                if edits.is_empty() {
                    modifier.remove(operation);
                }
            }
        }
    }
    if !removed {
        return Ok(None);
    }
    // toml_edit writes LF: a CRLF file keeps its line endings.
    let written = document.to_string();
    let written = if text.contains("\r\n") {
        written.replace("\r\n", "\n").replace('\n', "\r\n")
    } else {
        written
    };
    // Read back: the edited file must be the file without the key, and
    // nothing else changed (a line ending inside a string, a value).
    if read_toml(&written) != without_modifier_key(text) {
        return Err(format!(
            "modifiers.*.{REMOVED_REPORT_KEY} cannot be removed: the edited file does not read \
             back as the file without it; remove it by hand"
        ));
    }
    Ok(Some(written))
}

/// `text` read as TOML, straight into an [`Object`]; `None` when it is not
/// TOML.
fn read_toml(text: &str) -> Option<Object> {
    toml::from_str::<TomlTable>(text)
        .ok()
        .map(|TomlTable(table)| table)
}

/// `text`, a platform file, read as TOML with the key taken out of every
/// operation table of its `[[modifiers]]` (an operation left empty goes too):
/// what [`strip_modifiers`]'s edit must read back as.
fn without_modifier_key(text: &str) -> Option<Object> {
    let mut table = read_toml(text)?;
    let modifiers = match table.get_mut("modifiers") {
        Some(Json::Array(modifiers)) => modifiers.as_mut_slice(),
        _ => &mut [],
    };
    for modifier in modifiers.iter_mut().filter_map(Json::as_object_mut) {
        for operation in OPERATIONS {
            let Some(edits) = modifier.get_mut(operation).and_then(Json::as_object_mut) else {
                continue;
            };
            if edits.take(REMOVED_REPORT_KEY).is_some() && edits.is_empty() {
                modifier.take(operation);
            }
        }
    }
    Some(table)
}

/// Every rule file under *rules*, in path order, edited where it sets the
/// key, then the platform file of the workspace at *root*; written only with
/// `apply`. Paths are shown relative to *root*.
fn migrate(root: &Path, rules: &Path, apply: bool) -> Result<Migration, String> {
    let mut paths: Vec<PathBuf> = opentide_workspace::fs::walk(rules)
        .into_iter()
        .map(opentide_workspace::fs::Listed::into_path)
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
        let edited = opentide_workspace::state::migrate::remove_block_keys(&text, &removed);
        migration.settle(&path, relative, edited, apply)?;
    }
    let platform = root.join(PLATFORM_FILE);
    if let Ok(bytes) = opentide_workspace::read_bounded(&platform) {
        let edited = String::from_utf8(bytes)
            .map_err(|_| "not UTF-8".to_owned())
            .and_then(|text| strip_modifiers(&text));
        migration.settle(&platform, PLATFORM_FILE.to_owned(), edited, apply)?;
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

impl Migration {
    /// The file at *path* (*relative*) edited to *edited*: written with
    /// `apply`, listed as changed, or as failed with why.
    fn settle(
        &mut self,
        path: &Path,
        relative: String,
        edited: Result<Option<String>, String>,
        apply: bool,
    ) -> Result<(), String> {
        match edited {
            Ok(None) => {}
            Ok(Some(edited)) => {
                if apply {
                    opentide_workspace::fs::write_durable(path, &edited)
                        .map_err(|error| format!("{}: {error}", path.display()))?;
                }
                self.changed_files.push(relative);
            }
            Err(reason) => self.failed_files.push((relative, reason)),
        }
        Ok(())
    }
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

    /// `--apply` of the command line is the run's `apply`, set or not.
    #[test]
    fn the_command_lines_apply_flag_is_the_runs() {
        for apply in [true, false] {
            let args = crate::tree::MigrateCarbonBlackReportArgs { apply };
            assert_eq!(Args::from(&args).apply, apply);
        }
    }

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

    /// A `.yml` rule is read as a `.yaml` one; a file of another extension is not a rule.
    #[test]
    fn only_a_yaml_or_yml_file_is_a_rule() {
        let dir = workspace(&[
            ("objects/rules/a.yml", RULE),
            ("objects/rules/b.yaml", RULE),
            ("objects/rules/c.txt", RULE),
            ("objects/rules/d", RULE),
        ]);
        let report = run_in(dir.path(), false);
        assert_eq!(report.outcome.message, "Would rewrite 2 files · 2 scanned");
        assert_eq!(
            data(&report, "changed_files"),
            &Json::Array(vec![
                Json::str("objects/rules/a.yml"),
                Json::str("objects/rules/b.yaml")
            ])
        );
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

    /// The rule folder is `paths.toml`'s, wherever it is; a rule outside it
    /// is no rule.
    #[test]
    fn the_rules_are_read_from_the_configured_rule_folder() {
        let dir = workspace(&[
            (
                ".opentide/configurations/paths.toml",
                "[paths.objects]\nrule = \"detections/\"\n",
            ),
            ("detections/carbon/a.yaml", RULE),
            ("objects/rules/b.yaml", RULE),
        ]);
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        assert_eq!(
            data(&report, "changed_files"),
            &Json::Array(vec![Json::str("detections/carbon/a.yaml")])
        );
        let written = std::fs::read_to_string(dir.path().join("detections/carbon/a.yaml")).unwrap();
        assert_eq!(written, MIGRATED);
        let other = std::fs::read_to_string(dir.path().join("objects/rules/b.yaml")).unwrap();
        assert_eq!(other, RULE);
    }

    const PLATFORM: &str = "# Carbon Black Cloud\r\n[[tenants]]\r\nname = \"prod\"\r\n\r\n\
                            [[modifiers]]\r\nname = \"Staging é\"  # kept\r\n\
                            [modifiers.conditions]\r\nstatus = [\"STAGING\"]\r\n\
                            [modifiers.prefix]\r\nreport = \"[Staging] \"\r\n\r\n\
                            [[modifiers]]\r\nname = \"Two\"\r\nset = { report = \"Shared\", tags \
                            = [\"x\"] }\r\nfill = { report = \"y\" }\r\n";
    const PLATFORM_MIGRATED: &str = "# Carbon Black Cloud\r\n[[tenants]]\r\nname = \"prod\"\r\n\r\n\
                                     [[modifiers]]\r\nname = \"Staging é\"  # kept\r\n\
                                     [modifiers.conditions]\r\nstatus = [\"STAGING\"]\r\n\r\n\
                                     [[modifiers]]\r\nname = \"Two\"\r\nset = { tags = [\"x\"] \
                                     }\r\n";

    /// A modifier that writes the key loses it, and an operation it leaves
    /// empty goes too; the file's other text is as it was.
    #[test]
    fn a_modifier_that_writes_the_key_loses_it() {
        assert_eq!(
            strip_modifiers(PLATFORM).unwrap().as_deref(),
            Some(PLATFORM_MIGRATED)
        );
        assert_eq!(strip_modifiers(PLATFORM_MIGRATED).unwrap(), None);
        assert_eq!(
            strip_modifiers("[[tenants]]\nname = \"a\"\n").unwrap(),
            None
        );
        assert_eq!(
            strip_modifiers("[[modifiers]]\nunset = { watchlist = true }\n").unwrap(),
            None
        );
        assert!(
            strip_modifiers("[[modifiers]\n")
                .unwrap_err()
                .starts_with("cannot parse: ")
        );
        let dir = workspace(&[(PLATFORM_FILE, PLATFORM)]);
        let dry = run_in(dir.path(), false);
        assert_eq!(
            data(&dry, "changed_files"),
            &Json::Array(vec![Json::str(PLATFORM_FILE)])
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join(PLATFORM_FILE)).unwrap(),
            PLATFORM
        );
        let applied = run_in(dir.path(), true);
        assert_eq!(applied.outcome.exit_code, ExitCode::Success);
        assert_eq!(
            std::fs::read_to_string(dir.path().join(PLATFORM_FILE)).unwrap(),
            PLATFORM_MIGRATED
        );
    }

    /// A platform file whose edit would not read back as the file without
    /// the key is refused, and the run leaves it as it is: a CRLF file with a
    /// string whose line break is a lone LF, which the CRLF rewrite changes.
    #[test]
    fn a_modifier_edit_that_does_not_read_back_is_refused() {
        let text = "[[modifiers]]\r\nname = \"\"\"one\ntwo\"\"\"\r\nset = { report = \"x\", \
                    tags = [\"t\"] }\r\n";
        let refused = strip_modifiers(text).unwrap_err();
        assert_eq!(
            refused,
            "modifiers.*.report cannot be removed: the edited file does not read back as the \
             file without it; remove it by hand"
        );
        let dir = workspace(&[(PLATFORM_FILE, text)]);
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        let Json::Object(failed) = data(&report, "failed_files") else {
            panic!("failed_files is an object");
        };
        assert_eq!(
            failed.get(PLATFORM_FILE).and_then(Json::as_str),
            Some(refused.as_str())
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join(PLATFORM_FILE)).unwrap(),
            text
        );
    }

    /// The read-back is the file without the key: the key out of every
    /// operation of every modifier, an operation left empty gone, and the
    /// rest as read.
    #[test]
    fn the_read_back_is_the_file_without_the_key() {
        let expected = read_toml(
            "[[tenants]]\nname = \"prod\"\n[[modifiers]]\nname = \"a\"\n[[modifiers]]\nname = \
             \"b\"\nset = { tags = [\"x\"] }\n",
        )
        .unwrap();
        assert_eq!(
            without_modifier_key(
                "[[tenants]]\nname = \"prod\"\n[[modifiers]]\nname = \"a\"\nprefix = { report = \
                 \"p\" }\n[[modifiers]]\nname = \"b\"\nset = { report = \"s\", tags = [\"x\"] \
                 }\nfill = { report = \"f\" }\n"
            ),
            Some(expected)
        );
        assert_eq!(without_modifier_key("[[modifiers]\n"), None);
        assert_eq!(
            without_modifier_key("name = \"x\"\n"),
            read_toml("name = \"x\"\n")
        );
    }

    #[test]
    fn only_the_carbon_black_blocks_report_is_the_removed_key() {
        assert!(removed("carbon_black_cloud", "report"));
        assert!(!removed("carbon_black_cloud", "watchlist"));
        assert!(!removed("sentinel", "report"));
    }

    #[test]
    fn a_folder_that_is_no_workspace_is_refused() {
        let dir = tempfile::tempdir().unwrap();
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        let failure = report.outcome.failure.as_ref().unwrap();
        assert_eq!(failure.code, crate::commands::new::WORKSPACE_NOT_FOUND);
        assert!(
            failure.message.starts_with("No workspace at "),
            "{failure:?}"
        );
        assert_eq!(report.outcome.next_actions[0].command, "opentide setup");
    }

    #[test]
    fn a_platform_file_with_lf_line_endings_keeps_them() {
        let text = PLATFORM.replace("\r\n", "\n");
        let dir = workspace(&[(PLATFORM_FILE, &text)]);
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        assert_eq!(report.outcome.message, "Rewrote 1 file · 0 scanned");
        let written = std::fs::read_to_string(dir.path().join(PLATFORM_FILE)).unwrap();
        assert_eq!(written, PLATFORM_MIGRATED.replace("\r\n", "\n"));
    }

    #[test]
    fn a_rule_that_is_not_utf8_is_named_and_the_others_are_migrated() {
        let dir = workspace(&[("objects/rules/b.yaml", RULE)]);
        std::fs::write(dir.path().join("objects/rules/a.yaml"), b"report: \xff\n").unwrap();
        let report = run_in(dir.path(), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.warnings,
            ["objects/rules/a.yaml: unreadable: not UTF-8"]
        );
        assert_eq!(data(&report, "scanned"), &Json::Int(1));
        let written = std::fs::read_to_string(dir.path().join("objects/rules/b.yaml")).unwrap();
        assert_eq!(written, MIGRATED);
    }

    /// `name` below `top`, so deep that the file's path still fits and that of
    /// the temporary file written beside it does not.
    #[cfg(target_os = "linux")]
    fn too_deep(top: &Path, name: &str) -> PathBuf {
        let end = 4089 - name.len();
        let mut folder = top.to_path_buf();
        while folder.as_os_str().len() < end {
            let left = end - folder.as_os_str().len() - 1;
            folder.push("d".repeat(if left > 200 { 100 } else { left }));
        }
        std::fs::create_dir_all(&folder).unwrap();
        folder.join(name)
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_rule_that_cannot_be_rewritten_ends_the_run_with_its_path() {
        let dir = workspace(&[]);
        let top = std::fs::canonicalize(dir.path()).unwrap();
        let rule = too_deep(&top.join("objects/rules"), "a.yaml");
        std::fs::write(&rule, RULE).unwrap();
        let report = run_in(&top, true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        let message = &report.outcome.message;
        assert!(message.starts_with(&top.display().to_string()), "not named");
        assert!(message.contains("/a.yaml: File name too long"), "no reason");
        assert_eq!(std::fs::read_to_string(&rule).unwrap(), RULE);
    }
}

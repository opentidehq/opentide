//! `deploy migrate-state` (UC-4.4, #834):
//! move vendor rule ids off rules into deployment state (RFC 0010 §3).
//!
//! The ids found on a rule for a platform that keeps ids in deployment state
//! (SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam, Google
//! SecOps and Datadog) are written to `.opentide/states/deployment/<uuid>.json` first, durably
//! ([`deploy_state`]), and only then removed from the YAML. A crash between
//! the two leaves both copies; they agree, so the next run strips the YAML
//! and succeeds.
//!
//! The YAML edit deletes whole lines located from the parsed node marks: the
//! `rule_id::<tenant>` line, or the `rule_id` / `rule_id_bundle` key and every
//! line of its mapping. Nothing else is rewritten, so comments, key order and
//! whitespace survive. The edited text is parsed again and must equal the
//! original document minus those keys, or the rule is left alone.
//!
//! Every other platform addresses its rules without a vendor id, so its keys
//! are removed and reported as `external_id_unused`, not copied into a shard.
//! The command never calls a vendor API.
//!
//! Exit codes: `0` after a migration, a clean second run, or
//! `external_id_unused` warnings only; `1` when any rule fails or git ignores
//! the deployment state folder.

use std::path::{Path, PathBuf};

use opentide_workspace::state::migrate::run::RuleOutcome;
use opentide_workspace::state::migrate::{self, Binding};
use opentide_workspace::{OsFs, root};

use super::deploy_state;
use super::result::{ExitCode, Status};
use super::{Report, counted, placement};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};

/// The command's path.
pub const COMMAND: &str = "deploy migrate-state";
/// What a run that edited rules tells the reader to do next.
pub const COMMIT_ADVICE: &str = "Commit the edited rules together with every new or changed file \
under .opentide/states/deployment/. A deploy from a checkout that has the stripped rules but not \
the shards creates a second remote rule.";

fn optional(text: Option<&String>) -> Json {
    text.map_or(Json::Null, Json::str)
}

fn shown(text: Option<&String>) -> String {
    text.cloned().unwrap_or_else(|| "null".to_owned())
}

/// Where the rules are: `paths.toml`'s rule folder, else `objects/rules`.
fn rules_dir(roots: &root::Roots) -> PathBuf {
    opentide_workspace::config::load(&OsFs, roots)
        .ok()
        .and_then(|config| config.folder("rule").map(Path::to_path_buf))
        .unwrap_or_else(|| roots.workspace.join("objects").join("rules"))
}

/// Runs `deploy migrate-state`.
pub fn run(repo: Option<&str>, env: &Env, cwd: &Path) -> Report {
    let (_, options) = placement(repo, env, cwd);
    let roots = root::resolve(&OsFs, &options);
    let workspace = roots.workspace.clone();
    let rules = rules_dir(&roots);
    migrate(&workspace, &rules, &env.os_lookup())
}

/// What a removed id of a platform that keeps none is, in the result and as
/// the warning that names it.
fn unused_entry(binding: &Binding, relative: &str, uuid: Option<&String>) -> (Json, String) {
    let mut members = Object::from([
        ("file".to_owned(), Json::str(relative)),
        ("uuid".to_owned(), optional(uuid)),
    ]);
    if let Json::Object(binding) = binding.json() {
        members.extend(binding);
    }
    (
        Json::Object(members),
        format!(
            "external_id_unused: {} tenant {} id {} removed from {relative} (never read by its \
             deployer; not stored)",
            binding.platform, binding.tenant, binding.stored
        ),
    )
}

/// Moves every vendor id under `rules_dir` into shards. The run is the
/// workspace's ([`migrate::run::migrate`]); this logs what it did, in file
/// order, and reports it.
pub fn migrate(
    workspace: &Path,
    rules_dir: &Path,
    git_env: opentide_compile::git::OsEnv<'_>,
) -> Report {
    if let Some(rule) = opentide_compile::git::state_ignore(workspace, git_env) {
        return refused(&rule);
    }
    let done = migrate::run::migrate(&OsFs, workspace, rules_dir);
    let mut migrated: Vec<Json> = Vec::new();
    let mut unused: Vec<(Json, String)> = Vec::new();
    let mut errors: Vec<(String, String, Option<String>, String)> = Vec::new();
    for rule in &done.rules {
        let relative = rule.file.as_str();
        let (unused_ids, written) = match &rule.outcome {
            RuleOutcome::Failed(failures) => {
                for (code, message) in failures {
                    tracing::error!(
                        detail = message.as_str(),
                        file = relative,
                        uuid = shown(rule.uuid.as_ref()).as_str(),
                        "{code}"
                    );
                    errors.push((
                        (*code).to_owned(),
                        relative.to_owned(),
                        rule.uuid.clone(),
                        message.clone(),
                    ));
                }
                continue;
            }
            RuleOutcome::Migrated { unused, .. } | RuleOutcome::WriteFailed { unused, .. } => {
                (unused, &rule.outcome)
            }
            _ => continue,
        };
        for binding in unused_ids {
            tracing::warn!(
                platform = binding.platform.as_str(),
                tenant = binding.tenant.as_str(),
                value = binding.stored.as_str(),
                file = relative,
                "external_id_unused"
            );
            unused.push(unused_entry(binding, relative, rule.uuid.as_ref()));
        }
        match written {
            RuleOutcome::WriteFailed { message, .. } => {
                tracing::error!(detail = message.as_str(), "deployment_state_write_failed");
                errors.push((
                    "deployment_state_write_failed".to_owned(),
                    relative.to_owned(),
                    rule.uuid.clone(),
                    message.clone(),
                ));
            }
            RuleOutcome::Migrated {
                shard,
                bindings,
                removed,
                ..
            } => {
                tracing::info!(
                    file = relative,
                    shard = shown(shard.as_ref()).as_str(),
                    "external_ids_migrated"
                );
                migrated.push(Json::object([
                    ("file", Json::str(relative)),
                    ("uuid", optional(rule.uuid.as_ref())),
                    ("shard", optional(shard.as_ref())),
                    (
                        "bindings",
                        Json::Array(bindings.iter().map(Binding::json).collect()),
                    ),
                    (
                        "removed",
                        Json::Array(
                            removed
                                .iter()
                                .map(|(platform, key)| {
                                    Json::str(format!("configurations.{platform}.{key}"))
                                })
                                .collect(),
                        ),
                    ),
                ]));
            }
            _ => {}
        }
    }
    outcome(migrated, unused, &errors, done.shards_written, done.ids)
}

/// The run's report from what it did.
fn outcome(
    migrated: Vec<Json>,
    unused: Vec<(Json, String)>,
    errors: &[(String, String, Option<String>, String)],
    shards_written: usize,
    ids: usize,
) -> Report {
    let rules = migrated.len();
    let (unused, warnings): (Vec<Json>, Vec<String>) = unused.into_iter().unzip();
    let int = |count: usize| Json::Int(i64::try_from(count).unwrap_or(i64::MAX));
    let error_items: Vec<Json> = errors
        .iter()
        .map(|(code, file, uuid, message)| {
            Json::object([
                ("code", Json::str(code)),
                ("file", Json::str(file)),
                ("uuid", optional(uuid.as_ref())),
                ("message", Json::str(message)),
            ])
        })
        .collect();
    let mut data = Object::from([
        ("migrated".to_owned(), Json::Array(migrated)),
        ("unused".to_owned(), Json::Array(unused)),
        ("errors".to_owned(), Json::Array(error_items)),
        ("shards_written".to_owned(), int(shards_written)),
        ("rules_edited".to_owned(), int(rules)),
    ]);
    let mut report = Report::completed(COMMAND, Object::new());
    report.outcome.summary = Object::from([
        ("ids".to_owned(), int(ids)),
        ("rules".to_owned(), int(rules)),
        ("shards".to_owned(), int(shards_written)),
    ]);
    if !errors.is_empty() {
        let detail: Vec<String> = errors
            .iter()
            .map(|(code, file, _, message)| format!("{code}: {file}: {message}"))
            .collect();
        data.insert("detail".to_owned(), Json::str(detail.join("; ")));
        let message = format!(
            "{} rule file(s) could not be migrated; {rules} migrated. Fix them and re-run",
            errors.len()
        );
        failed(&mut report, message, ExitCode::Failure);
    } else if rules > 0 {
        data.insert("advice".to_owned(), Json::str(COMMIT_ADVICE));
        report.outcome.message = format!(
            "Moved {} to .opentide/states/deployment/ · {} edited, {} written",
            counted(ids, "vendor id"),
            counted(rules, "rule"),
            counted(shards_written, "shard")
        );
    } else {
        "No vendor rule ids left on rules".clone_into(&mut report.outcome.message);
    }
    report.outcome.data = Object::from_iter(data);
    report.warnings = warnings;
    report
}

/// Marks `report` failed with `message`, `command_failed`.
fn failed(report: &mut Report, message: String, exit: ExitCode) {
    report.outcome.status = Status::Failed;
    report.outcome.message.clone_from(&message);
    report.outcome.exit_code = exit;
    report.outcome.failure = Some(Failure::new(super::COMMAND_FAILED, message));
}

/// The refusal while git ignores the deployment state folder.
fn refused(rule: &deploy_state::IgnoreRule) -> Report {
    let message = format!(
        "deployment_state_ignored: {}",
        deploy_state::ignored_message(rule)
    );
    let mut report = Report::completed(COMMAND, Object::new());
    report.outcome.data = Object::from([
        ("code".to_owned(), Json::str("deployment_state_ignored")),
        (
            "ignore".to_owned(),
            Json::object([
                ("pattern", Json::str(&rule.pattern)),
                ("source", optional(rule.source.as_ref())),
                (
                    "line",
                    rule.line.map_or(Json::Null, |line| {
                        Json::Int(i64::try_from(line).unwrap_or(i64::MAX))
                    }),
                ),
            ]),
        ),
        (
            "advice".to_owned(),
            Json::str(
                "Edit .gitignore so it ignores .opentide/states/sharing.jsonl only, then re-run",
            ),
        ),
        ("migrated".to_owned(), Json::Array(Vec::new())),
        ("unused".to_owned(), Json::Array(Vec::new())),
        ("errors".to_owned(), Json::Array(Vec::new())),
    ]);
    failed(&mut report, message, ExitCode::Failure);
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::deploy_state::Shard;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn workspace(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide")).unwrap();
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    fn rules(dir: &tempfile::TempDir) -> PathBuf {
        dir.path().join("objects").join("rules")
    }

    fn data<'r>(report: &'r Report, key: &str) -> &'r Json {
        report
            .outcome
            .data
            .get(key)
            .unwrap_or_else(|| panic!("no {key}"))
    }

    fn rule(configurations: &str) -> String {
        format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\n# keep me\nconfigurations:\n{configurations}detection_model: x\n"
        )
    }

    #[test]
    fn ids_move_into_the_shard_and_off_the_rule() {
        let text = rule(
            "  sentinel_one:\n    rule_id::prod: 12345\n    rule_id_bundle:\n      lab: '678'\n    query: q\n  sentinel:\n    rule_id::soc: abc\n    query: |\n      x\n",
        );
        let dir = workspace(&[("objects/rules/r.yaml", &text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(
            report.outcome.message,
            "Moved 2 vendor ids to .opentide/states/deployment/ · 1 rule edited, 1 shard written"
        );
        assert_eq!(
            report.warnings,
            [
                "external_id_unused: sentinel tenant soc id abc removed from objects/rules/r.yaml \
              (never read by its deployer; not stored)"
            ]
        );
        let edited = std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap();
        assert_eq!(
            edited,
            rule("  sentinel_one:\n    query: q\n  sentinel:\n    query: |\n      x\n")
        );
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(shard.get("sentinel_one", "prod"), Some("12345"));
        assert_eq!(shard.get("sentinel_one", "lab"), Some("678"));
        assert_eq!(data(&report, "shards_written"), &Json::Int(1));
        // A second run finds nothing left.
        let again = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(again.outcome.message, "No vendor rule ids left on rules");
        assert_eq!(again.outcome.exit_code, ExitCode::Success);
    }

    #[test]
    fn a_tenant_named_in_any_script_keeps_its_name() {
        // #1946: the tenant is what follows `rule_id::`, multi-byte or not.
        let text = rule("  sentinel_one:\n    rule_id::prodé😀: 12345\n    query: é😀\n");
        let dir = workspace(&[("objects/rules/é😀.yaml", &text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        let shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(shard.get("sentinel_one", "prodé😀"), Some("12345"));
        let edited = std::fs::read_to_string(rules(&dir).join("é😀.yaml")).unwrap();
        assert_eq!(edited, rule("  sentinel_one:\n    query: é😀\n"));
    }

    #[test]
    fn crlf_and_a_byte_order_mark_survive() {
        let text = format!(
            "\u{feff}{}",
            rule("  crowdstrike:\n    rule_id::us: abc\n    query: q\n").replace('\n', "\r\n")
        );
        let dir = workspace(&[("objects/rules/r.yml", &text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        let edited = std::fs::read_to_string(dir.path().join("objects/rules/r.yml")).unwrap();
        assert_eq!(
            edited,
            format!(
                "\u{feff}{}",
                rule("  crowdstrike:\n    query: q\n").replace('\n', "\r\n")
            )
        );
    }

    #[test]
    fn a_bad_id_fails_the_rule_and_leaves_it_alone() {
        let text = rule("  sentinel_one:\n    rule_id::lab: \"007\"\n    query: q\n");
        let dir = workspace(&[("objects/rules/r.yaml", &text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(report.outcome.status, Status::Failed);
        assert_eq!(
            report.outcome.message,
            "1 rule file(s) could not be migrated; 0 migrated. Fix them and re-run"
        );
        assert_eq!(
            data(&report, "detail"),
            &Json::str(
                "external_id_shape: objects/rules/r.yaml: sentinel_one tenant \"lab\": sentinel_one \
                 external id \"007\" is not a canonical decimal integer (no sign, no leading zeroes)"
            )
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join("objects/rules/r.yaml")).unwrap(),
            text
        );
    }

    #[test]
    fn shapes_that_cannot_be_migrated_are_errors() {
        let cases = [
            (
                "  crowdstrike:\n    rule_id: [a]\n",
                "external_id_shape",
                "configurations.crowdstrike.rule_id is not a mapping of tenant to id",
            ),
            (
                "  crowdstrike:\n    rule_id:\n      us: [a]\n",
                "external_id_shape",
                "configurations.crowdstrike.rule_id: the id is not a scalar",
            ),
            (
                "  crowdstrike:\n    rule_id::us: {a: 1}\n",
                "external_id_shape",
                "configurations.crowdstrike.rule_id::us: the id is not a scalar",
            ),
            (
                "  crowdstrike:\n    rule_id::: abc\n",
                "external_id_shape",
                "crowdstrike: tenant name \"\" is empty or not a string",
            ),
            (
                "  crowdstrike:\n    rule_id:\n      1: abc\n",
                "external_id_shape",
                "crowdstrike: tenant name 1 is empty or not a string",
            ),
            (
                "  crowdstrike:\n    rule_id::us: true\n",
                "external_id_shape",
                "crowdstrike tenant \"us\": crowdstrike external id true is not a string or an integer",
            ),
            (
                "  crowdstrike:\n    rule_id::us: a\n    rule_id:\n      us: b\n",
                "external_id_conflict",
                "crowdstrike tenant \"us\" is mapped more than once on the rule",
            ),
            (
                "  crowdstrike: {rule_id::us: a, query: q}\n",
                "external_id_shape",
                "configurations.crowdstrike.rule_id::us cannot be removed without rewriting other \
                 content (flow-style block?); remove the keys by hand",
            ),
        ];
        for (configurations, code, message) in cases {
            let dir = workspace(&[("objects/rules/r.yaml", &rule(configurations))]);
            let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
            assert_eq!(
                report.outcome.exit_code,
                ExitCode::Failure,
                "{configurations}"
            );
            let Json::Array(errors) = data(&report, "errors") else {
                panic!("errors")
            };
            let Json::Object(first) = &errors[0] else {
                panic!("an error is an object")
            };
            assert_eq!(
                first.get_index(0).unwrap().1,
                &Json::str(code),
                "{configurations}"
            );
            assert_eq!(
                first.get_index(3).unwrap().1,
                &Json::str(message),
                "{configurations}"
            );
        }
    }

    #[test]
    fn a_rule_without_a_uuid_cannot_name_a_shard() {
        let text = "name: R\nconfigurations:\n  crowdstrike:\n    rule_id::us: a\n";
        let dir = workspace(&[("objects/rules/r.yaml", text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert!(
            report
                .outcome
                .data
                .iter()
                .any(|(key, value)| key == "detail"
                    && value
                        == &Json::str(
                            "invalid_uuid: objects/rules/r.yaml: metadata.uuid null is not a UUID"
                        ))
        );
        // Another platform's id needs no shard: it is dropped and reported.
        let text = "name: R\nmetadata:\n  uuid: 7\nconfigurations:\n  splunk:\n    rule_id::us: a\n    query: q\n";
        let dir = workspace(&[("objects/rules/r.yaml", text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        let Json::Array(unused) = data(&report, "unused") else {
            panic!("unused")
        };
        let Json::Object(first) = &unused[0] else {
            panic!("an object")
        };
        assert_eq!(first.get_index(1).unwrap().1, &Json::str("7"));
        assert_eq!(data(&report, "shards_written"), &Json::Int(0));
    }

    #[test]
    fn an_id_that_disagrees_with_the_shard_is_a_conflict() {
        let shard = format!(
            "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{UUID}\", \"platforms\": {{\"crowdstrike\": {{\"us\": \"old\"}}}}}}"
        );
        let dir = workspace(&[
            (
                "objects/rules/r.yaml",
                &rule("  crowdstrike:\n    rule_id::us: new\n    query: q\n"),
            ),
            (&format!(".opentide/states/deployment/{UUID}.json"), &shard),
        ]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        let Json::Str(detail) = data(&report, "detail") else {
            panic!("detail")
        };
        assert!(
            detail.starts_with(
                "external_id_conflict: objects/rules/r.yaml: crowdstrike tenant \"us\" is \"new\" \
                 on the rule but \"old\" in "
            ),
            "{detail}"
        );
        // The same id is no conflict, and the shard is not written again.
        let dir = workspace(&[
            (
                "objects/rules/r.yaml",
                &rule("  crowdstrike:\n    rule_id::us: old\n    query: q\n"),
            ),
            (&format!(".opentide/states/deployment/{UUID}.json"), &shard),
        ]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(data(&report, "shards_written"), &Json::Int(0));
    }

    #[test]
    fn unreadable_and_unparseable_files_are_errors() {
        let dir = workspace(&[
            ("objects/rules/a.yaml", "rule_id: [unclosed\n"),
            ("objects/rules/b.yaml", "name: plain\n"),
            ("objects/rules/c.yaml", "# rule_id only in a comment\n"),
        ]);
        std::fs::write(dir.path().join("objects/rules/d.yaml"), b"rule_id: \xff\n").unwrap();
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        let Json::Array(errors) = data(&report, "errors") else {
            panic!("errors")
        };
        assert_eq!(errors.len(), 2);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    }

    #[test]
    fn lone_carriage_returns_are_refused() {
        let text = rule("  crowdstrike:\n    rule_id::us: a\n    query: q\n")
            .replace("# keep me\n", "# keep\rme\n");
        let dir = workspace(&[("objects/rules/r.yaml", &text)]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    }

    #[test]
    fn a_missing_rules_folder_is_a_clean_run() {
        let dir = workspace(&[]);
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.message, "No vendor rule ids left on rules");
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
    }

    #[test]
    fn a_gitignored_state_folder_is_refused() {
        let dir = workspace(&[
            (
                "objects/rules/r.yaml",
                &rule("  crowdstrike:\n    rule_id::us: a\n"),
            ),
            (".gitignore", ".opentide/states/\n"),
        ]);
        let git = std::process::Command::new("git")
            .args(["init", "-q"])
            .current_dir(dir.path())
            // A git hook running the tests exports these.
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .status();
        if !git.is_ok_and(|status| status.success()) {
            return;
        }
        let report = migrate(dir.path(), &rules(&dir), &|_: &str| None);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            data(&report, "code"),
            &Json::str("deployment_state_ignored")
        );
        assert!(
            report
                .outcome
                .message
                .starts_with("deployment_state_ignored: git ignores .opentide/states/deployment/")
        );
    }

    /// What `run` returns and every line it logs, debug lines included.
    fn logged<T>(run: impl FnOnce() -> T) -> (T, String) {
        use std::sync::{Arc, Mutex};

        #[derive(Clone, Default)]
        struct Written(Arc<Mutex<Vec<u8>>>);
        impl std::io::Write for Written {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.lock().unwrap().extend_from_slice(bytes);
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        crate::logging::keep_callsites_enabled();
        let written = Written::default();
        let layer = crate::logging::LogLayer::new(
            crate::logging::Config {
                debug: true,
                quiet: false,
                json_lines: false,
                colour: crate::render::text::Colour::None,
            },
            Arc::new(Mutex::new(written.clone())),
            crate::redact::Redactor::new(Vec::new(), Vec::new()),
            || "12:00:00".to_owned(),
        );
        let result = tracing::subscriber::with_default(crate::logging::subscriber(layer), run);
        let text = String::from_utf8(written.0.lock().unwrap().clone()).unwrap();
        (result, text)
    }

    /// The shard is written, then the rule cannot be: a path that fits and
    /// whose temporary file's does not.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_rule_that_cannot_be_rewritten_fails_and_keeps_its_ids() {
        let text = rule("  sentinel_one:\n    rule_id::prod: 12345\n    query: q\n");
        let dir = workspace(&[]);
        let top = std::fs::canonicalize(dir.path()).unwrap();
        let end = 4089 - "r.yaml".len();
        let mut folder = rules(&dir);
        while folder.as_os_str().len() < end {
            let left = end - folder.as_os_str().len() - 1;
            folder.push("d".repeat(if left > 200 { 100 } else { left }));
        }
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("r.yaml"), &text).unwrap();
        let (report, log) = logged(|| migrate(&top, &rules(&dir), &|_: &str| None));
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.outcome.message,
            "1 rule file(s) could not be migrated; 0 migrated. Fix them and re-run"
        );
        let Json::Array(errors) = data(&report, "errors") else {
            panic!("{report:?}")
        };
        assert_eq!(errors.len(), 1);
        let field = |key: &str| errors[0].get(key).and_then(Json::as_str).unwrap();
        assert_eq!(field("code"), "deployment_state_write_failed");
        assert_eq!(field("uuid"), UUID);
        let file = field("file");
        assert!(file.starts_with("objects/rules/d"), "{file}");
        let message = field("message");
        assert!(
            message.starts_with(&format!("could not write the migration for {file}: "))
                && message.contains("File name too long"),
            "{message}"
        );
        assert!(
            log.contains(&format!(
                "Deployment state write failed · detail: {message}"
            )),
            "not logged"
        );
        assert_eq!(
            std::fs::read_to_string(folder.join("r.yaml")).unwrap(),
            text
        );
        let shard = Shard::load(&OsFs, &top, UUID).unwrap();
        assert_eq!(shard.get("sentinel_one", "prod"), Some("12345"));
    }

    #[test]
    fn a_moved_rule_is_logged_with_the_shard_it_moved_into() {
        let text = rule("  sentinel_one:\n    rule_id::prod: 12345\n    query: q\n");
        let dir = workspace(&[("objects/rules/r.yaml", &text)]);
        let (report, log) = logged(|| migrate(dir.path(), &rules(&dir), &|_: &str| None));
        let Json::Array(migrated) = data(&report, "migrated") else {
            panic!("{report:?}")
        };
        let shard = migrated[0].get("shard").and_then(Json::as_str).unwrap();
        assert!(shard.starts_with(".opentide/states/deployment/"), "{shard}");
        let line = log
            .lines()
            .find(|line| line.contains("External ids migrated"))
            .unwrap_or_else(|| panic!("{log}"));
        assert!(line.contains("objects/rules/r.yaml"), "{line}");
        assert!(line.contains(shard), "{line}");
    }
}

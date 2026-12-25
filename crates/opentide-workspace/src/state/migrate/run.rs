//! The run of `opentide deploy migrate-state` (#1954): the rule files found,
//! each planned ([`plan_file`](super::plan_file)), its ids written to the
//! shard and its stripped text to the file ([`apply`]), and what happened to
//! each rule answered as a [`Migration`], in file order. The command line logs
//! it, reports it, and refuses a run while git ignores the state folder.

use std::io;
use std::path::{Path, PathBuf};

use super::{Binding, RuleIds, check_shard, migrated_platform, read_text, unreadable};
use crate::discover::MAX_DEPTH;
use crate::fs::{EntryKind, FileSystem, WriteError, WriteFs};
use crate::state::shard::{ExternalId, Shard, StateError};

/// Why [`apply`] could not write what a rule's migration changes.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum ApplyError {
    /// The shard refuses an id (a platform that keeps none, an id out of its
    /// shape).
    #[error("{0}")]
    Id(StateError),
    /// The shard could not be written.
    #[error("{}: {error}", path.display())]
    Shard {
        /// The shard.
        path: PathBuf,
        /// What the filesystem said.
        error: io::Error,
    },
    /// The stripped rule could not be written: the shard holds the ids, and
    /// the rule still holds them too, which the next run strips.
    #[error("{}: {error}", path.display())]
    Rule {
        /// The rule file.
        path: PathBuf,
        /// Why.
        error: WriteError,
    },
}

/// What [`apply`] wrote.
#[derive(Debug)]
#[non_exhaustive]
pub struct Applied {
    /// The shard the rule's ids are in, when it has ids to keep.
    pub shard: Option<PathBuf>,
    /// Whether the shard was written: an id it did not hold was set.
    pub shard_written: bool,
}

/// Writes the shard, when an id changed, then the stripped rule *edited* to
/// `path` through *fs*, the shard first: a crash between the two leaves both
/// copies, which agree, so the next run strips the rule and succeeds. The rule
/// is replaced only while it still holds *planned*, the text *edited* was made
/// from ([`WriteError::Changed`] otherwise), through a temporary file renamed
/// over it and flushed with its folder, so a failed write leaves the rule whole.
///
/// # Errors
///
/// [`ApplyError`]: an id the shard refuses, or the file that could not be
/// written.
pub fn apply(
    fs: &dyn WriteFs,
    shard: Option<Shard>,
    bindings: &[&Binding],
    path: &Path,
    planned: &str,
    edited: &str,
) -> Result<Applied, ApplyError> {
    let mut applied = Applied {
        shard: None,
        shard_written: false,
    };
    if let Some(mut shard) = shard
        && !bindings.is_empty()
    {
        for binding in bindings {
            if shard.get(&binding.platform, &binding.tenant) != Some(binding.stored.as_str()) {
                shard
                    .set(
                        &binding.platform,
                        &binding.tenant,
                        &ExternalId::Text(binding.stored.clone()),
                    )
                    .map_err(ApplyError::Id)?;
                applied.shard_written = true;
            }
        }
        if applied.shard_written {
            shard.save(fs).map_err(|error| ApplyError::Shard {
                path: shard.path.clone(),
                error,
            })?;
        }
        applied.shard = Some(shard.path);
    }
    let rule_error = |error: WriteError| ApplyError::Rule {
        path: path.to_path_buf(),
        error,
    };
    fs.replace(path, planned.as_bytes(), edited.as_bytes())
        .map_err(rule_error)?;
    Ok(applied)
}

/// The rule files under `rules_dir`, `*.yaml` and `*.yml` in folders down to
/// [`MAX_DEPTH`] deep (as discovery reads them), in path order; a linked
/// folder is not entered, a folder that cannot be listed is skipped.
pub fn rule_files(fs: &dyn FileSystem, rules_dir: &Path) -> Vec<PathBuf> {
    #[expect(
        clippy::case_sensitive_file_extension_comparisons,
        reason = "`*.yaml` and `*.yml` exactly: `z.YAML` is no rule file, as it never was"
    )]
    fn walk(fs: &dyn FileSystem, dir: &Path, depth: usize, found: &mut Vec<PathBuf>) {
        let Ok(entries) = fs.read_dir(dir) else {
            return;
        };
        for entry in entries {
            let path = dir.join(&entry.file_name);
            match entry.kind {
                EntryKind::Dir if !entry.symlink && depth < MAX_DEPTH => {
                    walk(fs, &path, depth + 1, found);
                }
                EntryKind::File
                    if entry.name.ends_with(".yaml") || entry.name.ends_with(".yml") =>
                {
                    found.push(path);
                }
                _ => {}
            }
        }
    }
    let mut found = Vec::new();
    walk(fs, rules_dir, 0, &mut found);
    found.sort();
    found
}

/// [`plan_file`](super::plan_file), with the text the plan was made from
/// (empty when the file could not be read).
fn read_and_plan(fs: &dyn FileSystem, path: &Path) -> (RuleIds, Option<String>, String) {
    match read_text(fs, path) {
        Ok(text) => {
            let (rule, edited) = super::plan(path, &text);
            (rule, edited, text)
        }
        Err(reason) => (unreadable(path, &reason), None, String::new()),
    }
}

/// What the run did to one rule file that needed something done.
#[derive(Debug)]
#[non_exhaustive]
pub struct RuleReport {
    /// The file, relative to the workspace, with `/`.
    pub file: String,
    /// The rule's `metadata.uuid`, when it has one.
    pub uuid: Option<String>,
    /// What became of it.
    pub outcome: RuleOutcome,
}

/// What became of a rule file.
#[derive(Debug)]
#[non_exhaustive]
pub enum RuleOutcome {
    /// The rule was left alone: each failure's code and message.
    Failed(Vec<(&'static str, String)>),
    /// The ids moved and the rule was stripped.
    Migrated {
        /// The ids of platforms that keep none, removed and not stored.
        unused: Vec<Binding>,
        /// The shard they moved into, relative to the workspace.
        shard: Option<String>,
        /// The ids that went into the shard.
        bindings: Vec<Binding>,
        /// The platform and key of each id removed from the rule.
        removed: Vec<(String, String)>,
    },
    /// The writes failed: why.
    WriteFailed {
        /// The ids of platforms that keep none, which the rule still holds.
        unused: Vec<Binding>,
        /// What could not be written, naming the file.
        message: String,
    },
}

/// What a run did: each rule that needed something, in file order.
#[derive(Debug, Default)]
#[non_exhaustive]
pub struct Migration {
    /// The rules, in file order.
    pub rules: Vec<RuleReport>,
    /// The shards written.
    pub shards_written: usize,
    /// The ids moved into shards.
    pub ids: usize,
}

/// `path` relative to `workspace`, with `/`.
fn display(fs: &dyn FileSystem, path: &Path, workspace: &Path) -> String {
    let resolved = fs.resolve(path);
    let base = fs.resolve(workspace);
    match resolved.strip_prefix(&base) {
        Ok(relative) => relative
            .components()
            .map(|part| part.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/"),
        Err(_) => path.display().to_string(),
    }
}

/// The ids not of a platform that keeps them, which a migration removes.
fn unused_of(rule: &RuleIds) -> Vec<Binding> {
    rule.bindings
        .iter()
        .filter(|binding| !migrated_platform(&binding.platform))
        .cloned()
        .collect()
}

/// Moves every vendor id under `rules_dir` into shards: each rule file planned,
/// then its shard and stripped text written through *fs*. A rule that cannot
/// be migrated is left alone and reported; the run goes on to the next.
pub fn migrate(fs: &dyn WriteFs, workspace: &Path, rules_dir: &Path) -> Migration {
    let mut migration = Migration::default();
    for path in rule_files(fs, rules_dir) {
        let (mut rule, edited, planned) = read_and_plan(fs, &path);
        let shard = if edited.is_some() {
            check_shard(&mut rule, fs, workspace)
        } else {
            None
        };
        let file = display(fs, &path, workspace);
        if !rule.errors.is_empty() {
            migration.rules.push(RuleReport {
                file,
                uuid: rule.object_uuid,
                outcome: RuleOutcome::Failed(rule.errors),
            });
            continue;
        }
        let Some(edited) = edited else {
            continue;
        };
        let unused = unused_of(&rule);
        let shard_bindings: Vec<&Binding> = rule.shard_bindings().collect();
        let outcome = match apply(fs, shard, &shard_bindings, &path, &planned, &edited) {
            Ok(applied) => {
                if applied.shard_written {
                    migration.shards_written += 1;
                }
                migration.ids += shard_bindings.len();
                RuleOutcome::Migrated {
                    unused,
                    shard: applied.shard.map(|shard| display(fs, &shard, workspace)),
                    bindings: shard_bindings.iter().map(|b| (*b).clone()).collect(),
                    removed: rule.removed.clone(),
                }
            }
            Err(error) => RuleOutcome::WriteFailed {
                unused,
                message: format!("could not write the migration for {file}: {error}"),
            },
        };
        migration.rules.push(RuleReport {
            file,
            uuid: rule.object_uuid,
            outcome,
        });
    }
    migration
}

#[cfg(test)]
mod tests {
    use super::super::plan_file;
    use super::*;
    use crate::OsFs;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn rule_text() -> String {
        format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\nconfigurations:\n  \
             sentinel_one:\n    rule_id::prod: 12345\n    query: q\ndetection_model: x\n"
        )
    }

    fn workspace() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide")).unwrap();
        dir
    }

    #[test]
    fn a_file_that_cannot_be_read_is_a_yaml_parse_failure_naming_it() {
        let dir = tempfile::tempdir().unwrap();
        let missing = dir.path().join("gone.yaml");
        let (rule, edited) = plan_file(&OsFs, &missing);
        assert!(edited.is_none());
        assert_eq!(rule.errors.len(), 1);
        assert_eq!(rule.errors[0].0, "yaml_parse");
        assert!(rule.errors[0].1.starts_with("cannot read "), "{rule:?}");
        assert!(rule.errors[0].1.contains("gone.yaml"), "{rule:?}");
        let binary = dir.path().join("binary.yaml");
        std::fs::write(&binary, [0xff, 0xfe, 0x00]).unwrap();
        let (rule, edited) = plan_file(&OsFs, &binary);
        assert!(edited.is_none());
        assert_eq!(rule.errors[0].0, "yaml_parse");
    }

    #[test]
    fn the_rule_files_are_the_yaml_files_at_any_depth_in_path_order() {
        let dir = tempfile::tempdir().unwrap();
        for file in ["b.yaml", "a/c.yml", "a/d.txt", "a/b/e.yaml", "z.YAML"] {
            let path = dir.path().join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, "x").unwrap();
        }
        // A folder named like a rule file is no file.
        std::fs::create_dir_all(dir.path().join("f.yaml")).unwrap();
        let found: Vec<String> = rule_files(&OsFs, dir.path())
            .iter()
            .map(|path| {
                path.strip_prefix(dir.path())
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/")
            })
            .collect();
        assert_eq!(found, ["a/b/e.yaml", "a/c.yml", "b.yaml"]);
        assert!(rule_files(&OsFs, &dir.path().join("missing")).is_empty());
    }

    /// #2954: a folder chain deeper than discovery reads is not walked: the
    /// rule file in the `MAX_DEPTH`th folder is found, one a level deeper is
    /// not (and the walk does not recurse for ever).
    #[test]
    fn the_walk_stops_at_the_depth_bound() {
        let fs = crate::fs::MemoryFs::new();
        let mut folder = PathBuf::from("/w/rules");
        for level in 1..=MAX_DEPTH + 40 {
            folder.push(format!("d{level}"));
            fs.write(folder.join(format!("at{level}.yaml")), "");
        }
        let found = rule_files(&fs, Path::new("/w/rules"));
        assert_eq!(found.len(), MAX_DEPTH);
        assert!(
            found
                .last()
                .unwrap()
                .ends_with(format!("at{MAX_DEPTH}.yaml"))
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_linked_folder_is_not_entered_but_a_linked_file_is_a_rule_file() {
        let dir = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        std::fs::write(outside.path().join("o.yaml"), "x").unwrap();
        std::fs::write(outside.path().join("target.yaml"), "x").unwrap();
        let rules = dir.path().join("rules");
        std::fs::create_dir_all(&rules).unwrap();
        std::os::unix::fs::symlink(outside.path(), rules.join("linked")).unwrap();
        std::os::unix::fs::symlink(outside.path().join("target.yaml"), rules.join("l.yaml"))
            .unwrap();
        let found = rule_files(&OsFs, &rules);
        assert_eq!(found, [rules.join("l.yaml")]);
    }

    #[test]
    fn apply_writes_the_shard_before_the_stripped_rule_and_only_when_an_id_is_new() {
        let dir = workspace();
        let path = dir.path().join("rule.yaml");
        let text = rule_text();
        std::fs::write(&path, &text).unwrap();
        let (mut rule, edited) = plan_file(&OsFs, &path);
        let edited = edited.expect("an edit");
        let shard = check_shard(&mut rule, &OsFs, dir.path());
        assert!(rule.errors.is_empty(), "{rule:?}");
        let bindings: Vec<&Binding> = rule.shard_bindings().collect();
        let applied = apply(&OsFs, shard, &bindings, &path, &text, &edited).unwrap();
        assert!(applied.shard_written);
        let shard_path = applied.shard.expect("the shard's path");
        assert!(shard_path.is_file());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), edited);
        assert!(!edited.contains("rule_id"));
        let kept = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(kept.get("sentinel_one", "prod"), Some("12345"));
        // The same ids again: the shard holds them, so it is not written.
        let again = apply(&OsFs, Some(kept), &bindings, &path, &edited, &edited).unwrap();
        assert!(!again.shard_written);
        assert_eq!(again.shard.as_deref(), Some(shard_path.as_path()));
    }

    #[test]
    fn apply_keeps_a_rules_crlf_line_endings_and_byte_order_mark() {
        let dir = workspace();
        let path = dir.path().join("rule.yaml");
        let text = format!("\u{feff}{}", rule_text().replace('\n', "\r\n"));
        std::fs::write(&path, &text).unwrap();
        let (mut rule, edited) = plan_file(&OsFs, &path);
        let edited = edited.expect("an edit");
        let shard = check_shard(&mut rule, &OsFs, dir.path());
        let bindings: Vec<&Binding> = rule.shard_bindings().collect();
        apply(&OsFs, shard, &bindings, &path, &text, &edited).unwrap();
        let written = std::fs::read(&path).unwrap();
        assert_eq!(written, edited.as_bytes());
        assert!(written.starts_with("\u{feff}".as_bytes()));
        assert!(written.windows(2).all(|pair| pair != b"\n\n"));
        let text = String::from_utf8(written).unwrap();
        assert_eq!(text.matches('\n').count(), text.matches("\r\n").count());
        assert!(!text.contains("rule_id"));
    }

    #[test]
    fn apply_leaves_the_rule_alone_when_the_shard_cannot_be_written() {
        let dir = workspace();
        let path = dir.path().join("rule.yaml");
        let text = rule_text();
        std::fs::write(&path, &text).unwrap();
        let (mut rule, edited) = plan_file(&OsFs, &path);
        let shard = check_shard(&mut rule, &OsFs, dir.path());
        // A file where the shard folder must go: the save fails.
        let states = dir.path().join(".opentide/states");
        std::fs::create_dir_all(&states).unwrap();
        std::fs::write(states.join("deployment"), "in the way").unwrap();
        let bindings: Vec<&Binding> = rule.shard_bindings().collect();
        let error = apply(&OsFs, shard, &bindings, &path, &text, &edited.unwrap()).unwrap_err();
        assert!(matches!(error, ApplyError::Shard { .. }), "{error:?}");
        assert!(error.to_string().contains("deployment"), "{error}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), text);
    }

    #[test]
    fn apply_refuses_a_rule_that_changed_since_it_was_planned() {
        let dir = workspace();
        let path = dir.path().join("rule.yaml");
        let text = rule_text();
        std::fs::write(&path, &text).unwrap();
        let (mut rule, edited) = plan_file(&OsFs, &path);
        let shard = check_shard(&mut rule, &OsFs, dir.path());
        // The user saves the rule between the plan and the write.
        let changed = format!("{text}# edited meanwhile\n");
        std::fs::write(&path, &changed).unwrap();
        let bindings: Vec<&Binding> = rule.shard_bindings().collect();
        let error = apply(&OsFs, shard, &bindings, &path, &text, &edited.unwrap()).unwrap_err();
        assert!(
            matches!(
                error,
                ApplyError::Rule {
                    error: WriteError::Changed,
                    ..
                }
            ),
            "{error:?}"
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap(), changed);
    }

    #[test]
    fn a_run_reports_each_rule_that_needed_something_in_file_order() {
        let dir = workspace();
        let rules = dir.path().join("objects/rules");
        std::fs::create_dir_all(&rules).unwrap();
        std::fs::write(rules.join("a.yaml"), rule_text()).unwrap();
        std::fs::write(rules.join("b.yaml"), "name: no uuid\nconfigurations: {}\n").unwrap();
        std::fs::write(rules.join("c.yaml"), "rule_id: [unclosed\n").unwrap();
        let migration = migrate(&OsFs, dir.path(), &rules);
        assert_eq!(migration.shards_written, 1);
        assert_eq!(migration.ids, 1);
        let files: Vec<&str> = migration.rules.iter().map(|r| r.file.as_str()).collect();
        assert_eq!(files, ["objects/rules/a.yaml", "objects/rules/c.yaml"]);
        assert!(matches!(
            &migration.rules[0].outcome,
            RuleOutcome::Migrated { shard: Some(shard), .. }
                if shard == &format!(".opentide/states/deployment/{UUID}.json")
        ));
        assert!(matches!(
            &migration.rules[1].outcome,
            RuleOutcome::Failed(errors) if errors[0].0 == "yaml_parse"
        ));
        // A second run finds nothing left to move.
        assert_eq!(migrate(&OsFs, dir.path(), &rules).rules.len(), 1);
    }

    /// #4024: a Graylog event definition's id (24 lower-case hex digits) moves
    /// into the shard as SentinelOne's does, and one a platform that keeps no id
    /// held is dropped, whatever its shape.
    #[test]
    fn a_graylog_id_is_moved_into_the_shard_and_a_splunk_one_is_dropped() {
        let dir = workspace();
        let rules = dir.path().join("objects/rules");
        std::fs::create_dir_all(&rules).unwrap();
        let text = format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\nconfigurations:\n  \
             graylog:\n    rule_id:\n      lab: 65f0c0ffee0123456789abcd\n    query: q\n  \
             splunk:\n    rule_id::prod: whatever\n    enabled: true\ndetection_model: x\n"
        );
        std::fs::write(rules.join("g.yaml"), &text).unwrap();
        let migration = migrate(&OsFs, dir.path(), &rules);
        assert_eq!(
            (migration.shards_written, migration.ids),
            (1, 1),
            "{migration:?}"
        );
        let [report] = migration.rules.as_slice() else {
            panic!("one rule: {migration:?}");
        };
        let RuleOutcome::Migrated {
            unused, bindings, ..
        } = &report.outcome
        else {
            panic!("migrated: {report:?}");
        };
        assert_eq!(
            bindings
                .iter()
                .map(|b| (b.platform.as_str(), b.tenant.as_str(), b.stored.as_str()))
                .collect::<Vec<_>>(),
            [("graylog", "lab", "65f0c0ffee0123456789abcd")]
        );
        assert_eq!(
            unused
                .iter()
                .map(|b| b.platform.as_str())
                .collect::<Vec<_>>(),
            ["splunk"]
        );
        let kept = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        assert_eq!(kept.get("graylog", "lab"), Some("65f0c0ffee0123456789abcd"));
        assert_eq!(kept.get("splunk", "prod"), None);
        let stripped = std::fs::read_to_string(rules.join("g.yaml")).unwrap();
        assert!(!stripped.contains("rule_id"), "{stripped}");
    }

    /// Every built-in platform whose ids the deployment state keeps is migrated,
    /// and no other (the registry's table, not a list of two), but for
    /// HarfangLab: no rule file ever held the id of one of its YARA files.
    #[test]
    fn the_migrated_platforms_are_the_ones_the_registry_says_keep_ids() {
        for platform in crate::state::state_platforms() {
            let migrated = super::super::migrated_platform(platform);
            assert_eq!(migrated, platform != "harfanglab", "{platform}");
        }
        for platform in [
            "sentinel",
            "microsoft_defender",
            "splunk",
            "elastic",
            "acme",
            "",
        ] {
            assert!(!super::super::migrated_platform(platform), "{platform}");
        }
        assert_eq!(crate::state::state_platforms().len(), 9);
    }

    /// A rules folder outside the workspace: a file has no relative name, so
    /// the report gives its whole path.
    #[test]
    fn a_rule_outside_the_workspace_is_named_by_its_whole_path() {
        let dir = workspace();
        let rules = tempfile::tempdir().unwrap();
        let path = rules.path().join("a.yaml");
        std::fs::write(&path, rule_text()).unwrap();
        let migration = migrate(&OsFs, dir.path(), rules.path());
        let files: Vec<&str> = migration.rules.iter().map(|r| r.file.as_str()).collect();
        assert_eq!(files, [path.display().to_string()]);
    }
}

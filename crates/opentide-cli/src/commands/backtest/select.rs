//! Which rules a run looks at (`specs/backtest.md`, Rules and tenants):
//! `--changed` is the rules whose files the change touches against the merge
//! base, as `validate query --live --changed` reads them, each with the
//! content its base held; `--all` is the catalogue; `--file` and `--uuid` name
//! rules. `--changed` and the others never mix (a usage error).
//!
//! A rule the change **deleted** is no longer in the workspace: its identity
//! and blocks come from its base text, and it is retired.

use std::path::Path;

use opentide_compile::Rule;
use opentide_compile::dry_run::{self, Request as DryRequest};
use opentide_compile::git::{self, ChangeState};
use opentide_workspace::{FileSystem as _, Workspace};

use super::{Args, COMMAND, Context, Request, Scope};
use crate::commands::Report;
use crate::commands::result::ExitCode;
use crate::envelope::{Failure, code};

/// How a selected rule relates to the change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    /// Named, or in the catalogue: no base to compare with.
    Present,
    /// The change added the file.
    Added,
    /// The change edited the file.
    Modified,
    /// The change deleted the file: the rule is retired.
    Deleted,
}

impl Change {
    /// How the run's diff changed the file.
    fn of(state: ChangeState) -> Self {
        match state {
            ChangeState::Added => Self::Added,
            ChangeState::Modified => Self::Modified,
            ChangeState::Deleted => Self::Deleted,
        }
    }

    /// Its name in the plan.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Present => "present",
            Self::Added => "added",
            Self::Modified => "modified",
            Self::Deleted => "deleted",
        }
    }
}

/// One rule file a run looks at.
#[derive(Clone, Debug)]
pub struct Candidate {
    /// The file, relative to the workspace, as `/`.
    pub path: String,
    /// How the change touched it.
    pub change: Change,
    /// The rule at the head; `None` for a deleted file.
    pub head: Option<Rule>,
    /// The rule its base held, for a modified or deleted file; `None` when the
    /// change added it, there is no base, or the base does not read as a rule.
    pub base: Option<Rule>,
}

impl Candidate {
    /// The rule that says what the file is: the head's, or a deleted file's
    /// base.
    pub fn rule(&self) -> Option<&Rule> {
        self.head.as_ref().or(self.base.as_ref())
    }
}

/// The rules a run looks at, and what it has to say about how it found them.
#[derive(Debug, Default)]
pub struct Selected {
    /// The rule files, in path order.
    pub rules: Vec<Candidate>,
    /// Lines for the report's warnings.
    pub warnings: Vec<String>,
    /// The change touches `.opentide/configurations/` (`--changed` only): every
    /// result carries the note `config_changed`, because the configuration was
    /// read from the base.
    pub config_changed: bool,
    /// What the head's `backtest.toml` holds, when the change touches it and
    /// does not delete it: where a run reads the exceptions the change adds.
    pub head_config: Option<String>,
    /// The files the base holds in `.opentide/configurations/` (`--changed`
    /// with a base): the configuration a run reads, so a change never judges
    /// itself ([`super::trusted`]). `None` without a base, or off `--changed`.
    pub trusted: Option<Vec<(String, Vec<u8>)>>,
}

/// The rule `text` holds, as the file at `path`; `None` when it is not a rule
/// document.
pub fn parse_rule(text: &str, path: &str) -> Option<Rule> {
    let document = opentide_schema::node::load(text).ok()?;
    let root = document.root_node()?;
    Some(Rule::new(root, Some(path.to_owned())))
}

/// The rule file at `file`, `root`-relative as `/`.
fn read_rule(workspace: &Workspace, file: &Path) -> Option<Rule> {
    let bytes = workspace.fs().read(file).ok()?;
    let text = String::from_utf8_lossy(&bytes);
    let path = file.strip_prefix(workspace.root()).map_or_else(
        |_| file.to_string_lossy().into_owned(),
        opentide_workspace::index::posix,
    );
    parse_rule(text.trim_start_matches('\u{feff}'), &path)
}

/// A usage error of the selection: exit 2, naming the argument.
fn refused(message: String, argument: &str) -> Box<Report> {
    let mut failure = Failure::new(code::USAGE_ERROR, message);
    failure.argument = Some(argument.to_owned());
    Box::new(Report::failed(COMMAND, ExitCode::Usage, failure))
}

/// The rules `args` and `request` select.
///
/// # Errors
///
/// The report of a selection that cannot be made: a `--file` or `--uuid` that
/// names no rule, `--changed` outside a checkout.
pub fn select(
    args: &Args,
    request: &Request,
    workspace: &Workspace,
    cx: &Context<'_>,
) -> Result<Selected, Box<Report>> {
    match request.scope {
        Scope::Changed => changed(workspace, cx),
        Scope::All | Scope::Named => local(args, request, workspace, cx),
    }
}

/// `--all`, `--file` and `--uuid`: rule files of the rules folder.
fn local(
    args: &Args,
    request: &Request,
    workspace: &Workspace,
    cx: &Context<'_>,
) -> Result<Selected, Box<Report>> {
    let fs = workspace.fs().as_ref();
    let (rules_dir, folder) = dry_run::rules_folder(workspace);
    let all = opentide_compile::plan::local_scope(fs, &rules_dir, &folder);
    let mut selected = Selected::default();
    if !all.nested.is_empty() {
        selected.warnings.push(format!(
            "{} rule file(s) in subfolders of {folder} are not measured: a rule file sits \
             directly in the rules folder",
            all.nested.len()
        ));
    }
    let files = if request.scope == Scope::All {
        all.files
    } else {
        let named = DryRequest {
            files: args.files.clone(),
            uuids: args.uuids.clone(),
            ..DryRequest::default()
        };
        let (scope, unmatched) = dry_run::selected_scope(fs, workspace, &all, &named, cx.cwd);
        if !unmatched.is_empty() {
            // The first value that matched nothing names the option it came from.
            let argument = if args.files.contains(&unmatched[0]) {
                "--file"
            } else {
                "--uuid"
            };
            return Err(refused(
                format!("No rule matches {}", unmatched.join(", ")),
                argument,
            ));
        }
        scope.files
    };
    for file in files {
        if let Some(rule) = read_rule(workspace, &file) {
            selected.rules.push(Candidate {
                path: rule.file.clone().unwrap_or_default(),
                change: Change::Present,
                head: Some(rule),
                base: None,
            });
        }
    }
    selected.rules.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(selected)
}

/// `--changed`: the rule files the change touches against the merge base, as
/// `validate query --live --changed` reads them, each with its base.
fn changed(workspace: &Workspace, cx: &Context<'_>) -> Result<Selected, Box<Report>> {
    let (rules_dir, folder) = dry_run::rules_folder(workspace);
    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let source = git::diff_source(&lookup);
    let root = opentide_workspace::OsFs.resolve(workspace.root());
    let placed =
        |at: &Path, spelled: &str| git::folder_in_checkout(&root, cx.cwd, &lookup, at, spelled);
    let rules = placed(&rules_dir, &folder);
    let configurations = placed(&root.join(super::trusted::FOLDER), super::trusted::FOLDER);
    let in_configurations = |path: &str| configurations.below(path).is_some();
    let is_rule = |path: &str| {
        !git::split_rule_paths(&[path.to_owned()], &rules)
            .0
            .is_empty()
    };
    let (changed, note) = git::changed_rules(&root, cx.cwd, &lookup, source, &|path| {
        is_rule(path) || path_is_nested(path, &rules) || in_configurations(path)
    })
    .map_err(|error| refused_by_git(&error, "--changed"))?;
    let trusted = git::base_files(&root, cx.cwd, &lookup, source, super::trusted::FOLDER)
        .map_err(|error| refused_by_git(&error, "--changed"))?;
    let mut selected = Selected {
        trusted,
        config_changed: changed.iter().any(|file| in_configurations(&file.path)),
        head_config: head_config(&changed, &configurations),
        ..Selected::default()
    };
    let nested: Vec<&str> = changed
        .iter()
        .filter(|rule| !is_rule(&rule.path) && !in_configurations(&rule.path))
        .map(|rule| rule.path.as_str())
        .collect();
    if !nested.is_empty() {
        selected.warnings.push(format!(
            "{} changed rule file(s) in subfolders of {folder} are not measured: {}",
            nested.len(),
            nested.join(", ")
        ));
    }
    for rule in changed.iter().filter(|rule| is_rule(&rule.path)) {
        let Some(name) = Path::new(&rule.path).file_name() else {
            continue;
        };
        let file = rules_dir.join(name);
        let path = file
            .strip_prefix(workspace.root())
            .map_or_else(|_| rule.path.clone(), opentide_workspace::index::posix);
        let base = rule
            .base
            .as_deref()
            .and_then(|text| parse_rule(text.trim_start_matches('\u{feff}'), &path));
        let head = match rule.state {
            ChangeState::Deleted => None,
            ChangeState::Added | ChangeState::Modified => read_rule(workspace, &file),
        };
        if head.is_none() && base.is_none() {
            selected.warnings.push(format!(
                "{path} is not a rule document that opentide can read, so it is not measured"
            ));
            continue;
        }
        selected.rules.push(Candidate {
            path,
            change: Change::of(rule.state),
            head,
            base,
        });
    }
    trust_warnings(&mut selected);
    pair_renames(&mut selected.rules);
    selected.rules.sort_by(|a, b| a.path.cmp(&b.path));
    tracing::info!(rules = selected.rules.len(), "backtest_scope_changed");
    let uncommitted: Vec<std::path::PathBuf> = selected
        .rules
        .iter()
        .filter_map(|rule| {
            Path::new(&rule.path)
                .file_name()
                .map(|name| rules_dir.join(name))
        })
        .collect();
    selected.warnings.extend(
        git::no_commits_warning(&root, &lookup, NO_COMMITS_ADVICE)
            .or(note)
            .or_else(|| {
                git::uncommitted_warning(
                    &root,
                    &lookup,
                    std::slice::from_ref(&rules_dir),
                    false,
                    &uncommitted,
                )
            }),
    );
    Ok(selected)
}

/// What a run says about the configuration it reads: from the base, from the
/// working tree for lack of a base, or from a base that defines nothing.
fn trust_warnings(selected: &mut Selected) {
    match &selected.trusted {
        None => selected.warnings.push(
            "the diff has no base to read the configuration from (a new branch or a root \
             commit): the working tree's .opentide/configurations/ applies, including the \
             change's own budgets and tenants"
                .to_owned(),
        ),
        Some(files) if files.is_empty() => selected.warnings.push(
            "the base has no .opentide/configurations/, so it defines no tenants: nothing was \
             measured"
                .to_owned(),
        ),
        Some(_) => {}
    }
    if selected.config_changed && selected.trusted.is_some() {
        selected.warnings.push(
            "the change touches .opentide/configurations/, which is read from the base: its \
             budgets, exceptions, tenants and modifiers apply once it merges"
                .to_owned(),
        );
    }
}

/// The head's text of `backtest.toml` when the change touches it.
fn head_config(
    changed: &[git::ChangedRule],
    configurations: &git::CheckoutFolder,
) -> Option<String> {
    changed
        .iter()
        .find(|file| configurations.below(&file.path) == Some("backtest.toml"))
        .and_then(|file| file.head.clone())
}

/// A rule file the diff deleted and one it added with the same
/// `metadata.uuid` are one rule that moved (the diff tracks no renames): the
/// new path is a **modified** rule, whose base is the old path's text. A
/// rename that changes no byte is then `skipped` (`unchanged`), and one with
/// edits is measured against its base. A deleted file and an added one of
/// different rules stay retired and new.
fn pair_renames(rules: &mut Vec<Candidate>) {
    let mut at = 0;
    while at < rules.len() {
        if rules[at].change != Change::Deleted {
            at += 1;
            continue;
        }
        let Some(uuid) = rules[at].base.as_ref().map(|rule| rule.uuid.clone()) else {
            at += 1;
            continue;
        };
        let Some(added) = rules.iter().position(|other| {
            other.change == Change::Added
                && other.head.as_ref().is_some_and(|rule| rule.uuid == uuid)
        }) else {
            at += 1;
            continue;
        };
        // The added file takes the deleted one's base before the deleted one
        // leaves the list, so no index moves.
        let base = rules[at].base.take();
        rules[added].change = Change::Modified;
        rules[added].base = base;
        rules.remove(at);
    }
}

/// What to do when HEAD names no commit.
const NO_COMMITS_ADVICE: &str = "commit the rules, or use --all to measure every rule";

/// Whether `path` is a rule file in a subfolder of the rules folder.
fn path_is_nested(path: &str, folder: &git::CheckoutFolder) -> bool {
    !git::split_rule_paths(&[path.to_owned()], folder)
        .1
        .is_empty()
}

/// The report of a diff that could not be made: the run could not start, so
/// exit 2 (exit 1 is a result at `error`, and nothing else).
pub fn refused_by_git(error: &git::GitError, argument: &str) -> Box<Report> {
    let (message, failure_code) = match error {
        git::GitError::MissingCheckout(searched) => (
            format!(
                "{argument} needs a git checkout; no .git was found from {}",
                searched.display()
            ),
            code::USAGE_ERROR,
        ),
        git::GitError::PushBase(message) | git::GitError::Refused(message) => {
            (message.clone(), code::USAGE_ERROR)
        }
        git::GitError::Failed(message) => (message.clone(), crate::commands::COMMAND_FAILED),
    };
    let mut failure = Failure::new(failure_code, message);
    failure.argument = Some(argument.to_owned());
    Box::new(Report::failed(COMMAND, ExitCode::Usage, failure))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The head's `backtest.toml` is the one of the configuration folder: a
    /// file of that name elsewhere, or another file of the folder, is not it.
    #[test]
    fn the_head_config_is_the_configuration_folders_backtest_toml() {
        let changed = |path: &str, head: &str| git::ChangedRule {
            path: path.to_owned(),
            state: ChangeState::Modified,
            base: None,
            head: Some(head.to_owned()),
        };
        let files = [
            changed("objects/rules/backtest.toml", "a rule's folder"),
            changed(".opentide/configurations/platforms/splunk.toml", "splunk"),
            changed(
                "ws/.opentide/configurations/backtest.toml",
                "another workspace's",
            ),
            changed(
                ".opentide/configurations/backtest.toml",
                "the configuration",
            ),
        ];
        let dir = tempfile::tempdir().unwrap();
        let folder = git::folder_in_checkout(
            dir.path(),
            dir.path(),
            &|_| None,
            &dir.path().join(super::super::trusted::FOLDER),
            super::super::trusted::FOLDER,
        );
        assert_eq!(
            head_config(&files, &folder).as_deref(),
            Some("the configuration")
        );
        assert_eq!(head_config(&files[..3], &folder), None);
    }

    fn rule(uuid: &str, name: &str) -> Rule {
        let yaml = format!("metadata:\n  uuid: {uuid}\nname: {name}\n");
        let document = opentide_schema::node::load(&yaml).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    fn candidate(path: &str, change: Change, head: Option<Rule>, base: Option<Rule>) -> Candidate {
        Candidate {
            path: path.to_owned(),
            change,
            head,
            base,
        }
    }

    const MOVED: &str = "00000000-0000-4000-8000-000000000001";
    const OTHER: &str = "00000000-0000-4000-8000-000000000002";

    fn deleted(path: &str, uuid: &str) -> Candidate {
        candidate(path, Change::Deleted, None, Some(rule(uuid, "old")))
    }

    fn added(path: &str, uuid: &str) -> Candidate {
        candidate(path, Change::Added, Some(rule(uuid, "new")), None)
    }

    /// What is left of a list after the pairing, as (path, change, the base's
    /// name).
    fn left(rules: &[Candidate]) -> Vec<(&str, Change, Option<&str>)> {
        rules
            .iter()
            .map(|candidate| {
                (
                    candidate.path.as_str(),
                    candidate.change,
                    candidate.base.as_ref().map(|base| base.name.as_str()),
                )
            })
            .collect()
    }

    #[test]
    fn a_deleted_file_and_an_added_one_of_one_uuid_are_one_modified_rule_whatever_their_order() {
        // The added file after the deleted one, and before it, each with an
        // unrelated file on both sides.
        let mut after = vec![
            added("a.yaml", OTHER),
            deleted("b.yaml", MOVED),
            added("c.yaml", MOVED),
        ];
        pair_renames(&mut after);
        assert_eq!(
            left(&after),
            [
                ("a.yaml", Change::Added, None),
                ("c.yaml", Change::Modified, Some("old")),
            ]
        );
        let mut before = vec![
            added("a.yaml", MOVED),
            deleted("b.yaml", MOVED),
            deleted("c.yaml", OTHER),
        ];
        pair_renames(&mut before);
        assert_eq!(
            left(&before),
            [
                ("a.yaml", Change::Modified, Some("old")),
                ("c.yaml", Change::Deleted, Some("old")),
            ]
        );
    }

    #[test]
    fn a_deleted_file_and_an_added_one_of_different_rules_stay_retired_and_new() {
        let mut rules = vec![deleted("a.yaml", MOVED), added("b.yaml", OTHER)];
        pair_renames(&mut rules);
        assert_eq!(
            left(&rules),
            [
                ("a.yaml", Change::Deleted, Some("old")),
                ("b.yaml", Change::Added, None),
            ]
        );
    }
}

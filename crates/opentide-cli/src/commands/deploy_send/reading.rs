//! The read phase of a run: its options checked, the rule files it reads,
//! and the status promotion that rewrites them before the plan reads them.

use std::path::PathBuf;

use opentide_compile::exclusions::select::Reselection;
use opentide_compile::plan::{self, Scope};
use opentide_compile::strategy::{self, RunStrategies, StatusStrategy};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::Workspace;

use super::super::result::CommandResult;
use super::{Args, Context, Unpromote, failed, prune_refusal, retire_definitions_refusal, usage};
use crate::env::Env;
use crate::envelope::code;
use crate::json::{Json, Object};

/// `--uuid` or `--file` named rules no file in `folder` holds: failed,
/// exit 1.
pub(super) fn unmatched_files(folder: &str, unmatched: &[String]) -> CommandResult {
    let mut result = failed(&format!(
        "No rule file directly in {folder} matched: {}",
        unmatched.join(", ")
    ));
    result.data = Object::from([
        ("scope".into(), Json::str("selected")),
        (
            "unmatched".into(),
            Json::Array(unmatched.iter().map(Json::str).collect()),
        ),
        ("dry_run".into(), Json::Bool(false)),
    ]);
    result
}

/// Whether the run would promote statuses (`StatusStrategy.RELEASE in run`
/// on a push in CI, reading the changed files, without `--skip-promotion`).
fn promotes(args: &Args, runs: &[StatusStrategy], env: &Env) -> bool {
    let reads_changes = !args.all && !args.narrowed();
    !args.skip_promotion && super::super::promotion_preview::applies(runs, reads_changes, env)
}

/// The run's strategies, once its options are checked, and what the
/// workspace's configuration owns: the removed plan variable is refused,
/// `--strategy` is required and parsed, and `--prune` needs a `RELEASE` run.
pub(super) fn strategies(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
) -> Result<(opentide_compile::Owned, RunStrategies), Box<CommandResult>> {
    if let Some(value) = cx
        .env
        .get(strategy::REMOVED_PLAN_ENV)
        .filter(|value| !value.trim().is_empty())
    {
        return Err(Box::new(usage(
            &strategy::removed_plan_message(Some(value), false),
            code::USAGE_INVALID_VALUE,
            None,
        )));
    }
    if args.strategies.is_empty() {
        return Err(Box::new(usage(
            opentide_compile::dry_run::STRATEGY_REQUIRED,
            code::USAGE_MISSING_OPTION,
            Some("--strategy"),
        )));
    }
    let owned = opentide_compile::Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| {
        Box::new(
            failed(&error.to_string())
                .with_code(opentide_schema::configuration::codes::SCHEMA_VALIDATION),
        )
    })?
    // Read once, in UTC, for every rule and tenant of the run (exclusions
    // 1.0, "Dates").
    .with_today(opentide_compile::exclusions::day(cx.now));
    let runs: RunStrategies =
        match strategy::parse_strategies(&args.strategies, &owned.statuses, "--strategy") {
            Ok(runs) => runs,
            Err(error) => {
                let mut result = usage(
                    &error.to_string(),
                    code::USAGE_INVALID_CHOICE,
                    Some("--strategy"),
                );
                result.failure.suggestion =
                    opentide_compile::dry_run::strategy_suggestion(&args.strategies);
                return Err(Box::new(result));
            }
        };
    if let Some(message) = prune_refusal(args.prune, &runs, &args.uuids, &args.files) {
        return Err(Box::new(usage(message, code::USAGE_ERROR, Some("--prune"))));
    }
    if let Some(message) =
        retire_definitions_refusal(args.retire_definitions, &runs, &args.uuids, &args.files)
    {
        return Err(Box::new(usage(
            message,
            code::USAGE_ERROR,
            Some("--retire-definitions"),
        )));
    }
    Ok((owned, runs))
}

/// The rule files a run reads ([`scope`]).
pub(super) struct Reads {
    /// The rules folder.
    rules_dir: PathBuf,
    /// The rules folder as the workspace spells it.
    pub(super) folder: String,
    /// The files.
    pub(super) scope: Scope,
    /// `--uuid` or `--file` named the rules.
    pub(super) selecting: bool,
}

/// The rule files the run reads: those `--uuid` and `--file` name, every
/// file of the rules folder with `--all`, else those the commits changed.
pub(super) fn scope(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    plan_warnings: &mut Vec<String>,
) -> Result<Reads, Box<CommandResult>> {
    let fs = workspace.fs().as_ref();
    let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(workspace);
    let local = plan::local_scope(fs, &rules_dir, &folder);
    let selecting = args.narrowed();
    let request = opentide_compile::dry_run::Request {
        records_inflight: false,
        // The sender refuses a rule whose record did not fold.
        refused: std::collections::BTreeMap::new(),
        strategies: args.strategies.clone(),
        all: args.all,
        uuids: args.uuids.clone(),
        files: args.files.clone(),
        platform: args.platform.clone(),
        platforms: Vec::new(),
        wide: args.wide,
        keep_deprecated: args.keep_deprecated,
        removed_plan: None,
        cwd: cx.cwd.to_path_buf(),
        plugins: crate::plugins::plugin_ids(),
    };
    let scope: Scope = if selecting {
        let (scope, unmatched) =
            opentide_compile::dry_run::selected_scope(fs, workspace, &local, &request, cx.cwd);
        if !unmatched.is_empty() {
            return Err(Box::new(unmatched_files(&folder, &unmatched)));
        }
        scope
    } else if args.all {
        local
    } else {
        let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
        let top = workspace.root().to_path_buf();
        match opentide_compile::dry_run::git_scope(&top, cx.cwd, &lookup, &rules_dir, &folder) {
            Ok((scope, warning)) => {
                plan_warnings.extend(warning);
                scope
            }
            Err(error) if error.exit_code == 2 => {
                return Err(Box::new(usage(&error.message, "usage_error", None)));
            }
            Err(error) => return Err(Box::new(failed(&error.message))),
        }
    };
    Ok(Reads {
        rules_dir,
        folder,
        scope,
        selecting,
    })
}

/// The rules a change of `exclusions.toml` adds to a run that reads the
/// changes, their files added to what it reads.
pub(super) fn reselect(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    reads: &mut Reads,
) -> Result<Reselection, Box<CommandResult>> {
    if args.all || reads.selecting {
        return Ok(Reselection::default());
    }
    let env = |name: &str| cx.env.get(name).map(str::to_owned);
    let mut found = opentide_compile::exclusions::select::reselected(
        workspace, owned, cx.cwd, &env,
    )
    .map_err(|error| {
        if error.exit_code() == 2 {
            Box::new(usage(&error.message(), "usage_error", None))
        } else {
            Box::new(failed(&error.message()))
        }
    })?;
    found.add_to(&mut reads.scope, &reads.rules_dir);
    Ok(found)
}

/// What the run's status promotion would warn about.
pub(super) fn promotion_warnings(
    args: &Args,
    cx: &Context<'_>,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    plan_warnings: &mut Vec<String>,
) {
    if !args.skip_promotion {
        let reads_changes = !args.all && !args.narrowed();
        plan_warnings.extend(super::super::promotion_preview::warnings(
            runs,
            reads_changes,
            cx.env,
            opentide_compile::promotion::Settings::new(&owned.config, &owned.statuses).enabled,
        ));
    }
}

/// The status promotion of a run that promotes ([`promotes`]): the
/// workspace with the files it rewrote read again, or `None` when the run
/// promotes nothing.
pub(super) fn promote(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    reads: &mut Reads,
    promoted: &mut Unpromote,
) -> Result<Option<Workspace>, Box<CommandResult>> {
    // Promotion rewrites the promoted rules' status on disk; the workspace
    // read before it still holds the old status, which routes those rules
    // to no RELEASE tenant and compiles them with the old status.
    if !promotes(args, runs, cx.env) {
        return Ok(None);
    }
    let fs = workspace.fs().as_ref();
    let settings = opentide_compile::promotion::Settings::new(&owned.config, &owned.statuses);
    let debug = cx.debug || cx.env.opentide_debug();
    let local = if debug {
        plan::local_scope(fs, &reads.rules_dir, &reads.folder).files
    } else {
        Vec::new()
    };
    let promotion = super::super::deploy_promote::Promotion {
        settings: &settings,
        changed: &reads.scope.files,
        local: &local,
        debug,
    };
    super::super::deploy_promote::guard_termination();
    // The files it rewrote, even when a write failed part-way: put
    // back unless a tenant receives their rule (#1653).
    let (rewritten, outcome) = super::super::deploy_promote::run(&promotion, &cx.lines);
    promoted.files = rewritten;
    if let Err(stop) = outcome {
        return Err(Box::new(super::super::deploy_promote::stopped(&stop)));
    }
    if debug {
        // Whole-folder promotion: deploy what it promoted besides the
        // files the push changed, never the rest of the folder (#1653).
        for file in &promoted.files {
            if !reads.scope.files.contains(&file.path) {
                reads.scope.files.push(file.path.clone());
            }
        }
    }
    // Read the files the promotion may have rewritten again (a clone
    // shares every other parse), so the plan and the payloads see the
    // promoted status.
    let changes: Vec<opentide_workspace::Change> = reads
        .scope
        .files
        .iter()
        .chain(&local)
        .map(opentide_workspace::Change::changed)
        .collect();
    let mut promoted = workspace.clone();
    if let Err(error) = promoted.invalidate(&changes) {
        return Err(Box::new(failed(&error.to_string())));
    }
    Ok(Some(promoted))
}

#[cfg(test)]
mod tests {
    use opentide_compile::strategy::StatusStrategy;
    use opentide_workspace::sysdig_falco::{Key, Kind};

    use super::{Args, promotes};
    use crate::env::Env;

    /// A run that names its rules never promotes, `--skip-promotion` or
    /// not: `drift fix`'s narrowed deploys rely on it to leave the rule files
    /// alone. Only a run that reads the push's changes does.
    #[test]
    fn only_a_run_that_reads_the_pushs_changes_promotes() {
        let push = Env::from_pairs([
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "push"),
            ("GITHUB_REF", "refs/heads/main"),
            (opentide_compile::git::DEFAULT_BRANCH_ENV, "main"),
        ]);
        let release = [StatusStrategy::Release];
        assert!(promotes(&Args::default(), &release, &push));
        let skipped = Args {
            skip_promotion: true,
            ..Args::default()
        };
        assert!(!promotes(&skipped, &release, &push));
        let all = Args {
            all: true,
            ..Args::default()
        };
        assert!(!promotes(&all, &release, &push));
        let uuids = Args {
            uuids: vec!["00000000-0000-4000-8051-000000000002".to_owned()],
            ..Args::default()
        };
        assert!(!promotes(&uuids, &release, &push));
        let files = Args {
            files: vec!["objects/rules/a.yaml".to_owned()],
            ..Args::default()
        };
        assert!(!promotes(&files, &release, &push));
        let definitions = Args {
            definitions: vec![(
                "eu3".to_owned(),
                Key {
                    kind: Kind::Macro,
                    name: "shell_procs".to_owned(),
                    append: false,
                },
            )],
            ..Args::default()
        };
        assert!(!promotes(&definitions, &release, &push));
    }
}

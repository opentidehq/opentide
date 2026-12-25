//! The routing phase of a run: the rules the plan selects, the rules whose
//! file is gone, the platforms narrowed to `--platform`, and each rule's
//! tenants; a run with nothing to send, or no tenant to send it to, ends
//! here.

use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::plan::{self, SelectOptions};
use opentide_compile::strategy::StatusStrategy;
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::Workspace;

use super::super::query::{Configured, log_unset};
use super::super::result::{CommandResult, ExitCode, Status};
use super::reading::Reads;
use super::{Args, Context, failed, names, refusal};
use crate::json::{Json, Object};

/// What a run whose platforms have no tenants does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Tenantless {
    /// `--skip-unconfigured`, every platform tenantless and no rule
    /// refused: skipped, exit 0.
    Skipped,
    /// Planning refused rules as well: failed, exit 1.
    Refused,
    /// Failed, exit 1.
    Failed,
}

/// The result of a run that planned rules for platforms with no tenants:
/// `detail` says which, `advice` how to add one, `missing` maps each to its
/// file.
pub(super) fn no_tenants(
    kind: Tenantless,
    detail: &str,
    advice: &str,
    missing: Json,
    plan: Json,
) -> CommandResult {
    let (status, message, exit) = match kind {
        Tenantless::Skipped => (
            Status::Skipped,
            format!("Skipped deploy: {detail}"),
            ExitCode::Success,
        ),
        Tenantless::Refused => (
            Status::Failed,
            format!("Planning refused rules; {detail}"),
            ExitCode::Failure,
        ),
        Tenantless::Failed => (
            Status::Failed,
            format!("Cannot deploy: {detail}"),
            ExitCode::Failure,
        ),
    };
    CommandResult {
        status,
        message: Some(message),
        exit,
        data: Object::from([
            ("advice".into(), Json::str(advice)),
            ("missing_tenants".into(), missing),
            ("deployed".into(), Json::Array(Vec::new())),
            ("dry_run".into(), Json::Bool(false)),
            ("plan".into(), plan),
        ]),
        ..CommandResult::default()
    }
}

/// A skipped deploy, in the same envelope as one that planned rules;
/// a run whose planning refused a rule failed.
pub(super) fn nothing(message: &str, refused: bool, field: (&str, Json)) -> CommandResult {
    let (status, message, exit) = if refused {
        (
            Status::Failed,
            format!("{message}; planning reported rule errors"),
            ExitCode::Failure,
        )
    } else {
        (Status::Skipped, message.to_owned(), ExitCode::Success)
    };
    CommandResult {
        status,
        message: Some(message),
        exit,
        data: Object::from([
            (field.0.to_owned(), field.1),
            ("deployed".into(), Json::Array(Vec::new())),
            ("dry_run".into(), Json::Bool(false)),
            ("plan".into(), Json::Object(Object::new())),
        ]),
        ..CommandResult::default()
    }
}

/// Which rules the run reads, as [`super::deploy_retire::find`] reads
/// evidence of deleted ones.
fn retire_mode(args: &Args) -> super::deploy_retire::Mode {
    if args.narrowed() {
        super::deploy_retire::Mode::Selected
    } else if args.all {
        super::deploy_retire::Mode::All
    } else {
        super::deploy_retire::Mode::Changes
    }
}

/// The plan's selection of the rules the run reads: each platform's rules,
/// the rules planning refused, and the blocks a status kept out.
pub(super) fn select(
    args: &Args,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    reads: &Reads,
    plan_warnings: &mut Vec<String>,
    plan_skipped: &mut Vec<plan::Skipped>,
) -> Result<plan::Selection, Box<CommandResult>> {
    let fs = workspace.fs().as_ref();
    let enabled = plan::enabled_with(&owned.config, &crate::plugins::plugin_ids());
    let read = |path: &Path| plan::read_object_file(fs, path);
    let keep_deprecated = args.keep_deprecated.unwrap_or(!args.all);
    let selection = plan::select(
        &owned.statuses,
        &reads.scope,
        &read,
        &SelectOptions {
            runs,
            wide: args.wide,
            keep_deprecated,
            enabled: &enabled,
            folder: &reads.folder,
            log: false,
        },
    );
    let mut selection = match selection {
        Ok(selection) => selection,
        Err(plan::PlanError::ObjectFile { path, problem }) => {
            // The `yaml_parse` finding `validate` reports for the file, with
            // its place (D9: `command_failed`, an absolute path, no place).
            let (message, diagnostic) =
                opentide_compile::dry_run::object_file_refusal(workspace, &path, &problem);
            return Err(Box::new(match diagnostic {
                Some(found) => refusal(
                    super::super::YAML_PARSE.to_owned(),
                    &message,
                    Some(Json::Array(vec![found])),
                ),
                None => failed(&message),
            }));
        }
        Err(plan::PlanError::Failed(message)) => {
            if !reads.scope.nested.is_empty() {
                plan_warnings.push(plan::nested_warning(&reads.scope.nested, &reads.folder));
            }
            return Err(Box::new(failed(&message)));
        }
    };
    plan::leave_undeployable(&mut selection);
    plan_warnings.extend(selection.warnings.iter().cloned());
    if args.all && args.keep_deprecated.is_none() {
        let options = SelectOptions {
            runs,
            wide: args.wide,
            keep_deprecated: true,
            enabled: &enabled,
            folder: &reads.folder,
            log: false,
        };
        let kept = quietly(|| plan::select(&owned.statuses, &reads.scope, &read, &options));
        plan_warnings.extend(deprecated_note(
            &selection,
            kept.ok().as_ref(),
            args.platform.as_deref(),
        ));
    }
    // `--platform`: another platform's blocks are not this run's to count
    // as left out (#1662, D11).
    plan_skipped.extend(
        selection
            .skipped
            .iter()
            .filter(|entry| args.platform.as_ref().is_none_or(|p| p == &entry.platform))
            .cloned(),
    );
    Ok(selection)
}

/// `f`, with nothing it logs written: a second reading of the plan, whose
/// warnings the first one already gave.
pub(crate) fn quietly<T>(f: impl FnOnce() -> T) -> T {
    tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), f)
}

/// What `--all` leaves out without `--keep-deprecated` (#3415): the note
/// naming how many blocks whose status maps to DISABLEMENT or DELETION
/// `kept` (the same plan with them kept) deploys and `selection` does not,
/// on `platform` alone when the run names one; `None` when there are none.
pub(crate) fn deprecated_note(
    selection: &plan::Selection,
    kept: Option<&plan::Selection>,
    platform: Option<&str>,
) -> Option<String> {
    let kept = kept?;
    let left_out = kept
        .platforms
        .iter()
        .filter(|(name, _)| platform.is_none_or(|platform| platform == name.as_str()))
        .map(|(name, uuids)| {
            let chosen = selection.platforms.get(name);
            uuids
                .iter()
                .filter(|uuid| chosen.is_none_or(|chosen| !chosen.contains(uuid)))
                .count()
        })
        .sum::<usize>();
    (left_out > 0).then(|| {
        format!(
            "--all left out {} whose status maps to DISABLEMENT or DELETION, so their rules are \
             not disabled or deleted on the tenants; --keep-deprecated includes them",
            plan::plural(left_out, "platform block")
        )
    })
}

/// [`deprecated_note`] for a dry run of `--all` (which plans every rule of
/// the rules folder): `None` when the run keeps those blocks, or when its
/// strategies or its rules do not read (the dry run reports that itself).
pub(crate) fn dry_run_deprecated_note(
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    args: &super::super::deploy::Args,
    reads: &plan::ReadCache,
) -> Option<String> {
    if !args.all || args.keep_deprecated.is_some() {
        return None;
    }
    let runs = opentide_compile::strategy::parse_strategies(
        &args.strategies,
        &owned.statuses,
        "--strategy",
    )
    .ok()?;
    let fs = workspace.fs().as_ref();
    let (rules_dir, folder) = opentide_compile::dry_run::rules_folder(workspace);
    let scope = plan::local_scope(fs, &rules_dir, &folder);
    let enabled = plan::enabled_with(&owned.config, &crate::plugins::plugin_ids());
    let read = |path: &Path| reads.read(fs, path);
    let select = |keep_deprecated: bool| {
        let options = SelectOptions {
            runs: &runs,
            wide: args.wide,
            keep_deprecated,
            enabled: &enabled,
            folder: &folder,
            log: false,
        };
        quietly(|| plan::select(&owned.statuses, &scope, &read, &options)).ok()
    };
    deprecated_note(
        &select(false)?,
        select(true).as_ref(),
        args.platform.as_deref(),
    )
}

/// The rules deployed earlier whose file is gone (#1713): warned about,
/// and with `--prune` retired by the run.
pub(super) fn retirements(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    plan_warnings: &mut Vec<String>,
    retirable: &mut Option<Json>,
) -> super::deploy_retire::Found {
    let found = super::deploy_retire::find(&super::deploy_retire::Search {
        workspace,
        owned,
        env: cx.env,
        cwd: cx.cwd,
        mode: retire_mode(args),
        platform: args.platform.as_deref(),
        prune: args.prune,
        // What strategies the run takes does not change whether it records.
        records: super::records_inflight(
            workspace.root(),
            &[],
            args.persist_state_externally,
            cx.env,
        ),
    });
    plan_warnings.extend(found.warnings.iter().cloned());
    *retirable = found.retirable_json();
    found
}

/// Each platform's rules the run deploys, narrowed to `--platform`: a run
/// with nothing to deploy or retire ends here, skipped, or failed when
/// planning refused rules.
pub(super) fn deployment(
    args: &Args,
    reads: &Reads,
    selection: &plan::Selection,
    runs: &[StatusStrategy],
    retiring: bool,
) -> Result<IndexMap<String, Vec<String>>, Box<CommandResult>> {
    // The commits changed no rule file: say so, rather than blame a status.
    let unchanged = !reads.selecting
        && !args.all
        && reads.scope.files.is_empty()
        && reads.scope.nested.is_empty();
    let refused = !selection.refused.is_empty();
    let mut deployment = selection.platforms.clone();
    if let Some(platform) = &args.platform {
        match deployment.shift_remove(platform) {
            Some(uuids) => deployment = IndexMap::from([(platform.clone(), uuids)]),
            None if retiring => deployment = IndexMap::new(),
            None => {
                return Err(Box::new(nothing(
                    if unchanged {
                        opentide_compile::dry_run::NO_RULE_FILE_CHANGED
                    } else {
                        "No rules to deploy for this platform"
                    },
                    refused,
                    ("platform", Json::str(platform)),
                )));
            }
        }
    }
    if deployment.is_empty() && !retiring {
        // A run without --platform: the command writes the CI
        // annotation (`no_rules_warning`); with one, the platform's absence
        // returned above.
        return Err(Box::new(nothing(
            if unchanged {
                opentide_compile::dry_run::NO_RULE_FILE_CHANGED
            } else {
                opentide_compile::dry_run::NO_RULES_MATCHED
            },
            refused,
            ("strategies", names(runs)),
        )));
    }
    Ok(deployment)
}

/// `plan`: each platform's rules.
pub(super) fn plan_payload(deployment: &IndexMap<String, Vec<String>>) -> Json {
    Json::Object(
        deployment
            .iter()
            .map(|(platform, uuids)| {
                (
                    platform.clone(),
                    Json::Array(uuids.iter().map(Json::str).collect()),
                )
            })
            .collect(),
    )
}

/// A run that planned rules for platforms with no tenants ends here
/// ([`no_tenants`]).
pub(super) fn tenantless(
    args: &Args,
    owned: &opentide_compile::Owned,
    deployment: &IndexMap<String, Vec<String>>,
    refused: bool,
    plan_payload: &Json,
) -> Result<(), Box<CommandResult>> {
    let config = &owned.config;
    let tenantless: Vec<&String> = deployment
        .keys()
        .filter(|platform| plan::tenants(config, &PlatformKey::new(platform)).is_empty())
        .collect();
    if tenantless.is_empty() {
        return Ok(());
    }
    let path = |platform: &str| format!(".opentide/configurations/platforms/{platform}.toml");
    let detail: Vec<String> = tenantless
        .iter()
        .map(|platform| format!("{platform} has no tenants configured in {}", path(platform)))
        .collect();
    let advice: Vec<String> = tenantless
        .iter()
        .map(|platform| {
            format!(
                "add (or uncomment) a [[tenants]] entry in {}",
                path(platform)
            )
        })
        .collect();
    let missing = Json::Object(
        tenantless
            .iter()
            .map(|platform| ((*platform).clone(), Json::str(path(platform))))
            .collect(),
    );
    let detail = detail.join("; ");
    let skip = args.skip_unconfigured && tenantless.len() == deployment.len() && !refused;
    Err(Box::new(no_tenants(
        if skip {
            Tenantless::Skipped
        } else if refused {
            Tenantless::Refused
        } else {
            Tenantless::Failed
        },
        &detail,
        &advice.join("; "),
        missing,
        plan_payload.clone(),
    )))
}

/// Each platform's tenants and the rules each takes.
pub(super) type Targets = plan::Targets;

/// Each platform's tenants, resolved before anything is sent, and the
/// rules no tenant of a platform takes: (platform, uuid, reason). The
/// routing is the dry run's too (`plan::targets`, #2937).
pub(super) fn targets(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    deployment: &IndexMap<String, Vec<String>>,
) -> (Targets, plan::Unrouted) {
    for platform in deployment.keys() {
        let configured: Vec<Configured> = plan::tenants(&owned.config, &PlatformKey::new(platform))
            .iter()
            .map(|table| Configured {
                name: table.name.clone(),
                setup: table.setup.as_object().cloned().unwrap_or_default(),
            })
            .collect();
        log_unset(&configured, cx.env, "a deploy");
    }
    plan::targets(workspace, owned, deployment, &[], runs, args.wide)
}

/// *targets* narrowed to the tenants named in *only*, by name, and the
/// platforms left with none dropped: a run narrowed to tenants (a drift
/// fix's) sends to those alone. Every tenant when *only* is empty.
pub(super) fn only_tenants(targets: &mut Targets, only: &[String]) {
    if only.is_empty() {
        return;
    }
    for tenants in targets.values_mut() {
        tenants.retain(|tenant, _| only.contains(tenant));
    }
    targets.retain(|_, tenants| !tenants.is_empty());
}

/// How many tenants the run reaches: those it sends rules to and those it
/// only retires on.
pub(super) fn tenant_count(targets: &Targets, found: &super::deploy_retire::Found) -> usize {
    let mut reached: Vec<(&str, &str)> = targets
        .iter()
        .flat_map(|(platform, tenants)| {
            tenants
                .keys()
                .map(move |tenant| (platform.as_str(), tenant.as_str()))
        })
        .chain(
            found
                .retirements
                .iter()
                .map(|r| (r.platform.as_str(), r.tenant.as_str())),
        )
        .collect();
    reached.sort_unstable();
    reached.dedup();
    reached.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn targets() -> Targets {
        let rules = |uuids: &[&str]| uuids.iter().map(|uuid| (*uuid).to_owned()).collect();
        IndexMap::from([
            (
                "datadog".to_owned(),
                IndexMap::from([
                    ("eu".to_owned(), rules(&["a"])),
                    ("us".to_owned(), rules(&["a", "b"])),
                ]),
            ),
            (
                "sysdig".to_owned(),
                IndexMap::from([("eu3".to_owned(), rules(&["c"]))]),
            ),
        ])
    }

    #[test]
    fn a_run_narrowed_to_tenants_keeps_those_and_the_platforms_that_still_have_one() {
        let mut narrowed = targets();
        only_tenants(&mut narrowed, &["us".to_owned()]);
        assert_eq!(narrowed.keys().collect::<Vec<_>>(), ["datadog"]);
        let tenants = &narrowed["datadog"];
        assert_eq!(tenants.keys().collect::<Vec<_>>(), ["us"]);
        assert_eq!(tenants["us"], ["a", "b"], "its rules are kept whole");
    }

    #[test]
    fn a_run_narrowed_to_no_tenant_sends_to_every_one() {
        let mut all = targets();
        only_tenants(&mut all, &[]);
        assert_eq!(all, targets());
    }

    #[test]
    fn a_tenant_nobody_names_is_not_kept() {
        let mut none = targets();
        only_tenants(&mut none, &["nowhere".to_owned()]);
        assert!(none.is_empty());
    }
}

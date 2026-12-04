//! The routing phase of a run: the rules the plan selects, the rules whose
//! file is gone, the platforms narrowed to `--platform`, and each rule's
//! tenants; a run with nothing to send, or no tenant to send it to, ends
//! here.

use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::Json as CJson;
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
    if !args.uuids.is_empty() || !args.files.is_empty() {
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
    let selection = match selection {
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
    plan_warnings.extend(selection.warnings.iter().cloned());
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
pub(super) type Targets = IndexMap<String, IndexMap<String, Vec<String>>>;

/// Why a rule reaches no tenant: the status the routing read (its block
/// is read again for a rule that reaches none, so a run keeps no copy of
/// every rule's block), or the reason it could not read them.
enum Unread {
    /// The rule's status on the platform and its strategy.
    Block {
        status: String,
        strategy: StatusStrategy,
    },
    /// The index does not hold it, or its status maps to no strategy.
    Reason(String),
}

/// Each platform's tenants, resolved before anything is sent, and the
/// rules no tenant of a platform takes: (platform, uuid, reason).
pub(super) fn targets(
    args: &Args,
    cx: &Context<'_>,
    workspace: &Workspace,
    owned: &opentide_compile::Owned,
    runs: &[StatusStrategy],
    deployment: &IndexMap<String, Vec<String>>,
) -> (Targets, Vec<(String, String, String)>) {
    let config = &owned.config;
    let mut targets: Targets = IndexMap::new();
    let mut unrouted: Vec<(String, String, String)> = Vec::new();
    let index = workspace.index();
    for (platform, uuids) in deployment {
        let tables = plan::tenants(config, &PlatformKey::new(platform));
        let configured: Vec<Configured> = tables
            .iter()
            .map(|table| Configured {
                name: table.name.clone(),
                setup: table.setup.as_object().cloned().unwrap_or_default(),
            })
            .collect();
        log_unset(&configured, cx.env, "a deploy");
        let tenants: Vec<plan::Tenant> = tables.iter().map(plan::Tenant::from_config).collect();
        // How the routing reads each rule; a rule the index does not hold,
        // or whose status names no strategy, is read as reaching no tenant
        // and reported as not sent, never dropped (#2618).
        let unread = |reason: String| {
            let read = plan::RuleRead {
                listed: Vec::new(),
                strategy: None,
            };
            (read, Unread::Reason(reason))
        };
        // The rule's block on the platform; `None` when the index does not
        // hold the rule.
        let block_of = |uuid: &String| -> Option<CJson> {
            let rule = index.get("rule", uuid).and_then(|object| object.root())?;
            Some(
                CJson::from_node(rule)
                    .get("configurations")
                    .and_then(|configurations| configurations.get(platform))
                    .cloned()
                    .unwrap_or(CJson::Null),
            )
        };
        let read = |uuid: &String| -> (plan::RuleRead, Unread) {
            let Some(block) = block_of(uuid) else {
                return unread(plan::UNREAD_REASON.to_owned());
            };
            // The status as the plan read it (`select`): a number is its text.
            let status = block
                .get("status")
                .filter(|status| status.is_filled())
                .map(CJson::to_text)
                .unwrap_or_default();
            match owned.statuses.strategy(&status) {
                Ok(strategy) => {
                    let read = plan::RuleRead {
                        listed: plan::listed_tenants(&block),
                        strategy: Some(strategy),
                    };
                    let why = Unread::Block { status, strategy };
                    (read, why)
                }
                Err(error) => unread(format!("not sent: {error}")),
            }
        };
        let (reads, why): (Vec<plan::RuleRead>, Vec<Unread>) = uuids.iter().map(read).unzip();
        // Proved (#2618): each rule goes to exactly the tenants it reaches,
        // each once, or is listed in `unrouted`, in order.
        let routes = plan::route(&tenants, &reads, runs, args.wide);
        let mut per_tenant: IndexMap<String, Vec<String>> = IndexMap::new();
        for (uuid, reached) in uuids.iter().zip(&routes.reached) {
            for tenant in reached.iter().filter_map(|&at| tenants.get(at)) {
                per_tenant
                    .entry(tenant.name.clone())
                    .or_default()
                    .push(opentide_compile::rule::canonical_uuid(uuid));
            }
        }
        // `route` proves each index in `unrouted` is a rule's.
        let listed = routes
            .unrouted
            .iter()
            .filter_map(|&at| Some((uuids.get(at)?, why.get(at)?)));
        for (uuid, unread) in listed {
            let reason = match unread {
                Unread::Reason(reason) => reason.clone(),
                Unread::Block { status, strategy } => {
                    let block = block_of(uuid).unwrap_or(CJson::Null);
                    plan::unrouted_reason(
                        platform, &tenants, &block, status, *strategy, runs, args.wide,
                    )
                }
            };
            unrouted.push((
                platform.clone(),
                opentide_compile::rule::canonical_uuid(uuid),
                reason,
            ));
        }
        targets.insert(platform.clone(), per_tenant);
    }
    (targets, unrouted)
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

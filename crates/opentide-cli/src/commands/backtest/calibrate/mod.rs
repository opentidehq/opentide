//! `opentide backtest --calibrate` (`specs/backtest.md`, Calibration): for a
//! rule that is deployed and unchanged across a window, the platform's alert
//! store holds the true count. The command backtests that deployed version
//! over the window, counts the real alerts over the same window, and
//! reports per platform and fidelity how far apart they are.
//!
//! **A report, never a gate.** It exits 0 when it was produced and 2 for a
//! usage or configuration error; a poor calibration is never exit 1, and no
//! level is changed.
//!
//! | Module | Holds |
//! |---|---|
//! | [`history`] | which rules were deployed unchanged and enabled throughout, by git history |
//! | [`stats`] | the error, the median and p90, the ratio, the furthest |
//! | [`report`] | the JSON, the table and the Markdown |
//!
//! Selection: every rule file (or the `--file` and `--uuid` named) is read
//! at the version **in force at the window's start** on the history of the
//! checked-out branch (run it on the default branch), and only those that no
//! commit changed during the window are kept ([`history::verdict`]); for a
//! platform that keeps deployment state, a shard that changed during the
//! window is a redeploy and excludes the rule as well. A rule is **enabled
//! throughout** when its block's status maps to `RELEASE` or `UNIVERSAL`
//! (a version that did not change had one status all along). The tenants are
//! the ones a deploy of that version reaches (`--as-deployed` routing).
//!
//! **Counting**: the backtest is the gate's own (`measure`, so the same cache
//! key and the same plan, and a calibration reuses a gate run's
//! measurements); the real count is `AlertStore::count` for the rule's id on
//! the tenant (the vendor id of its deployment state, or its UUID), over the
//! measurement's effective window. A platform with no alert store is
//! `unsupported`, a store that cannot be read `unreachable`, a rule whose
//! history a shallow clone cuts short `history_unavailable`.

use opentide_compile::backtest::{BacktestResult, RuleRef, Status as GateStatus, Window};
use opentide_compile::git::{self, FileHistory};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, dry_run};
use opentide_connectors::connector::{BoxFuture, TenantContext, TimeWindow};
use opentide_schema::configuration::backtest::BacktestConfig;
use opentide_schema::platforms::{Fidelity, PlatformId};
use opentide_workspace::{FileSystem as _, OsFs, Workspace};
use std::collections::BTreeMap;

use super::route::{Disposition, Entry};
use super::select::{self, Candidate, Change, Selected};
use super::{Args, COMMAND, Context, Request, cache, measure, route};
use crate::commands::Report;
use crate::commands::result::ExitCode;
use crate::envelope::Failure;

pub mod history;
pub mod report;
pub mod stats;

/// The deployment state's folder, relative to the workspace.
const STATES: &str = ".opentide/states/deployment";

/// Why a rule (or a rule on a tenant) is left out of the comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reason {
    /// The deployed version changed during the window.
    Changed,
    /// The rule was not deployed at the window's start (added after it,
    /// deleted, or never deployed to the tenant).
    NotDeployed,
    /// The version in force was not enabled: its status does not deploy from
    /// the default branch (`RELEASE`, `UNIVERSAL`).
    NotEnabled,
    /// The history is not there: a shallow clone, or a checkout with no commit.
    HistoryUnavailable,
    /// The version in force is not a rule opentide can read.
    VersionUnreadable,
}

impl Reason {
    /// Its name in the report.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Changed => "changed",
            Self::NotDeployed => "not_deployed",
            Self::NotEnabled => "not_enabled",
            Self::HistoryUnavailable => "history_unavailable",
            Self::VersionUnreadable => "version_unreadable",
        }
    }
}

/// A rule, or a rule on a tenant, that was not compared, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Excluded {
    /// The rule.
    pub rule: RuleRef,
    /// The platform, when the reason is about a block on a tenant.
    pub platform: Option<PlatformId>,
    /// The tenant, likewise.
    pub tenant: Option<String>,
    /// Why.
    pub reason: Reason,
}

/// What became of a rule on a tenant that was measured.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Both counts exist: the rule is in the statistics.
    Calibrated,
    /// The platform has no alert store, or no backtest of the rule.
    Unsupported,
    /// The tenant or its alert store could not be read.
    Unreachable,
    /// The backtest is a lower bound or partial: not comparable.
    Incomplete,
    /// The window held no data for the rule.
    NoData,
}

impl Outcome {
    /// Its name in the report.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Calibrated => "calibrated",
            Self::Unsupported => "unsupported",
            Self::Unreachable => "unreachable",
            Self::Incomplete => "incomplete",
            Self::NoData => "no_data",
        }
    }
}

/// One rule on one tenant, compared or not.
#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    /// The rule.
    pub rule: RuleRef,
    /// The platform.
    pub platform: PlatformId,
    /// The tenant.
    pub tenant: String,
    /// What became of it.
    pub outcome: Outcome,
    /// How the backtest was obtained.
    pub fidelity: Option<Fidelity>,
    /// The alerts the backtest counted.
    pub backtest: Option<u64>,
    /// The alerts the platform really raised.
    pub real: Option<u64>,
    /// Why not, as a fixed word (never the vendor's text).
    pub cause: Option<String>,
}

/// The whole calibration.
#[derive(Clone, Debug, PartialEq)]
pub struct Calibration {
    /// The window.
    pub window: Window,
    /// Each rule on each tenant that was measured.
    pub rows: Vec<Row>,
    /// What was left out.
    pub excluded: Vec<Excluded>,
}

impl Calibration {
    /// The statistics per platform and fidelity, in that order.
    pub fn groups(&self) -> Vec<((PlatformId, Fidelity), stats::Summary)> {
        let mut groups: BTreeMap<(PlatformId, Fidelity), Vec<stats::Compared>> = BTreeMap::new();
        for row in &self.rows {
            if let (Outcome::Calibrated, Some(fidelity), Some(backtest), Some(real)) =
                (row.outcome, row.fidelity, row.backtest, row.real)
            {
                groups
                    .entry((row.platform, fidelity))
                    .or_default()
                    .push(stats::Compared {
                        key: (row.rule.uuid.clone(), row.tenant.clone()),
                        backtest,
                        real,
                    });
            }
        }
        groups
            .into_iter()
            .filter_map(|(key, rules)| Some((key, stats::summarise(&rules)?)))
            .collect()
    }
}

/// The rules of `selected` whose version in force at the start ran through the
/// window, as candidates holding that version, and what was left out.
fn versions(
    selected: &Selected,
    folder: &str,
    workspace: &Workspace,
    window: &Window,
    cx: &Context<'_>,
) -> Result<(Vec<Candidate>, Vec<Excluded>), Box<Report>> {
    let (from, to) = (window.from.as_second(), window.to.as_second());
    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let root = opentide_workspace::OsFs.resolve(workspace.root());
    let histories = git::folder_history(&root, &lookup, folder, from)
        .map_err(|error| select::refused_by_git(&error, "--calibrate"))?;
    let mut kept = Vec::new();
    let mut excluded = Vec::new();
    for candidate in &selected.rules {
        let Some(rule) = candidate.rule() else {
            continue;
        };
        let reference = RuleRef {
            uuid: rule.uuid.clone(),
            name: rule.name.clone(),
            path: candidate.path.clone(),
        };
        let skip = |reason: Reason| Excluded {
            rule: reference.clone(),
            platform: None,
            tenant: None,
            reason,
        };
        let Some(histories) = &histories else {
            excluded.push(skip(Reason::HistoryUnavailable));
            continue;
        };
        let name = std::path::Path::new(&candidate.path)
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        // A file the branch does not hold (new, uncommitted) was not deployed.
        let empty = FileHistory {
            revisions: Vec::new(),
            complete: true,
        };
        let found = histories.get(&name).unwrap_or(&empty);
        match history::verdict(found, from, to) {
            history::Verdict::Changed => excluded.push(skip(Reason::Changed)),
            history::Verdict::NotDeployed => excluded.push(skip(Reason::NotDeployed)),
            history::Verdict::Unavailable => excluded.push(skip(Reason::HistoryUnavailable)),
            history::Verdict::Unchanged(revision) => {
                let text = revision
                    .content
                    .as_deref()
                    .map(String::from_utf8_lossy)
                    .unwrap_or_default();
                match select::parse_rule(text.trim_start_matches('\u{feff}'), &candidate.path) {
                    Some(version) => kept.push(Candidate {
                        path: candidate.path.clone(),
                        change: Change::Present,
                        head: Some(version),
                        base: None,
                    }),
                    None => excluded.push(skip(Reason::VersionUnreadable)),
                }
            }
        }
    }
    Ok((kept, excluded))
}

/// What decides whether a rule's block on a tenant is compared.
struct Block<'a> {
    /// Its status deploys from the default branch and a backtest reads it.
    enabled: bool,
    /// The platform keeps deployment state (a shard per rule).
    stores_ids: bool,
    /// The rule's shard history, when the branch holds one.
    shard: Option<&'a FileHistory>,
    /// The platform's alert store has an id to ask for.
    deployed: bool,
}

/// Why the block is left out of the window `[from, to)`, or `None` when it is
/// compared: it is not enabled; deployment state changed during the window (a
/// redeploy: the vendor id or the version may have changed); or there is no
/// id to ask the store for (never deployed there).
fn left_out_of(block: &Block<'_>, from: i64, to: i64) -> Option<Reason> {
    if !block.enabled {
        Some(Reason::NotEnabled)
    } else if block.stores_ids
        && block
            .shard
            .is_some_and(|shard| history::changed_in(shard, from, to))
    {
        Some(Reason::Changed)
    } else if !block.deployed {
        Some(Reason::NotDeployed)
    } else {
        None
    }
}

/// The id the platform's alert store knows the rule by on a tenant: the vendor
/// id deployment state records for a platform that keeps one, the rule's UUID
/// otherwise. `None` when state records none (the rule was never deployed
/// there).
fn remote_id(
    root: &std::path::Path,
    uuid: &str,
    platform: PlatformId,
    tenant: &str,
) -> Option<String> {
    if opentide_workspace::state::stores_ids(platform.as_str()) {
        opentide_compile::plan::state_id(&OsFs, root, uuid, platform.as_str(), tenant)
    } else {
        Some(uuid.to_owned())
    }
}

/// What a measured entry is, as a row without the counts.
fn row_of(entry: &Entry, result: &BacktestResult, outcome: Outcome, cause: Option<&str>) -> Row {
    Row {
        rule: entry.rule.clone(),
        platform: entry.platform,
        tenant: entry.tenant.clone(),
        outcome,
        fidelity: result.measurement.fidelity,
        backtest: None,
        real: None,
        cause: cause.map(str::to_owned),
    }
}

/// The alerts the platform really raised for each measured entry of one
/// tenant, one after the other (the store's own limits are the tenant's).
async fn count_tenant(
    shared: &measure::Shared<'_>,
    root: &std::path::Path,
    mine: Vec<(&Entry, &BacktestResult)>,
) -> Vec<(String, String, Row)> {
    let Some((first, _)) = mine.first() else {
        return Vec::new();
    };
    let (platform, name) = (first.platform, first.tenant.clone());
    let connection = measure::connect(shared, platform, &name);
    let store = shared
        .registry
        .get(platform.as_str())
        .and_then(|found| found.alert_store());
    let mut rows = Vec::new();
    for (entry, result) in mine {
        let key = (entry.rule.uuid.clone(), entry.tenant.clone());
        let status = result.status;
        let row = match status {
            GateStatus::Unsupported => {
                row_of(entry, result, Outcome::Unsupported, result.cause.as_deref())
            }
            GateStatus::Unreachable => {
                row_of(entry, result, Outcome::Unreachable, result.cause.as_deref())
            }
            GateStatus::NoData => row_of(entry, result, Outcome::NoData, None),
            GateStatus::Incomplete | GateStatus::Skipped => {
                row_of(entry, result, Outcome::Incomplete, None)
            }
            _ if result.measurement.fidelity.is_none() => {
                row_of(entry, result, Outcome::Incomplete, None)
            }
            _ => match (store, &connection) {
                (None, _) => row_of(entry, result, Outcome::Unsupported, Some("no_alert_store")),
                (Some(_), Err(cause)) => {
                    row_of(entry, result, Outcome::Unreachable, Some(cause.as_str()))
                }
                (Some(store), Ok(connection)) => {
                    compared(shared, root, store, connection, entry, result).await
                }
            },
        };
        rows.push((key.0, key.1, row));
    }
    rows
}

/// One rule's alerts counted in the store, over the measurement's window.
async fn compared(
    shared: &measure::Shared<'_>,
    root: &std::path::Path,
    store: &dyn opentide_connectors::backtest::AlertStore,
    connection: &measure::Connection,
    entry: &Entry,
    result: &BacktestResult,
) -> Row {
    let Some(id) = remote_id(root, &entry.rule.uuid, entry.platform, &entry.tenant) else {
        return row_of(
            entry,
            result,
            Outcome::Unsupported,
            Some(Reason::NotDeployed.name()),
        );
    };
    let cx = TenantContext {
        tenant: &connection.tenant,
        http: &connection.http,
        cancel: shared.cancel,
    };
    let window = TimeWindow {
        start: result.measurement.window.from,
        end: result.measurement.window.to,
    };
    match store.count(cx, &id, &window).await {
        Ok(real) => Row {
            outcome: Outcome::Calibrated,
            backtest: Some(result.measurement.alerts),
            real: Some(real),
            ..row_of(entry, result, Outcome::Calibrated, None)
        },
        Err(_) => row_of(
            entry,
            result,
            Outcome::Unreachable,
            Some("alert_store_unreachable"),
        ),
    }
}

/// The calibration of `selected`.
///
/// # Errors
///
/// The report of a run that cannot be made (git cannot be read, Ctrl-C).
#[expect(
    clippy::too_many_arguments,
    reason = "what one run reads, each part once, as the measuring run's"
)]
pub fn run(
    args: &Args,
    request: &Request,
    window: &Window,
    config: &BacktestConfig,
    workspace: &Workspace,
    owned: &Owned,
    selected: &Selected,
    registry: &opentide_connectors::Registry,
    cx: &Context<'_>,
) -> Result<Report, Box<Report>> {
    let (_, folder) = dry_run::rules_folder(workspace);
    let (candidates, mut excluded) = versions(selected, &folder, workspace, window, cx)?;
    let versions = Selected {
        rules: candidates,
        ..Selected::default()
    };
    let mut deployed = args.clone();
    deployed.as_deployed = true;
    let routed = route::route(&deployed, workspace, owned, &versions.rules);
    let root = opentide_workspace::OsFs.resolve(workspace.root());
    let lookup = |name: &str| cx.env.get(name).map(str::to_owned);
    let (from, to) = (window.from.as_second(), window.to.as_second());
    let shards = git::folder_history(&root, &lookup, STATES, from)
        .map_err(|error| select::refused_by_git(&error, "--calibrate"))?
        .unwrap_or_default();
    let mut entries: Vec<Entry> = Vec::new();
    for entry in routed.entries {
        let skip = |reason: Reason| Excluded {
            rule: entry.rule.clone(),
            platform: Some(entry.platform),
            tenant: Some(entry.tenant.clone()),
            reason,
        };
        let facts = Block {
            enabled: matches!(
                entry.strategy,
                StatusStrategy::Release | StatusStrategy::Universal
            ) && matches!(entry.disposition, Disposition::Measure(_)),
            stores_ids: opentide_workspace::state::stores_ids(entry.platform.as_str()),
            shard: shards.get(&format!("{}.json", entry.rule.uuid.to_lowercase())),
            deployed: remote_id(&root, &entry.rule.uuid, entry.platform, &entry.tenant).is_some(),
        };
        match left_out_of(&facts, from, to) {
            Some(reason) => excluded.push(skip(reason)),
            None => entries.push(entry),
        }
    }
    let rows = measured(
        args, request, window, config, workspace, owned, &versions, &entries, registry, cx, &root,
    )?;
    excluded.sort_by(|a, b| {
        (&a.rule.uuid, a.platform, &a.tenant, a.reason).cmp(&(
            &b.rule.uuid,
            b.platform,
            &b.tenant,
            b.reason,
        ))
    });
    let calibration = Calibration {
        window: *window,
        rows,
        excluded,
    };
    Ok(report::report(args, request, &calibration, cx))
}

/// `entries` backtested and their alerts counted.
#[expect(
    clippy::too_many_arguments,
    reason = "what one run reads, each part once, as the measuring run's"
)]
fn measured(
    args: &Args,
    request: &Request,
    window: &Window,
    config: &BacktestConfig,
    workspace: &Workspace,
    owned: &Owned,
    versions: &Selected,
    entries: &[Entry],
    registry: &opentide_connectors::Registry,
    cx: &Context<'_>,
    root: &std::path::Path,
) -> Result<Vec<Row>, Box<Report>> {
    use opentide_compile::backtest::budget::resolve;
    let today = jiff::tz::Offset::UTC.to_datetime(cx.now).date();
    let mut budgets = Vec::new();
    for entry in entries {
        let facts = versions
            .rules
            .get(entry.candidate)
            .and_then(Candidate::rule)
            .map(|rule| measure::facts(entry, rule))
            .ok_or_else(|| Box::new(Report::error(COMMAND, "a selected rule has no document")))?;
        budgets.push(resolve(config, &facts, today));
    }
    let environment = opentide_connectors::Environment::from_pairs(cx.env.iter());
    let store = cache::DirCache::of(workspace.root());
    let cancel = tokio_util::sync::CancellationToken::new();
    let shared = measure::Shared {
        args,
        request,
        window,
        config,
        owned,
        workspace,
        registry,
        environment: &environment,
        cache: &store,
        selected: versions,
        proxy: cx.proxy,
        now: cx.now,
        deadline: Some(std::time::Instant::now() + config.backtest.timeout),
        cancel: &cancel,
    };
    let work = async {
        let results = measure::all(&shared, entries, &budgets).await;
        let mut tenants: Vec<(PlatformId, &str)> = Vec::new();
        for entry in entries {
            if !tenants.contains(&(entry.platform, entry.tenant.as_str())) {
                tenants.push((entry.platform, entry.tenant.as_str()));
            }
        }
        let runs: Vec<BoxFuture<'_, Vec<(String, String, Row)>>> = tenants
            .iter()
            .map(|(platform, tenant)| {
                let mine: Vec<(&Entry, &BacktestResult)> = entries
                    .iter()
                    .zip(&results)
                    .filter(|(entry, _)| entry.platform == *platform && entry.tenant == *tenant)
                    .collect();
                Box::pin(count_tenant(&shared, root, mine)) as _
            })
            .collect();
        Ok::<_, opentide_connectors::ConnectorError>(
            opentide_connectors::runtime::all(runs)
                .await
                .into_iter()
                .flatten()
                .collect::<Vec<_>>(),
        )
    };
    let ran = opentide_connectors::runtime::block_on(super::super::interrupt::watched(
        work,
        &cancel,
        cx.interrupted,
    ));
    let interrupted = || {
        Box::new(Report::failed(
            COMMAND,
            ExitCode::Usage,
            Failure::new("interrupted", "interrupted"),
        ))
    };
    if (cx.interrupted)() {
        return Err(interrupted());
    }
    let mut rows: Vec<(String, String, Row)> = match ran {
        Ok(Ok(rows)) => rows,
        Ok(Err(_)) => return Err(interrupted()),
        Err(error) => return Err(Box::new(Report::error(COMMAND, error.to_string()))),
    };
    rows.sort_by(|a, b| (&a.2.platform, &a.0, &a.1).cmp(&(&b.2.platform, &b.0, &b.1)));
    Ok(rows.into_iter().map(|(_, _, row)| row).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_compile::git::Revision;

    const FROM: i64 = 1_000_000;
    const TO: i64 = 2_000_000;

    fn shard(seconds: i64) -> FileHistory {
        FileHistory {
            revisions: vec![Revision {
                commit: "c".into(),
                seconds,
                content: Some(b"{}".to_vec()),
            }],
            complete: true,
        }
    }

    fn block(shard: Option<&FileHistory>) -> Block<'_> {
        Block {
            enabled: true,
            stores_ids: true,
            shard,
            deployed: true,
        }
    }

    /// Enabled, deployed, state unchanged: compared.
    #[test]
    fn an_enabled_deployed_block_with_quiet_state_is_compared() {
        assert_eq!(left_out_of(&block(None), FROM, TO), None);
        let before = shard(FROM);
        assert_eq!(left_out_of(&block(Some(&before)), FROM, TO), None);
        let after = shard(TO);
        assert_eq!(left_out_of(&block(Some(&after)), FROM, TO), None);
    }

    /// A shard that changed during the window is a redeploy: `changed`, for
    /// a platform that keeps state, and only for one.
    #[test]
    fn a_shard_changed_in_the_window_is_a_redeploy() {
        let inside = shard(FROM + 1);
        assert_eq!(
            left_out_of(&block(Some(&inside)), FROM, TO),
            Some(Reason::Changed)
        );
        let last = shard(TO - 1);
        assert_eq!(
            left_out_of(&block(Some(&last)), FROM, TO),
            Some(Reason::Changed)
        );
        // A platform that stores no ids has no shard to read.
        let mut other = block(Some(&inside));
        other.stores_ids = false;
        assert_eq!(left_out_of(&other, FROM, TO), None);
    }

    /// Each other reason on its own, and the order they are told in.
    #[test]
    fn not_enabled_and_not_deployed_are_told_apart() {
        let mut not_enabled = block(None);
        not_enabled.enabled = false;
        assert_eq!(
            left_out_of(&not_enabled, FROM, TO),
            Some(Reason::NotEnabled)
        );
        let mut not_deployed = block(None);
        not_deployed.deployed = false;
        assert_eq!(
            left_out_of(&not_deployed, FROM, TO),
            Some(Reason::NotDeployed)
        );
        // Not enabled wins over a changed shard; a changed shard over no id.
        let inside = shard(FROM + 1);
        let mut both = block(Some(&inside));
        both.enabled = false;
        assert_eq!(left_out_of(&both, FROM, TO), Some(Reason::NotEnabled));
        let mut changed_and_undeployed = block(Some(&inside));
        changed_and_undeployed.deployed = false;
        assert_eq!(
            left_out_of(&changed_and_undeployed, FROM, TO),
            Some(Reason::Changed)
        );
    }

    /// A stored vendor id is the store's id for a platform that keeps state, the
    /// rule's UUID for one that does not, and none when state has no binding.
    #[test]
    fn the_store_is_asked_for_the_vendor_id_or_the_uuid() {
        let dir = tempfile::tempdir().unwrap();
        let uuid = "00000000-0000-4000-8047-000000000001";
        // Sentinel keeps no state: the UUID, whatever the folder holds.
        assert_eq!(
            remote_id(dir.path(), uuid, PlatformId::Sentinel, "prod").as_deref(),
            Some(uuid)
        );
        // CrowdStrike keeps state: none until a shard names the rule.
        assert_eq!(
            remote_id(dir.path(), uuid, PlatformId::Crowdstrike, "prod"),
            None
        );
        let states = dir.path().join(STATES);
        std::fs::create_dir_all(&states).unwrap();
        std::fs::write(
            states.join(format!("{uuid}.json")),
            format!(
                "{{\n  \"schema\": \"deployment.state::1.0\",\n  \"object_uuid\": \"{uuid}\",\n  \"platforms\": {{\"crowdstrike\": {{\"prod\": \"cs-1234\"}}}}\n}}\n"
            ),
        )
        .unwrap();
        assert_eq!(
            remote_id(dir.path(), uuid, PlatformId::Crowdstrike, "prod").as_deref(),
            Some("cs-1234")
        );
        assert_eq!(
            remote_id(dir.path(), uuid, PlatformId::Crowdstrike, "other"),
            None
        );
    }
}

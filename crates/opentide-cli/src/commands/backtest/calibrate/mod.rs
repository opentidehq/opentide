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
//! history a shallow clone cuts short `history_unavailable`, and a rule whose
//! alerts the store shows were closed in bulk (`Closures::bulk_closed`) is
//! `excluded` as `closed_in_bulk`: a store that cannot show it counts the rule.

use opentide_compile::backtest::{BacktestResult, RuleRef, Status as GateStatus, Window};
use opentide_compile::git::{self, FileHistory};
use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, dry_run};
use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{BoxFuture, TenantContext, TimeWindow};
use opentide_schema::configuration::backtest::BacktestConfig;
use opentide_schema::platforms::{Fidelity, PlatformId};
use opentide_workspace::{FileSystem as _, Workspace};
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
    /// The platform's store shows that the rule's alerts were closed in bulk
    /// ([`opentide_connectors::backtest::Closures::bulk_closed`]), so its real count is not what the engine
    /// raised for a person to triage.
    ClosedInBulk,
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
            Self::ClosedInBulk => "closed_in_bulk",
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

/// The ids the alert store is asked for, by rule, platform and tenant.
type Ids = std::collections::BTreeMap<(String, PlatformId, String), String>;

/// The id the deployment state shard `content` records for `platform` and
/// `tenant`, when it records one.
fn id_in(content: &[u8], uuid: &str, platform: PlatformId, tenant: &str) -> Option<String> {
    // A shard is named by the canonical (lower-case) UUID, as deploy names it.
    let canonical = opentide_workspace::state::shard::canonical_uuid(uuid).ok()?;
    let files = opentide_workspace::MemoryFs::new();
    let path = std::path::Path::new("/s")
        .join(STATES)
        .join(format!("{canonical}.json"));
    files.write(&path, content);
    opentide_workspace::state::shard::Shard::from_file(&files, &path, Some(&canonical))
        .ok()?
        .get(platform.as_str(), tenant)
        .filter(|id| !id.is_empty())
        .map(str::to_owned)
}

/// The name of a rule's shard in the state folder: its canonical UUID, as
/// deploy writes it, whatever case `metadata.uuid` is spelled in.
fn shard_file(uuid: &str) -> String {
    let canonical = opentide_workspace::state::shard::canonical_uuid(uuid)
        .unwrap_or_else(|_| uuid.to_lowercase());
    format!("{canonical}.json")
}

/// [`store_id`] for the rule's own shard among `shards` (the state folder's
/// histories by file name).
fn id_for(
    shards: &std::collections::BTreeMap<String, FileHistory>,
    stores_ids: bool,
    who: (&str, PlatformId, &str),
    window: (i64, i64),
) -> Result<String, Reason> {
    store_id(shards.get(&shard_file(who.0)), stores_ids, who, window)
}

/// The id the platform's alert store knows the rule by on a tenant over the
/// window `[from, to)`, or why the block is left out.
///
/// A platform that keeps deployment state is read from the shard's history,
/// as the rule file is: a shard that changed in the window is a redeploy
/// (`changed`), one created after its start (or not holding the tenant when it
/// started) was not deployed, a shallow clone that ends before the revision in
/// force is `history_unavailable`, and the id is the one the revision in force
/// at the start holds, never today's. Any other platform is asked for the
/// rule's UUID.
fn store_id(
    shard: Option<&FileHistory>,
    stores_ids: bool,
    (uuid, platform, tenant): (&str, PlatformId, &str),
    (from, to): (i64, i64),
) -> Result<String, Reason> {
    if !stores_ids {
        return Ok(uuid.to_owned());
    }
    let none = FileHistory {
        revisions: Vec::new(),
        complete: true,
    };
    match history::verdict(shard.unwrap_or(&none), from, to) {
        history::Verdict::Changed => Err(Reason::Changed),
        history::Verdict::NotDeployed => Err(Reason::NotDeployed),
        history::Verdict::Unavailable => Err(Reason::HistoryUnavailable),
        history::Verdict::Unchanged(revision) => revision
            .content
            .as_deref()
            .and_then(|content| id_in(content, uuid, platform, tenant))
            .ok_or(Reason::NotDeployed),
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

/// A row for an entry that was never measured: its platform has no alert
/// store, so nothing was sent for it.
fn unmeasured(entry: &Entry, outcome: Outcome, cause: &str) -> Row {
    Row {
        rule: entry.rule.clone(),
        platform: entry.platform,
        tenant: entry.tenant.clone(),
        outcome,
        fidelity: None,
        backtest: None,
        real: None,
        cause: Some(cause.to_owned()),
    }
}

/// What became of a measured entry: a row of the report, or left out because
/// the store shows its alerts were closed in bulk.
enum Counted {
    Row(Row),
    Excluded(Excluded),
}

/// The alerts the platform really raised for each measured entry of one
/// tenant, one after the other (the store's own limits are the tenant's).
async fn count_tenant(
    shared: &measure::Shared<'_>,
    ids: &Ids,
    mine: Vec<(&Entry, &BacktestResult)>,
) -> Vec<(String, String, Counted)> {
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
            GateStatus::Unsupported => Counted::Row(row_of(
                entry,
                result,
                Outcome::Unsupported,
                result.cause.as_deref(),
            )),
            GateStatus::Unreachable => Counted::Row(row_of(
                entry,
                result,
                Outcome::Unreachable,
                result.cause.as_deref(),
            )),
            GateStatus::NoData => Counted::Row(row_of(entry, result, Outcome::NoData, None)),
            GateStatus::Incomplete | GateStatus::Skipped => {
                Counted::Row(row_of(entry, result, Outcome::Incomplete, None))
            }
            _ if result.measurement.fidelity.is_none() => {
                Counted::Row(row_of(entry, result, Outcome::Incomplete, None))
            }
            _ => match (store, &connection) {
                (None, _) => Counted::Row(row_of(
                    entry,
                    result,
                    Outcome::Unsupported,
                    Some("no_alert_store"),
                )),
                (Some(_), Err(cause)) => Counted::Row(row_of(
                    entry,
                    result,
                    Outcome::Unreachable,
                    Some(cause.as_str()),
                )),
                (Some(store), Ok(connection)) => {
                    compared(shared, ids, store, connection, entry, result).await
                }
            },
        };
        rows.push((key.0, key.1, row));
    }
    rows
}

/// One rule's alerts counted in the store, over the measurement's window, and
/// left out when the store shows they were closed in bulk.
async fn compared(
    shared: &measure::Shared<'_>,
    ids: &Ids,
    store: &dyn opentide_connectors::backtest::AlertStore,
    connection: &measure::Connection,
    entry: &Entry,
    result: &BacktestResult,
) -> Counted {
    let key = (
        entry.rule.uuid.clone(),
        entry.platform,
        entry.tenant.clone(),
    );
    let Some(id) = ids.get(&key) else {
        return Counted::Row(row_of(
            entry,
            result,
            Outcome::Unsupported,
            Some(Reason::NotDeployed.name()),
        ));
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
    let counted = match store.count(cx, id, &window).await {
        Ok(real) => real,
        Err(error) => return Counted::Row(failed(&error, entry, result)),
    };
    match store.closures(cx, id, &window).await {
        Ok(Some(closures)) if closures.bulk_closed() => Counted::Excluded(Excluded {
            rule: entry.rule.clone(),
            platform: Some(entry.platform),
            tenant: Some(entry.tenant.clone()),
            reason: Reason::ClosedInBulk,
        }),
        // A store that cannot show how its alerts were closed counts the rule.
        Ok(_) => Counted::Row(Row {
            outcome: Outcome::Calibrated,
            backtest: Some(result.measurement.alerts),
            real: Some(counted),
            ..row_of(entry, result, Outcome::Calibrated, None)
        }),
        Err(error) => Counted::Row(failed(&error, entry, result)),
    }
}

/// The row of an entry whose alert store failed with `error`.
fn failed(error: &ConnectorError, entry: &Entry, result: &BacktestResult) -> Row {
    match error {
        // A credential that may not read the store, or a tenant without one, is no
        // store to count in: a fact about the setup, not a failure to reach it.
        ConnectorError::Forbidden { .. } | ConnectorError::Unsupported { .. } => {
            row_of(entry, result, Outcome::Unsupported, Some("no_alert_store"))
        }
        _ => row_of(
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
    let mut ids = Ids::new();
    let mut rows: Vec<Row> = Vec::new();
    for entry in routed.entries {
        let skip = |reason: Reason| Excluded {
            rule: entry.rule.clone(),
            platform: Some(entry.platform),
            tenant: Some(entry.tenant.clone()),
            reason,
        };
        let enabled = matches!(
            entry.strategy,
            StatusStrategy::Release | StatusStrategy::Universal
        ) && matches!(entry.disposition, Disposition::Measure(_));
        if !enabled {
            excluded.push(skip(Reason::NotEnabled));
            continue;
        }
        let id = id_for(
            &shards,
            opentide_workspace::state::stores_ids(entry.platform.as_str()),
            (&entry.rule.uuid, entry.platform, &entry.tenant),
            (from, to),
        );
        match id {
            Err(reason) => excluded.push(skip(reason)),
            // No alert store: nothing to compare with, so nothing is measured
            // (the backtest's queries are the tenant's capacity).
            Ok(_)
                if registry
                    .get(entry.platform.as_str())
                    .and_then(|found| found.alert_store())
                    .is_none() =>
            {
                rows.push(unmeasured(&entry, Outcome::Unsupported, "no_alert_store"));
            }
            Ok(id) => {
                ids.insert(
                    (
                        entry.rule.uuid.clone(),
                        entry.platform,
                        entry.tenant.clone(),
                    ),
                    id,
                );
                entries.push(entry);
            }
        }
    }
    let (counted, closed) = measured(
        args, request, window, config, workspace, owned, &versions, &entries, registry, cx, &ids,
    )?;
    rows.extend(counted);
    excluded.extend(closed);
    rows.sort_by(|a, b| {
        (a.platform, &a.rule.uuid, &a.tenant).cmp(&(b.platform, &b.rule.uuid, &b.tenant))
    });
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
    ids: &Ids,
) -> Result<(Vec<Row>, Vec<Excluded>), Box<Report>> {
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
        let runs: Vec<BoxFuture<'_, Vec<(String, String, Counted)>>> = tenants
            .iter()
            .map(|(platform, tenant)| {
                let mine: Vec<(&Entry, &BacktestResult)> = entries
                    .iter()
                    .zip(&results)
                    .filter(|(entry, _)| entry.platform == *platform && entry.tenant == *tenant)
                    .collect();
                Box::pin(count_tenant(&shared, ids, mine)) as _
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
    let all: Vec<(String, String, Counted)> = match ran {
        Ok(Ok(rows)) => rows,
        Ok(Err(_)) => return Err(interrupted()),
        Err(error) => return Err(Box::new(Report::error(COMMAND, error.to_string()))),
    };
    let (mut rows, mut closed) = (Vec::new(), Vec::new());
    for (uuid, tenant, counted) in all {
        match counted {
            Counted::Row(row) => rows.push((uuid, tenant, row)),
            Counted::Excluded(left) => closed.push(left),
        }
    }
    rows.sort_by(|a, b| (&a.2.platform, &a.0, &a.1).cmp(&(&b.2.platform, &b.0, &b.1)));
    Ok((rows.into_iter().map(|(_, _, row)| row).collect(), closed))
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_compile::git::Revision;

    const FROM: i64 = 1_000_000;
    const TO: i64 = 2_000_000;

    fn shard(seconds: i64, id: &str) -> FileHistory {
        FileHistory {
            revisions: vec![Revision {
                commit: "c".into(),
                seconds,
                content: Some(shard_text(id)),
            }],
            complete: true,
        }
    }

    const UUID: &str = "00000000-0000-4000-8047-000000000001";

    fn shard_text(id: &str) -> Vec<u8> {
        format!(
            "{{\n  \"schema\": \"deployment.state::1.0\",\n  \"object_uuid\": \"{UUID}\",\n  \"platforms\": {{\"crowdstrike\": {{\"prod\": \"{id}\"}}}}\n}}\n"
        )
        .into_bytes()
    }

    fn id_of(history: Option<&FileHistory>) -> Result<String, Reason> {
        store_id(
            history,
            true,
            (UUID, PlatformId::Crowdstrike, "prod"),
            (FROM, TO),
        )
    }

    /// A rule whose `metadata.uuid` is spelled with upper-case hex letters is
    /// found in its (lower-case) shard, as deploy finds it: the lookup by file
    /// name and the id both go through the canonical UUID.
    #[test]
    fn an_upper_case_uuid_finds_its_shard() {
        let upper = "0000000A-BCDE-4F00-8047-00000000ABCD";
        let lower = upper.to_lowercase();
        assert_eq!(shard_file(upper), format!("{lower}.json"));
        let text = String::from_utf8(shard_text("cs-1"))
            .unwrap()
            .replace(UUID, &lower);
        let shards: std::collections::BTreeMap<String, FileHistory> = [(
            format!("{lower}.json"),
            FileHistory {
                revisions: vec![Revision {
                    commit: "c".into(),
                    seconds: FROM - 5,
                    content: Some(text.into_bytes()),
                }],
                complete: true,
            },
        )]
        .into();
        for spelled in [upper, lower.as_str()] {
            assert_eq!(
                id_for(
                    &shards,
                    true,
                    (spelled, PlatformId::Crowdstrike, "prod"),
                    (FROM, TO)
                ),
                Ok("cs-1".to_owned()),
                "{spelled}"
            );
        }
        // A rule whose shard is not in the folder is not deployed.
        assert_eq!(
            id_for(
                &std::collections::BTreeMap::new(),
                true,
                (upper, PlatformId::Crowdstrike, "prod"),
                (FROM, TO)
            ),
            Err(Reason::NotDeployed)
        );
    }

    /// A platform that keeps no state is asked for the UUID, whatever the
    /// history holds.
    #[test]
    fn a_platform_without_state_is_asked_for_the_uuid() {
        assert_eq!(
            store_id(
                None,
                false,
                (UUID, PlatformId::Sentinel, "prod"),
                (FROM, TO)
            ),
            Ok(UUID.to_owned())
        );
    }

    /// The id is the one the shard held at the window's start: a binding
    /// re-created after the window is read under its old id.
    #[test]
    fn the_id_is_the_shards_at_the_start_of_the_window() {
        let created = shard(FROM - 5, "cs-old");
        assert_eq!(id_of(Some(&created)), Ok("cs-old".to_owned()));
        // At the start instant: in force.
        let at_start = shard(FROM, "cs-old");
        assert_eq!(id_of(Some(&at_start)), Ok("cs-old".to_owned()));
        // Re-created at the end instant and after the window: the old one.
        let recreated = FileHistory {
            revisions: vec![
                Revision {
                    commit: "n".into(),
                    seconds: TO,
                    content: Some(shard_text("cs-new")),
                },
                Revision {
                    commit: "o".into(),
                    seconds: FROM - 5,
                    content: Some(shard_text("cs-old")),
                },
            ],
            complete: true,
        };
        assert_eq!(id_of(Some(&recreated)), Ok("cs-old".to_owned()));
    }

    /// A shard changed during the window is a redeploy; one created after the
    /// window or never, or deleted at the start, or without the tenant, was not
    /// deployed; a shallow history that ends first is unavailable.
    #[test]
    fn the_shard_says_changed_not_deployed_or_unavailable() {
        assert_eq!(id_of(Some(&shard(FROM + 1, "x"))), Err(Reason::Changed));
        assert_eq!(id_of(Some(&shard(TO - 1, "x"))), Err(Reason::Changed));
        assert_eq!(id_of(Some(&shard(TO, "x"))), Err(Reason::NotDeployed));
        assert_eq!(id_of(Some(&shard(TO + 9, "x"))), Err(Reason::NotDeployed));
        assert_eq!(id_of(None), Err(Reason::NotDeployed));
        let deleted = FileHistory {
            revisions: vec![Revision {
                commit: "d".into(),
                seconds: FROM - 1,
                content: None,
            }],
            complete: true,
        };
        assert_eq!(id_of(Some(&deleted)), Err(Reason::NotDeployed));
        // A shard without this tenant's binding.
        let other = FileHistory {
            revisions: vec![Revision {
                commit: "o".into(),
                seconds: FROM - 1,
                content: Some(
                    String::from_utf8(shard_text("x"))
                        .unwrap()
                        .replace("\"prod\"", "\"other\"")
                        .into_bytes(),
                ),
            }],
            complete: true,
        };
        assert_eq!(id_of(Some(&other)), Err(Reason::NotDeployed));
        // A shallow clone that ends before the revision in force.
        let shallow = FileHistory {
            revisions: Vec::new(),
            complete: false,
        };
        assert_eq!(id_of(Some(&shallow)), Err(Reason::HistoryUnavailable));
    }
}

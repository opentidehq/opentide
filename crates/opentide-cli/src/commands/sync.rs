//! `opentide sync sysdig` (#3452): each Sysdig Secure tenant's policies,
//! macros, lists and rule names, read with `GET`s only
//! ([`opentide_connectors::sysdig_catalog`]) and written into the workspace
//! as its snapshot ([`opentide_workspace::catalogs::sysdig`]).
//!
//! A file is written only when its text changes, and `meta.json` (its
//! `taken`) only when a data file, the tenant's name or its URL changed: a sync of a tenant
//! that did not change writes nothing, so the snapshot's git history is the
//! tenant's. `--check` writes nothing and fails (`sysdig_snapshot_drift`)
//! when a file would change. A tenant whose read fails keeps its snapshot
//! as it was: nothing is written of a partial read.

use std::path::{Path, PathBuf};
use std::time::Instant;

use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::sysdig_catalog;
use opentide_connectors::{ConnectorError, Environment};
use opentide_workspace::catalogs::sysdig::{self as snapshot, Counts, META_FILE, Meta, Snapshot};
use tokio_util::sync::CancellationToken;

use super::interrupt::watched;
use super::query::{Configured, configured_in, log_unset, select, unset_credentials};
use super::result::{ExitCode, Status};
use super::{Block, Report, open, placement};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::progress::plural;
use crate::render::text::Text;

/// The command's path.
pub const COMMAND: &str = "sync sysdig";
/// The platform it reads.
const PLATFORM: &str = "sysdig";
/// `failure.code` of a `--check` that found a snapshot the tenant no longer
/// matches.
pub const DRIFT: &str = "sysdig_snapshot_drift";
/// `failure.code` of a tenant that could not be read or written.
pub const FAILED: &str = "sysdig_sync_failed";

/// `sync sysdig`'s options.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--tenant`, repeatable; none syncs every tenant.
    pub tenants: Vec<String>,
    /// `--check`.
    pub check: bool,
}

impl From<&crate::tree::SyncSysdigArgs> for Args {
    fn from(args: &crate::tree::SyncSysdigArgs) -> Self {
        Self {
            tenants: args.tenant.clone(),
            check: args.check,
        }
    }
}

/// What a run reads besides its options.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// Now: `meta.json`'s `taken`.
    pub now: jiff::Timestamp,
    /// Whether a person reads the output (the text modes).
    pub text: bool,
}

/// What a tenant's sync came to.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Came {
    /// Files were written (or, under `--check`, would be).
    Changed,
    /// The snapshot already matched the tenant.
    Unchanged,
    /// The tenant could not be read, or its snapshot written.
    Failed(String),
}

/// One tenant's sync.
#[derive(Clone, Debug)]
struct TenantSync {
    tenant: String,
    folder: String,
    came: Came,
    counts: Option<Counts>,
    changed: Vec<String>,
    requests: usize,
    seconds: f64,
}

impl TenantSync {
    fn status(&self, check: bool) -> &'static str {
        match (&self.came, check) {
            (Came::Changed, false) => "changed",
            (Came::Changed, true) => "drift",
            (Came::Unchanged, _) => "unchanged",
            (Came::Failed(_), _) => "failed",
        }
    }

    fn row(&self, check: bool) -> Json {
        let counts = self.counts.map_or(Json::Null, |counts| {
            Json::object([
                ("policies", Json::from(counts.policies)),
                ("rules", Json::from(counts.rules)),
                ("macros", Json::from(counts.macros)),
                ("lists", Json::from(counts.lists)),
            ])
        });
        Json::object([
            ("tenant", Json::str(&self.tenant)),
            ("folder", Json::str(&self.folder)),
            ("status", Json::str(self.status(check))),
            ("counts", counts),
            (
                "changed",
                Json::Array(self.changed.iter().map(Json::str).collect()),
            ),
            ("requests", Json::from(self.requests)),
            (
                "seconds",
                Json::Float((self.seconds * 1000.0).round() / 1000.0),
            ),
            (
                "error",
                match &self.came {
                    Came::Failed(error) => Json::str(error),
                    _ => Json::Null,
                },
            ),
        ])
    }
}

/// Whether the file at `path` holds `text`, its line endings aside: a
/// checkout with `core.autocrlf` gives the files back with CRLF, which is
/// no change of the tenant's.
fn holds(path: &Path, text: &str) -> bool {
    std::fs::read_to_string(path).is_ok_and(|kept| kept.replace("\r\n", "\n") == text)
}

/// The files of `snapshot` that differ from what `folder` holds, by name,
/// in the order they are written, then `meta.json` when one of them does,
/// when its `tenant` or `url` is not the run's, or when it is missing or
/// unreadable (without it the workspace has no snapshot of the tenant). A
/// sync of an unchanged tenant writes nothing, `taken` included.
fn differing(folder: &Path, files: &[(&'static str, String)], meta: &Meta) -> Vec<String> {
    let mut changed: Vec<String> = files
        .iter()
        .filter(|(name, text)| !holds(&folder.join(name), text))
        .map(|(name, _)| (*name).to_owned())
        .collect();
    let kept: Option<Meta> = std::fs::read(folder.join(META_FILE))
        .ok()
        .and_then(|bytes| serde_json::from_slice(&bytes).ok());
    let meta_differs = kept.is_none_or(|kept| kept.tenant != meta.tenant || kept.url != meta.url);
    if !changed.is_empty() || meta_differs {
        changed.push(META_FILE.to_owned());
    }
    changed
}

/// The hidden folders a write of `folder` stages and swaps through, beside
/// it: `.<tenant>.staging-<pid>` and `.<tenant>.old-<pid>`. No tenant's name
/// starts with a dot, so neither is ever read as a snapshot.
fn beside(folder: &Path, kind: &str) -> Option<PathBuf> {
    let parent = folder.parent()?;
    let name = folder.file_name()?.to_string_lossy();
    Some(parent.join(format!(".{name}.{kind}-{}", std::process::id())))
}

/// Removes what an earlier write of `folder` that did not finish left
/// beside it.
fn clear_leftovers(folder: &Path) {
    let (Some(parent), Some(name)) = (folder.parent(), folder.file_name()) else {
        return;
    };
    let prefix = format!(".{}.", name.to_string_lossy());
    let Ok(entries) = std::fs::read_dir(parent) else {
        return;
    };
    for entry in entries.filter_map(Result::ok) {
        let entry_name = entry.file_name().to_string_lossy().into_owned();
        if entry_name.starts_with(&prefix)
            && (entry_name.contains(".staging-") || entry_name.contains(".old-"))
        {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

/// Writes the snapshot into `folder` as one change: every file is laid out
/// in a folder staged beside it (those of `changed` from `files` and `meta`,
/// the others linked to, else copied from, `folder`, so they keep their
/// bytes and their times), which then takes `folder`'s place. A run that
/// stops before the swap leaves `folder` as it was: never a new data file
/// beside an old `meta.json`, nor a new `taken` beside old data.
fn write(
    folder: &Path,
    files: &[(&'static str, String)],
    meta: &Meta,
    changed: &[String],
) -> std::io::Result<()> {
    let missing = || std::io::Error::other("the snapshot's folder has no parent");
    let staging = beside(folder, "staging").ok_or_else(missing)?;
    let old = beside(folder, "old").ok_or_else(missing)?;
    if let Some(parent) = folder.parent() {
        std::fs::create_dir_all(parent)?;
    }
    clear_leftovers(folder);
    let staged = stage(folder, &staging, files, meta, changed);
    if let Err(error) = staged {
        let _ = std::fs::remove_dir_all(&staging);
        return Err(error);
    }
    if !folder.exists() {
        return std::fs::rename(&staging, folder);
    }
    std::fs::rename(folder, &old)?;
    if let Err(error) = std::fs::rename(&staging, folder) {
        // Put the snapshot back as it was.
        let _ = std::fs::rename(&old, folder);
        let _ = std::fs::remove_dir_all(&staging);
        return Err(error);
    }
    let _ = std::fs::remove_dir_all(&old);
    Ok(())
}

/// Lays the snapshot out in `staging` ([`write`]).
fn stage(
    folder: &Path,
    staging: &Path,
    files: &[(&'static str, String)],
    meta: &Meta,
    changed: &[String],
) -> std::io::Result<()> {
    std::fs::create_dir_all(staging)?;
    let meta_text = snapshot::text(meta);
    let all = files
        .iter()
        .map(|(name, text)| (*name, text.as_str()))
        .chain([(META_FILE, meta_text.as_str())]);
    for (name, text) in all {
        let target = staging.join(name);
        let kept = folder.join(name);
        if changed.iter().any(|file| file == name) || !kept.is_file() {
            std::fs::write(&target, text)?;
        } else if std::fs::hard_link(&kept, &target).is_err() {
            std::fs::copy(&kept, &target)?;
        }
    }
    Ok(())
}

/// The tenant's catalogue, read with Ctrl-C watched; the snapshot and the
/// requests sent.
fn read(
    configured: &Configured,
    environment: &Environment,
    cx: &Context<'_>,
) -> Result<(Snapshot, String, usize), String> {
    let (tenant, http) = opentide_connectors::connect(
        PLATFORM,
        &configured.name,
        &configured.setup,
        environment,
        Resolve::Required,
        &sysdig_catalog::http_settings(),
        cx.proxy,
    )
    .map_err(|error| error.to_string())?;
    // As the snapshot records it: no user, password, query or fragment.
    let url = sysdig_catalog::shown_url(
        tenant
            .secret("url")
            .map_err(|error| error.to_string())?
            .expose(),
    );
    let interrupted = cx.interrupted;
    let pacer = sysdig_catalog::pacer();
    let quiet = |step: sysdig_catalog::Progress<'_>| {
        tracing::debug!(
            part = step.part,
            done = step.done,
            total = step.total,
            "sysdig_sync_progress"
        );
    };
    let ran = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(async {
            let cancel = CancellationToken::new();
            let context = opentide_connectors::connector::TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            watched(
                Box::pin(sysdig_catalog::read(context, &pacer, &quiet)),
                &cancel,
                interrupted,
            )
            .await
        })
    });
    let requests = http.requests_sent();
    match ran {
        Ok(Ok(Ok(snapshot))) => Ok((snapshot, url, requests)),
        Ok(Ok(Err(error))) => Err(describe(&error)),
        Ok(Err(error)) => Err(error.to_string()),
        Err(_) => Err("the read stopped unexpectedly".to_owned()),
    }
}

fn describe(error: &ConnectorError) -> String {
    match error {
        ConnectorError::Refused {
            message,
            detail: Some(detail),
            ..
        } if !detail.trim().is_empty() => format!("{message}: {}", detail.trim()),
        error => error.to_string(),
    }
}

/// One tenant's sync into the workspace at `root`.
fn sync_tenant(
    configured: &Configured,
    root: &Path,
    environment: &Environment,
    args: &Args,
    cx: &Context<'_>,
) -> TenantSync {
    let began = Instant::now();
    let folder = snapshot::folder(root, &configured.name);
    let mut synced = TenantSync {
        tenant: configured.name.clone(),
        folder: format!(".opentide/{}/{}", snapshot::FOLDER, configured.name),
        came: Came::Unchanged,
        counts: None,
        changed: Vec::new(),
        requests: 0,
        seconds: 0.0,
    };
    let outcome = run_tenant(configured, &folder, environment, args, cx, &mut synced);
    if let Err(error) = outcome {
        synced.came = Came::Failed(error);
        synced.changed.clear();
    }
    synced.seconds = began.elapsed().as_secs_f64();
    synced
}

fn run_tenant(
    configured: &Configured,
    folder: &Path,
    environment: &Environment,
    args: &Args,
    cx: &Context<'_>,
    synced: &mut TenantSync,
) -> Result<(), String> {
    if !snapshot::is_folder_name(&configured.name) {
        return Err(format!(
            "the tenant name {:?} cannot name a snapshot folder: rename the tenant",
            configured.name
        ));
    }
    if let Some(message) = unset_credentials(PLATFORM, configured, cx.env) {
        return Err(message);
    }
    let (read, url, requests) = read(configured, environment, cx)?;
    synced.requests = requests;
    let counts = read.counts();
    synced.counts = Some(counts);
    let files = read.files();
    let meta = Meta::new(
        cx.now.strftime("%Y-%m-%dT%H:%M:%SZ").to_string(),
        configured.name.clone(),
        url,
    );
    synced.changed = differing(folder, &files, &meta);
    if synced.changed.is_empty() {
        return Ok(());
    }
    synced.came = Came::Changed;
    if !args.check {
        write(folder, &files, &meta, &synced.changed)
            .map_err(|error| format!("cannot write the snapshot to {}: {error}", synced.folder))?;
    }
    Ok(())
}

/// The workspace's root, as the run places it.
fn root_of(cx: &Context<'_>) -> Result<PathBuf, String> {
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = open(options)?;
    let root = workspace.root().to_path_buf();
    crate::app::release(workspace);
    Ok(root)
}

/// `opentide sync sysdig`.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    if let Some(refused) = super::no_workspace(COMMAND, cx.repo, cx.env, cx.cwd) {
        return refused;
    }
    let (available, config_path) = match configured_in(cx.repo, cx.env, cx.cwd, PLATFORM) {
        Ok(found) => found,
        Err(error) => return super::config_invalid(COMMAND, &error),
    };
    let wanted = if args.tenants.is_empty() {
        vec!["all".to_owned()]
    } else {
        args.tenants.clone()
    };
    let selected = match select(PLATFORM, &wanted, &available, &config_path) {
        Ok(selected) => selected,
        Err((message, value, choices)) => {
            let choices: Vec<&str> = choices.iter().map(String::as_str).collect();
            return Report::usage(
                COMMAND,
                message,
                crate::envelope::code::USAGE_INVALID_VALUE,
                "--tenant",
                value.as_deref(),
                &choices,
            );
        }
    };
    let root = match root_of(cx) {
        Ok(root) => root,
        Err(message) => return Report::error(COMMAND, message),
    };
    let owned: Vec<Configured> = selected
        .iter()
        .map(|tenant| Configured {
            name: tenant.name.clone(),
            setup: tenant.setup.clone(),
        })
        .collect();
    log_unset(&owned, cx.env, "a sync");
    let environment = Environment::from_pairs(cx.env.iter());
    let mut folders: Vec<String> = Vec::new();
    let mut synced: Vec<TenantSync> = Vec::new();
    for tenant in &owned {
        // Two names that differ only by case are one folder on macOS and
        // Windows: the second would write over the first's snapshot.
        let folded = tenant.name.to_lowercase();
        if folders.contains(&folded) {
            synced.push(TenantSync {
                tenant: tenant.name.clone(),
                folder: format!(".opentide/{}/{}", snapshot::FOLDER, tenant.name),
                came: Came::Failed(format!(
                    "another tenant's name differs from {:?} only by case, so their snapshots \
                     would share a folder: rename one of them",
                    tenant.name
                )),
                counts: None,
                changed: Vec::new(),
                requests: 0,
                seconds: 0.0,
            });
            continue;
        }
        folders.push(folded);
        synced.push(sync_tenant(tenant, &root, &environment, args, cx));
    }
    report(args, cx, &synced)
}

/// The run's report.
fn report(args: &Args, cx: &Context<'_>, synced: &[TenantSync]) -> Report {
    let count = |status: &str| {
        synced
            .iter()
            .filter(|tenant| tenant.status(args.check) == status)
            .count()
    };
    let changed = count("changed") + count("drift");
    let failed = count("failed");
    let requests: usize = synced.iter().map(|tenant| tenant.requests).sum();
    let data: Vec<(String, Json)> = vec![
        ("platform".to_owned(), Json::str(PLATFORM)),
        ("check".to_owned(), Json::Bool(args.check)),
        (
            "tenants".to_owned(),
            Json::Array(synced.iter().map(|tenant| tenant.row(args.check)).collect()),
        ),
    ];
    let mut report = Report::completed(COMMAND, data);
    report.outcome.summary = Object::from([
        ("tenants".to_owned(), Json::from(synced.len())),
        ("changed".to_owned(), Json::from(changed)),
        ("unchanged".to_owned(), Json::from(count("unchanged"))),
        ("failed".to_owned(), Json::from(failed)),
        ("requests".to_owned(), Json::from(requests)),
    ]);
    let tenants = plural(synced.len(), "tenant", None);
    if let Some(first) = synced.iter().find_map(|tenant| match &tenant.came {
        Came::Failed(error) => Some((tenant.tenant.as_str(), error.as_str())),
        _ => None,
    }) {
        let message = format!("Sysdig sync failed on {}: {}", first.0, first.1);
        report.outcome.status = Status::Failed;
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.message.clone_from(&message);
        report
            .outcome
            .data
            .insert("error".to_owned(), Json::str(&message));
        report.outcome.failure = Some(Failure::new(FAILED, message));
    } else if args.check && changed > 0 {
        let drifted: Vec<&str> = synced
            .iter()
            .filter(|tenant| tenant.came == Came::Changed)
            .map(|tenant| tenant.tenant.as_str())
            .collect();
        let message = format!(
            "The Sysdig snapshot of {} differs from the tenant: run opentide sync sysdig",
            drifted.join(", ")
        );
        report.outcome.status = Status::Issues;
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.message.clone_from(&message);
        report.outcome.failure = Some(Failure::new(DRIFT, message));
        for tenant in drifted {
            report.next(
                &format!("opentide sync sysdig --tenant {tenant}"),
                "update the snapshot from the tenant",
            );
        }
    } else if args.check {
        report.outcome.message = format!("The Sysdig snapshot matches {tenants}");
    } else if changed == 0 {
        report.outcome.message = format!("Synced {tenants}: the snapshot is unchanged");
    } else {
        report.outcome.message = format!(
            "Synced {tenants}: {changed} changed, {} unchanged",
            count("unchanged")
        );
    }
    if cx.text {
        report.body = vec![Block::Lines(
            synced
                .iter()
                .map(|tenant| line(tenant, args.check))
                .collect(),
        )];
    }
    report
}

/// `  eu3  46 policies · 905 macros · 385 lists · 1302 rules · 2 files changed · 91.2s`.
fn line(tenant: &TenantSync, check: bool) -> Text {
    let mut parts: Vec<String> = Vec::new();
    if let Some(counts) = tenant.counts {
        parts.push(plural(counts.policies, "policy", Some("policies")));
        parts.push(plural(counts.rules, "rule name", None));
        parts.push(plural(counts.macros, "macro", None));
        parts.push(plural(counts.lists, "list", None));
    }
    match (&tenant.came, check) {
        (Came::Failed(error), _) => parts.push(format!("failed: {error}")),
        (Came::Unchanged, _) => parts.push("unchanged".to_owned()),
        (Came::Changed, false) => parts.push(format!("changed: {}", tenant.changed.join(", "))),
        (Came::Changed, true) => parts.push(format!("differs: {}", tenant.changed.join(", "))),
    }
    parts.push(format!("{:.1}s", tenant.seconds));
    let mut text = Text::plain("  ");
    text.append(&tenant.tenant, &anstyle::Style::new().bold());
    text.push_str("  ");
    text.push_str(&parts.join(" · "));
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synced(came: Came, seconds: f64) -> TenantSync {
        TenantSync {
            tenant: "eu3".into(),
            folder: ".opentide/catalogs/sysdig/eu3".into(),
            came,
            counts: None,
            changed: Vec::new(),
            requests: 3,
            seconds,
        }
    }

    #[test]
    fn a_row_rounds_its_seconds_to_the_millisecond() {
        let row = synced(Came::Unchanged, 1.234_56).row(false);
        assert_eq!(row.get("seconds"), Some(&Json::Float(1.235)));
        let row = synced(Came::Unchanged, 80.6).row(false);
        assert_eq!(row.get("seconds"), Some(&Json::Float(80.6)));
        assert_eq!(row.get("requests").and_then(Json::as_u64), Some(3));
    }

    #[test]
    fn a_refusal_says_the_tenants_words_when_it_gave_some() {
        let refused = |detail: Option<&str>| ConnectorError::Refused {
            platform: "sysdig".into(),
            tenant: "eu3".into(),
            message: "GET /x: HTTP 500".into(),
            detail: detail.map(str::to_owned),
        };
        assert_eq!(describe(&refused(Some(" down "))), "GET /x: HTTP 500: down");
        assert_eq!(describe(&refused(Some("  "))), "GET /x: HTTP 500");
        assert_eq!(describe(&refused(None)), "GET /x: HTTP 500");
    }
}

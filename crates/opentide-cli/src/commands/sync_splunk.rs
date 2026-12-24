//! `opentide sync splunk` (splunk-macros-1.0, "Snapshot", #3554): each
//! Splunk tenant's search macros, read with one `GET`
//! (`/servicesNS/-/-/configs/conf-macros`,
//! [`opentide_connectors::splunk::Splunk::list_macros`]) and written into the
//! workspace as its snapshot ([`opentide_workspace::catalogs::splunk`]):
//! `meta.json` and `macros.json` under `.opentide/catalogs/splunk/<tenant>/`.
//!
//! It is `sync sysdig`'s run ([`super::sync`]) for another platform: a file
//! is written only when its text changes, `meta.json` (its `taken`) only when
//! `macros.json`, the tenant's name or its URL changed, so a sync of a tenant
//! that did not change writes nothing; `--check` writes nothing and fails
//! (`splunk_snapshot_drift`) when a file would change; a tenant whose read
//! fails keeps its snapshot as it was.

use std::path::Path;
use std::time::{Duration, Instant};

use opentide_connectors::Environment;
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::splunk::Splunk;
use opentide_connectors::splunk::macros::HeldMacro;
use opentide_workspace::catalogs::splunk::{
    self as snapshot, MACROS_FILE, Meta, Snapshot, SnapshotMacro,
};
use tokio_util::sync::CancellationToken;

use super::interrupt::watched;
use super::query::{Configured, configured_in, log_unset, select, unset_credentials};
use super::result::{ExitCode, Status};
use super::sync::{Context, clear_leftovers, describe, differing, interrupted, restore, write};
use super::{Block, Report};
use crate::envelope::Failure;
use crate::json::{Json, Object};
use crate::render::progress::plural;
use crate::render::text::Text;

/// The command's path.
pub const COMMAND: &str = "sync splunk";
/// The platform it reads.
const PLATFORM: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();
/// `failure.code` of a `--check` that found a snapshot the tenant no longer
/// matches.
pub const DRIFT: &str = "splunk_snapshot_drift";
/// `failure.code` of a tenant that could not be read or written.
pub const FAILED: &str = "splunk_sync_failed";
/// The read's timeout: one listing of every app's macros.
const TIMEOUT: Duration = Duration::from_secs(60);
/// Splunk's management port when `setup.port` is unset, as the connector
/// reads it.
const DEFAULT_PORT: &str = "8089";

/// `sync splunk`'s options.
#[derive(Clone, Debug, Default)]
pub struct Args {
    /// `--tenant`, repeatable; none syncs every tenant.
    pub tenants: Vec<String>,
    /// `--check`.
    pub check: bool,
}

impl From<&crate::tree::SyncSplunkArgs> for Args {
    fn from(args: &crate::tree::SyncSplunkArgs) -> Self {
        Self {
            tenants: args.tenant.clone(),
            check: args.check,
        }
    }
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
    macros: Option<usize>,
    changed: Vec<String>,
    requests: usize,
    seconds: f64,
}

impl TenantSync {
    fn new(tenant: &str) -> Self {
        Self {
            tenant: tenant.to_owned(),
            folder: format!(".opentide/{}/{tenant}", snapshot::FOLDER),
            came: Came::Unchanged,
            macros: None,
            changed: Vec::new(),
            requests: 0,
            seconds: 0.0,
        }
    }

    fn status(&self, check: bool) -> &'static str {
        match (&self.came, check) {
            (Came::Changed, false) => "changed",
            (Came::Changed, true) => "drift",
            (Came::Unchanged, _) => "unchanged",
            (Came::Failed(_), _) => "failed",
        }
    }

    fn row(&self, check: bool) -> Json {
        let counts = self.macros.map_or(Json::Null, |macros| {
            Json::object([("macros", Json::from(macros))])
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

/// The stanzas of a listing as the snapshot holds them: each one shared
/// `app` or `global` (a private one is left out), sorted by app, then
/// stanza.
pub(crate) fn snapshot_of(held: &[HeldMacro]) -> Snapshot {
    Snapshot::new(
        held.iter()
            .filter(|held| matches!(held.sharing.as_str(), "app" | "global"))
            .map(|held| {
                let mut stanza = SnapshotMacro::default();
                stanza.app.clone_from(&held.app);
                stanza.args.clone_from(&held.args);
                stanza.definition.clone_from(&held.definition);
                stanza.description.clone_from(&held.description);
                stanza.disabled = held.disabled;
                stanza.errormsg.clone_from(&held.errormsg);
                stanza.iseval = held.iseval.unwrap_or(false);
                stanza.name.clone_from(&held.name);
                stanza.owner.clone_from(&held.owner);
                stanza.removable = held.removable;
                stanza.sharing.clone_from(&held.sharing);
                stanza.stanza.clone_from(&held.stanza);
                stanza.validation.clone_from(&held.validation);
                stanza
            })
            .collect(),
    )
}

/// The management URL as the snapshot records it: `https://<url>:<port>`,
/// as the connector addresses the tenant, without credentials, query or
/// fragment.
pub(crate) fn shown_url(url: &str, port: Option<&str>) -> String {
    let host = url.trim();
    let host = host
        .strip_prefix("https://")
        .or_else(|| host.strip_prefix("http://"))
        .unwrap_or(host)
        .trim_end_matches('/');
    let port = port.map(str::trim).filter(|port| !port.is_empty());
    let address = if host
        .rsplit_once(':')
        .is_some_and(|(_, held)| !held.is_empty() && held.bytes().all(|byte| byte.is_ascii_digit()))
    {
        format!("https://{host}")
    } else {
        format!("https://{host}:{}", port.unwrap_or(DEFAULT_PORT))
    };
    snapshot::shown_url(&address)
}

/// The tenant's macros, read with Ctrl-C watched; the snapshot, the URL it
/// records and the requests sent.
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
        &opentide_connectors::splunk::http_settings(TIMEOUT),
        cx.proxy,
    )
    .map_err(|error| error.to_string())?;
    let url = tenant
        .secret("url")
        .map_err(|error| error.to_string())?
        .expose()
        .to_owned();
    let port = match tenant.setup.get("port") {
        Some(_) => Some(
            tenant
                .secret("port")
                .map_err(|error| error.to_string())?
                .expose()
                .to_owned(),
        ),
        None => None,
    };
    let url = shown_url(&url, port.as_deref());
    let interrupted = cx.interrupted;
    let ran = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(async {
            let cancel = CancellationToken::new();
            let context = opentide_connectors::connector::TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            let connector = Splunk::new();
            watched(
                Box::pin(connector.list_macros(context)),
                &cancel,
                interrupted,
            )
            .await
        })
    });
    let requests = http.requests_sent();
    match ran {
        Ok(Ok(Ok(held))) => Ok((snapshot_of(&held), url, requests)),
        Ok(Ok(Err(error))) => Err(describe(&error)),
        Ok(Err(error)) => Err(error.to_string()),
        Err(_) => Err("the read stopped unexpectedly".to_owned()),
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
    let mut synced = TenantSync::new(&configured.name);
    if let Err(error) = run_tenant(configured, &folder, environment, args, cx, &mut synced) {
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
    synced.macros = Some(read.macros.len());
    let files = [(MACROS_FILE, snapshot::text(&read))];
    let meta = Meta::new(
        cx.now.strftime("%Y-%m-%dT%H:%M:%SZ").to_string(),
        configured.name.clone(),
        url,
    );
    // A write that stopped between its renames left the snapshot aside: a
    // sync puts it back first, and --check, which writes nothing, reads it
    // where it is.
    let kept = if args.check {
        interrupted(folder).unwrap_or_else(|| folder.to_path_buf())
    } else {
        restore(folder).map_err(|error| {
            format!("cannot restore the snapshot of {}: {error}", synced.folder)
        })?;
        clear_leftovers(folder);
        folder.to_path_buf()
    };
    synced.changed = differing(&kept, &files, (&meta.tenant, &meta.url));
    if synced.changed.is_empty() {
        return Ok(());
    }
    synced.came = Came::Changed;
    if !args.check {
        write(folder, &files, &snapshot::text(&meta), &synced.changed)
            .map_err(|error| format!("cannot write the snapshot to {}: {error}", synced.folder))?;
    }
    Ok(())
}

/// `opentide sync splunk`.
pub fn run(args: &Args, cx: &Context<'_>) -> super::Report {
    if let Some(refused) = super::no_workspace(COMMAND, cx.repo, cx.env, cx.cwd) {
        return refused;
    }
    let (available, config_path) = match configured_in(COMMAND, cx.repo, cx.env, cx.cwd, PLATFORM) {
        Ok(found) => found,
        Err(refused) => return *refused,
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
    let root = match super::sync::root_of(cx) {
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
            let mut clash = TenantSync::new(&tenant.name);
            clash.came = Came::Failed(format!(
                "another tenant's name differs from {:?} only by case, so their snapshots \
                 would share a folder: rename one of them",
                tenant.name
            ));
            synced.push(clash);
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
        ("failed".to_owned(), Json::from(count("failed"))),
        ("requests".to_owned(), Json::from(requests)),
    ]);
    let tenants = plural(synced.len(), "tenant", None);
    if let Some((tenant, error)) = synced.iter().find_map(|tenant| match &tenant.came {
        Came::Failed(error) => Some((tenant.tenant.as_str(), error.as_str())),
        _ => None,
    }) {
        let message = format!("Splunk sync failed on {tenant}: {error}");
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
            "The Splunk snapshot of {} differs from the tenant: run opentide sync splunk",
            drifted.join(", ")
        );
        report.outcome.status = Status::Issues;
        report.outcome.exit_code = ExitCode::Failure;
        report.outcome.message.clone_from(&message);
        report.outcome.failure = Some(Failure::new(DRIFT, message));
        for tenant in drifted {
            report.next(
                &format!("opentide sync splunk --tenant {tenant}"),
                "update the snapshot from the tenant",
            );
        }
    } else if args.check {
        report.outcome.message = format!("The Splunk snapshot matches {tenants}");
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

/// `  prod  42 macros · changed: macros.json, meta.json · 1.2s`.
fn line(tenant: &TenantSync, check: bool) -> Text {
    let mut parts: Vec<String> = Vec::new();
    if let Some(macros) = tenant.macros {
        parts.push(plural(macros, "macro", None));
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
mod tests;

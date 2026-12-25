//! `opentide setup skills discover` and `setup skills show` (UC-4.1, #831):
//! the opentidehq/skills catalogue, fetched with the connectors' HTTP client.
//!
//! The catalogue is `manifest.json` on the skills repository's `main`
//! branch, read from raw.githubusercontent.com through the proxy and CA
//! bundle the environment names. It is never taken from anywhere else: a
//! manifest that names another repository or a ref that would climb out of
//! it is read as the default. The four authoring skills that ship with
//! opentide are listed whatever the remote catalogue says.

use std::path::{Path, PathBuf};
use std::time::Duration;

use super::interrupt::watched;
use opentide_connectors::retry::{RetryPolicy, is_transient_status, parse_retry_after};
use opentide_connectors::transport::TransportFailure;
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, TenantLabel};
use tokio_util::sync::CancellationToken;

use crate::commands::{Block, Report};
use crate::env::Env;
use crate::envelope::NextAction;
use crate::json::{Json, Object};
use crate::render::text::Text;
use anstyle::{AnsiColor, Style};

/// The only catalogue opentide reads.
pub const DEFAULT_SOURCE: &str = "opentidehq/skills";
/// Its branch.
pub const DEFAULT_REF: &str = "main";
/// Where its files are read.
pub const RAW_HOST: &str = "raw.githubusercontent.com";
/// How long a read of the skills repository waits.
pub const TIMEOUT: Duration = Duration::from_secs(15);
/// Characters of a description `discover` shows; `show` prints all of it.
const DESCRIPTION_WIDTH: usize = 80;

/// One skill of the catalogue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// Its title.
    pub name: String,
    /// What `--install` takes, and its folder under `.agents/skills/`.
    pub slug: String,
    /// One paragraph.
    pub description: String,
}

impl Entry {
    fn new(name: &str, slug: &str, description: &str) -> Self {
        Self {
            name: name.to_owned(),
            slug: slug.to_owned(),
            description: description.to_owned(),
        }
    }

    /// The entry as the documents list it.
    fn json(&self, installed: bool) -> Json {
        Json::object([
            ("name", Json::str(&self.name)),
            ("slug", Json::str(&self.slug)),
            ("description", Json::str(&self.description)),
            ("installed", Json::Bool(installed)),
            ("path", Json::str(format!(".agents/skills/{}/", self.slug))),
        ])
    }
}

/// The authoring skills that ship inside the package
/// (`data/setup/skills/authoring/<slug>/`), nameable and listed whatever
/// the remote catalogue lists.
pub fn bundled() -> Vec<Entry> {
    vec![
        Entry::new(
            "Detection engineering",
            "detection-engineering",
            "opentide's three object families: threats, objectives and rules.",
        ),
        Entry::new(
            "Detection objectives",
            "opentide-detection-objective",
            "Author objectives as objective::1.0 YAML under objects/objectives/.",
        ),
        Entry::new(
            "Detection rules",
            "opentide-detection-rule",
            "Author rules as rule::1.1 YAML under objects/rules/.",
        ),
        Entry::new(
            "Threats",
            "opentide-threat-vector",
            "Author threats as threat::1.0 YAML under objects/threats/.",
        ),
    ]
}

/// The catalogue as loaded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    /// Always [`DEFAULT_SOURCE`].
    pub source: String,
    /// The ref the manifest names, when it stays in the repository.
    pub git_ref: String,
    /// The remote entries, then the bundled ones it does not list.
    pub entries: Vec<Entry>,
    /// The slugs the remote catalogue itself lists (`catalogue_slugs`):
    /// `entries` adds the bundled ones it omits.
    pub catalogue_slugs: Vec<String>,
    /// `--refresh` was given.
    pub refreshed: bool,
}

/// How a command reaches the network.
#[derive(Clone, Copy)]
pub struct Network<'a> {
    /// The run's environment: proxies, CA bundles.
    pub env: &'a Env,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
}

impl std::fmt::Debug for Network<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Network")
            .field("proxy", &self.proxy.map(|_| "***"))
            .finish_non_exhaustive()
    }
}

/// Whether `ref` is made of plain segments that cannot climb out of the
/// repository (`ref_is_contained`).
pub fn ref_is_contained(git_ref: &str) -> bool {
    git_ref.split('/').all(|part| {
        !part.is_empty()
            && part != "."
            && part != ".."
            && part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-'))
    })
}

/// Whether `slug` is one directory name under `.agents/skills`
/// (`slug_is_contained`).
pub fn slug_is_contained(slug: &str) -> bool {
    let mut chars = slug.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphanumeric())
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
}

/// A manifest field as text: a string as it is, anything else as its JSON.
fn text_of(value: &serde_json::Value) -> String {
    match value {
        serde_json::Value::String(text) => text.clone(),
        other => other.to_string(),
    }
}

/// Whether a manifest value is non-empty text (a source, a ref, a slug).
fn written(value: Option<&serde_json::Value>) -> bool {
    value
        .and_then(serde_json::Value::as_str)
        .is_some_and(|text| !text.is_empty())
}

/// The catalogue a manifest document describes, the
/// bundled skills it does not list added.
pub fn parse_manifest(
    data: &serde_json::Map<String, serde_json::Value>,
    refreshed: bool,
) -> Manifest {
    let source = data
        .get("source")
        .filter(|value| written(Some(value)))
        .map_or_else(|| DEFAULT_SOURCE.to_owned(), text_of);
    if source.trim().to_lowercase() != DEFAULT_SOURCE {
        tracing::warn!(
            source = source.trim(),
            fallback = DEFAULT_SOURCE,
            "skills_manifest_source_rejected"
        );
    }
    let raw_ref = data
        .get("ref")
        .filter(|value| written(Some(value)))
        .map_or_else(|| DEFAULT_REF.to_owned(), text_of);
    let trimmed = raw_ref.trim();
    let git_ref = if trimmed.is_empty() {
        DEFAULT_REF.to_owned()
    } else if ref_is_contained(trimmed) {
        trimmed.to_owned()
    } else {
        tracing::warn!(
            "ref" = trimmed,
            fallback = DEFAULT_REF,
            "skills_manifest_ref_rejected"
        );
        DEFAULT_REF.to_owned()
    };
    let mut entries: Vec<Entry> = Vec::new();
    let items = data
        .get("skills")
        .and_then(serde_json::Value::as_array)
        .cloned()
        .unwrap_or_default();
    for item in items {
        let Some(item) = item.as_object() else {
            continue;
        };
        let raw = if written(item.get("slug")) {
            item.get("slug").map(text_of).unwrap_or_default()
        } else {
            item.get("name").map(text_of).unwrap_or_default()
        };
        let slug = raw.trim().to_owned();
        if !slug_is_contained(&slug) {
            if !slug.is_empty() {
                tracing::warn!(slug = slug.as_str(), "skills_manifest_slug_rejected");
            }
            continue;
        }
        let name = item.get("name").map_or_else(|| slug.clone(), text_of);
        let description = item.get("description").map(text_of).unwrap_or_default();
        entries.push(Entry {
            name,
            slug,
            description,
        });
    }
    let catalogue_slugs = entries.iter().map(|entry| entry.slug.clone()).collect();
    for entry in bundled() {
        if !entries.iter().any(|known| known.slug == entry.slug) {
            entries.push(entry);
        }
    }
    Manifest {
        source: DEFAULT_SOURCE.to_owned(),
        git_ref,
        entries,
        catalogue_slugs,
        refreshed,
    }
}

/// Why a file of the skills repository could not be read, in fixed words: the
/// transport's own go to the log at `debug`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// No connection to the host, or one that was dropped.
    Unreachable(&'static str),
    /// The host's certificate, or that of a proxy that reads the traffic, is
    /// not trusted.
    Untrusted(&'static str),
    /// The host took the request and did not answer in time.
    TimedOut(&'static str),
    /// The host answered something else than the file.
    Status(&'static str, u16),
    /// The proxy or certificate settings cannot be used.
    Setup(String),
    /// What was read cannot be used, or is not asked for.
    Unusable(&'static str),
    /// Ctrl-C.
    Interrupted,
}

impl Failure {
    fn of(host: &'static str, failure: &TransportFailure) -> Self {
        tracing::debug!(host, reason = ?failure, "skills_request_failed");
        match failure {
            TransportFailure::Connect { .. } | TransportFailure::Unreachable { .. } => {
                Self::Unreachable(host)
            }
            TransportFailure::CertificateRefused { .. } => Self::Untrusted(host),
            TransportFailure::Timeout | TransportFailure::Deadline { .. } => Self::TimedOut(host),
            TransportFailure::Answer { .. } => Self::Unusable("the answer could not be read"),
            TransportFailure::Cancelled => Self::Interrupted,
        }
    }
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unreachable(host) => write!(f, "no connection to {host}"),
            Self::Untrusted(host) => {
                write!(f, "the certificate shown for {host} is not trusted")
            }
            Self::TimedOut(host) => write!(f, "no answer from {host} in time"),
            Self::Status(host, status) => write!(f, "{host} answered HTTP {status}"),
            Self::Setup(message) => f.write_str(message),
            Self::Unusable(what) => f.write_str(what),
            Self::Interrupted => f.write_str("interrupted"),
        }
    }
}

/// The message of a catalogue that could not be read.
pub fn unavailable(failure: &Failure) -> String {
    format!(
        "Could not fetch skills catalogue from {DEFAULT_SOURCE}@{DEFAULT_REF}: {failure}. \
         Check network access and that the skills repository is publicly reachable."
    )
}

/// Where the skills repository's file list is read.
pub const API_HOST: &str = "api.github.com";

/// `path` when it is a plain relative path in the repository: no leading
/// `/`, no backslash, no `?`, `#` or line break, no empty, `.` or `..`
/// segment.
pub fn repo_file_path(path: &str) -> Option<&str> {
    if path.is_empty()
        || path.starts_with('/')
        || path.contains(['\\', '?', '#', '\r', '\n'])
        || path.split('/').any(|part| matches!(part, "" | "." | ".."))
    {
        return None;
    }
    Some(path)
}

/// How one `GET` failed.
struct Attempt {
    failure: Failure,
    /// Whether it may succeed if sent again.
    again: bool,
    /// The wait its `Retry-After` asks for.
    asked: Option<Duration>,
}

impl Attempt {
    fn last(failure: Failure) -> Self {
        Self {
            failure,
            again: false,
            asked: None,
        }
    }

    /// No connection, one that was dropped, or an answer cut short: reading a
    /// public file twice changes nothing, so each may be sent again.
    fn of(host: &'static str, failure: &TransportFailure) -> Self {
        Self {
            failure: Failure::of(host, failure),
            again: matches!(
                failure,
                TransportFailure::Connect { .. }
                    | TransportFailure::Unreachable { .. }
                    | TransportFailure::Answer { .. }
            ),
            asked: None,
        }
    }
}

/// The body of a `GET` of `path` on `host`. A connection that fails or drops
/// and an answer that says to try again (a 429, a gateway's 502 to 504) are
/// sent again as often as the connectors do, after their waits
/// ([`RetryPolicy::standard`]) or the one the answer asks for, while it is
/// less than [`TIMEOUT`] since the first was sent: a host that is slow to
/// fail holds the command no longer than it did. `accept` is the request's `Accept`
/// header, when it sends one.
fn get(
    host: &'static str,
    path: &str,
    accept: Option<&str>,
    network: Network<'_>,
) -> Result<Vec<u8>, Failure> {
    let environment = Environment::from_pairs(network.env.iter());
    let settings = HttpSettings {
        timeout: TIMEOUT,
        ..HttpSettings::default()
    };
    let label = TenantLabel::new("skills", DEFAULT_SOURCE);
    let client = HttpClient::new(&label, &settings, &environment, network.proxy).map_err(
        |error| match error {
            ConnectorError::Setup { message, .. } => Failure::Setup(message),
            other => Failure::Setup(other.to_string()),
        },
    )?;
    let url = format!("https://{host}{path}");
    let interrupted = network.interrupted;
    let read = opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(async {
            let cancel = CancellationToken::new();
            let request = || {
                let mut request = client.request(opentide_connectors::transport::Method::GET, &url);
                if let Some(accept) = accept {
                    request =
                        request.header(opentide_connectors::transport::header::ACCEPT, accept);
                }
                request.build()
            };
            let attempt = async || {
                let Ok(request) = request() else {
                    return Err(Attempt::last(Failure::Unusable(
                        "the request could not be made",
                    )));
                };
                let answer = client.send_once(request, &cancel).await;
                let answer = answer.map_err(|failure| Attempt::of(host, &failure))?;
                let status = answer.status();
                if !status.is_success() {
                    let asked = answer
                        .headers()
                        .get("retry-after")
                        .and_then(|value| value.to_str().ok())
                        .and_then(|value| parse_retry_after(value, jiff::Timestamp::now()));
                    return Err(Attempt {
                        failure: Failure::Status(host, status.as_u16()),
                        again: is_transient_status(status.as_u16()),
                        asked,
                    });
                }
                answer
                    .into_body()
                    .map_err(|failure| Attempt::of(host, &failure))
            };
            let work = async {
                let end = tokio::time::Instant::now() + TIMEOUT;
                let policy = RetryPolicy::standard();
                let mut failed = match attempt().await {
                    Ok(body) => return Ok(Ok(body)),
                    Err(failed) => failed,
                };
                for retry in 0..policy.max_retries {
                    let pause = failed.asked.unwrap_or_else(|| policy.backoff(retry));
                    // What asks for a wait past the end is not waited for.
                    if !failed.again || tokio::time::Instant::now() + pause >= end {
                        break;
                    }
                    tokio::select! {
                        biased;
                        () = cancel.cancelled() => return Err(ConnectorError::Cancelled),
                        () = tokio::time::sleep(pause) => {}
                    }
                    match tokio::time::timeout_at(end, attempt()).await {
                        Ok(Ok(body)) => return Ok(Ok(body)),
                        Ok(Err(next)) => failed = next,
                        Err(_) => break,
                    }
                }
                Ok(Err(failed.failure))
            };
            // Ctrl-C stops the fetch, and the wait before the next one.
            watched(work, &cancel, interrupted).await
        })
    });
    match read {
        Ok(Ok(Ok(read))) => read,
        // Ctrl-C is the work's only error of this kind.
        Ok(Ok(Err(_))) => Err(Failure::Interrupted),
        // No runtime to run it on, or a panic.
        Ok(Err(_)) | Err(_) => Err(Failure::Unusable("the request could not be made")),
    }
}

/// The bytes of `path` in the skills repository at `git_ref`.
///
/// # Errors
///
/// They cannot be read: any transport failure, or an answer that is not 2xx.
pub fn fetch_file(path: &str, git_ref: &str, network: Network<'_>) -> Result<Vec<u8>, Failure> {
    let Some(path) = repo_file_path(path).filter(|_| ref_is_contained(git_ref)) else {
        tracing::warn!(
            source = DEFAULT_SOURCE,
            "ref" = git_ref,
            path,
            "skills_download_url_rejected"
        );
        return Err(Failure::Unusable("a file outside the repository is named"));
    };
    get(
        RAW_HOST,
        &format!("/{DEFAULT_SOURCE}/{git_ref}/{path}"),
        None,
        network,
    )
}

/// Every blob path of the skills repository at `git_ref`, from one call of
/// GitHub's trees API.
///
/// # Errors
///
/// It cannot be read, or GitHub cut it short (`truncated`): a skill is never
/// installed with files missing.
pub fn fetch_tree(git_ref: &str, network: Network<'_>) -> Result<Vec<String>, Failure> {
    if !ref_is_contained(git_ref) {
        tracing::warn!(
            source = DEFAULT_SOURCE,
            "ref" = git_ref,
            "skills_tree_url_rejected"
        );
        return Err(Failure::Unusable("a ref outside the repository is named"));
    }
    let body = get(
        API_HOST,
        &format!("/repos/{DEFAULT_SOURCE}/git/trees/{git_ref}?recursive=1"),
        Some("application/vnd.github+json"),
        network,
    )?;
    let data: serde_json::Value = serde_json::from_slice(&body).unwrap_or_default();
    if data.get("truncated") == Some(&serde_json::Value::Bool(true)) {
        return Err(Failure::Unusable("GitHub cut the list of files short"));
    }
    let Some(tree) = data.get("tree").and_then(serde_json::Value::as_array) else {
        return Err(Failure::Unusable("the answer is not a list of files"));
    };
    Ok(tree
        .iter()
        .filter_map(serde_json::Value::as_object)
        .filter(|item| item.get("type").and_then(serde_json::Value::as_str) == Some("blob"))
        .filter_map(|item| item.get("path").and_then(serde_json::Value::as_str))
        .map(str::to_owned)
        .collect())
}

/// The live catalogue; never a packaged copy.
pub fn load(refresh: bool, network: Network<'_>) -> Result<Manifest, String> {
    let read = fetch_file("manifest.json", DEFAULT_REF, network).and_then(|bytes| {
        match serde_json::from_slice(&bytes) {
            Ok(serde_json::Value::Object(data)) => Ok(data),
            _ => Err(Failure::Unusable("the answer is not a manifest")),
        }
    });
    match read {
        Ok(data) => Ok(parse_manifest(&data, refresh)),
        Err(failure) => {
            tracing::error!(
                source = DEFAULT_SOURCE,
                "ref" = DEFAULT_REF,
                reason = %failure,
                "skills_manifest_remote_unavailable"
            );
            Err(unavailable(&failure))
        }
    }
}

/// The slugs installed under `repo/.agents/skills/` (a folder with a `SKILL.md`).
pub fn installed(repo: &Path) -> Vec<String> {
    let Ok(entries) = opentide_workspace::fs::list(&repo.join(".agents").join("skills")) else {
        return Vec::new();
    };
    let mut slugs: Vec<String> = entries
        .into_iter()
        .filter(|entry| entry.path().is_dir() && entry.path().join("SKILL.md").is_file())
        .filter_map(|entry| entry.file_name().to_str().map(str::to_owned))
        .collect();
    slugs.sort();
    slugs
}

/// `discover`'s arguments.
#[derive(Clone, Debug, Default)]
pub struct DiscoverArgs {
    /// The repository.
    pub repo: PathBuf,
    /// `--query`.
    pub query: Option<String>,
    /// `--installed`.
    pub installed_only: bool,
    /// `--refresh`.
    pub refresh: bool,
}

/// A count as JSON.
fn count(value: usize) -> Json {
    Json::Int(i64::try_from(value).unwrap_or(i64::MAX))
}

/// The source as documents name it: `opentidehq/skills@main`.
fn source_of(manifest: &Manifest) -> String {
    format!("{}@{}", manifest.source, manifest.git_ref)
}

/// *text* cut at the last word that fits in *width*, then the ellipsis.
pub fn shorten(text: &str, width: usize, ellipsis: &str) -> String {
    let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let chars: Vec<char> = text.chars().collect();
    if chars.len() <= width {
        return text;
    }
    let take = (width + 1).saturating_sub(ellipsis.chars().count());
    let cut: String = chars[..take.min(chars.len())].iter().collect();
    let kept = match cut.rsplit_once(' ') {
        Some((head, _)) if !head.is_empty() => head.to_owned(),
        _ => {
            let mut all: Vec<char> = cut.chars().collect();
            all.pop();
            all.into_iter().collect()
        }
    };
    let trimmed = kept.trim_end_matches([' ', ',', ';', ':', '.', '—', '-']);
    format!("{trimmed}{ellipsis}")
}

/// `opentide setup skills discover`.
pub fn discover(args: &DiscoverArgs, network: Network<'_>, width: usize) -> Report {
    let command = "setup skills discover";
    let manifest = match load(args.refresh, network) {
        Ok(manifest) => manifest,
        Err(message) => return Report::error(command, message),
    };
    let installed = installed(&args.repo);
    let query = args
        .query
        .as_deref()
        .unwrap_or_default()
        .trim()
        .to_lowercase();
    let kept: Vec<&Entry> = manifest
        .entries
        .iter()
        .filter(|entry| !args.installed_only || installed.contains(&entry.slug))
        .filter(|entry| {
            query.is_empty()
                || entry.name.to_lowercase().contains(&query)
                || entry.slug.to_lowercase().contains(&query)
                || entry.description.to_lowercase().contains(&query)
        })
        .collect();
    let installed_count = kept
        .iter()
        .filter(|entry| installed.contains(&entry.slug))
        .count();
    let source = source_of(&manifest);
    let mut report = Report::completed(
        command,
        vec![
            ("source".into(), Json::str(&source)),
            ("manifest_source".into(), Json::str("remote")),
            ("manifest_refreshed".into(), Json::Bool(manifest.refreshed)),
            (
                "skills".into(),
                Json::Array(
                    kept.iter()
                        .map(|entry| entry.json(installed.contains(&entry.slug)))
                        .collect(),
                ),
            ),
            ("count".into(), count(kept.len())),
        ],
    );
    report.outcome.summary = Object::from([
        ("skills".into(), count(kept.len())),
        ("installed".into(), count(installed_count)),
    ]);
    let noun = if kept.len() == 1 { "skill" } else { "skills" };
    let counted = match args.query.as_deref() {
        Some(query) if !query.is_empty() => format!("{} {noun} match '{query}'", kept.len()),
        _ => format!("{} {noun} available", kept.len()),
    };
    let separator = format!(" {} ", crate::render::glyphs::SEPARATOR);
    report.outcome_line =
        Some([counted, format!("{installed_count} installed"), source].join(&separator));
    if !kept.is_empty() {
        let slug_width = kept
            .iter()
            .map(|entry| crate::render::text::cell_len(&entry.slug))
            .max()
            .unwrap_or(0);
        let any_installed = installed_count > 0;
        let room = width
            .saturating_sub(slug_width + 2)
            .saturating_sub(if any_installed {
                "installed".len() + 2
            } else {
                0
            });
        let column = room.clamp(20, DESCRIPTION_WIDTH).max(20);
        let rows: Vec<Vec<Text>> = kept
            .iter()
            .map(|entry| {
                vec![
                    Text::styled(&entry.slug, &Style::new().bold()),
                    if installed.contains(&entry.slug) {
                        Text::styled("installed", &AnsiColor::Green.on_default())
                    } else {
                        Text::default()
                    },
                    Text::styled(
                        &shorten(&entry.description, column, "…"),
                        &Style::new().dimmed(),
                    ),
                ]
            })
            .collect();
        report
            .body
            .push(Block::Lines(crate::render::table::columns(&rows, 2, &[])));
    }
    report
}

/// `opentide setup skills show <name>`.
pub fn show(name: &str, repo: &Path, refresh: bool, network: Network<'_>, json: bool) -> Report {
    let command = "setup skills show";
    let manifest = match load(refresh, network) {
        Ok(manifest) => manifest,
        Err(message) => return Report::error(command, message),
    };
    let source = source_of(&manifest);
    let needle = name.trim().to_lowercase();
    let Some(entry) = manifest
        .entries
        .iter()
        .find(|entry| entry.slug.to_lowercase() == needle || entry.name.to_lowercase() == needle)
    else {
        let message = format!("skill not found: {name}");
        let mut report = Report::error(command, message.clone());
        if json {
            // The document carries the catalogue's keys after the error.
            report.outcome.data = Object::from([
                ("error".into(), Json::str(&message)),
                ("source".into(), Json::str(&source)),
                ("manifest_source".into(), Json::str("remote")),
                ("manifest_refreshed".into(), Json::Bool(manifest.refreshed)),
            ]);
        }
        return report;
    };
    let is_installed = installed(repo).contains(&entry.slug);
    let hint = format!(
        "opentide setup skills --install {} --generic --yes",
        entry.slug
    );
    let mut report = Report::completed(
        command,
        vec![
            ("source".into(), Json::str(&source)),
            ("manifest_source".into(), Json::str("remote")),
            ("manifest_refreshed".into(), Json::Bool(manifest.refreshed)),
            ("skill".into(), entry.json(is_installed)),
            ("install_hint".into(), Json::str(&hint)),
        ],
    );
    let mut title = Text::styled(&entry.slug, &Style::new().bold());
    if entry.name != entry.slug {
        // The title's bold sits under the appended dim.
        title.append(&format!("  {}", entry.name), &Style::new().bold().dimmed());
    }
    let lines = vec![
        title,
        Text::plain(
            &entry
                .description
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" "),
        ),
        Text::styled(
            if is_installed {
                "installed"
            } else {
                "not installed"
            },
            &Style::new().dimmed(),
        ),
    ];
    report.body.push(Block::Lines(lines));
    if !is_installed {
        // The next action is printed whole, wrapped only at a terminal.
        report.body.push(Block::Hanging(vec![(
            crate::render::outcome::next_action_text(&NextAction::new(&hint, "install it")),
            2,
        )]));
    }
    report.body_only = true;
    report
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::commands::result::ExitCode;

    fn parsed(json: &str) -> Manifest {
        let value: serde_json::Value = serde_json::from_str(json).unwrap();
        parse_manifest(value.as_object().unwrap(), false)
    }

    #[test]
    fn a_manifest_never_leaves_the_skills_repository() {
        let manifest = parsed(
            r#"{"source": "evil/skills", "ref": "../../other", "skills": [
                {"slug": "good-one", "name": "Good", "description": "d"},
                {"slug": "../escape", "name": "Bad"},
                {"name": "named-only"},
                {"slug": "", "name": ""},
                "not an object"
            ]}"#,
        );
        assert_eq!(manifest.source, DEFAULT_SOURCE);
        assert_eq!(manifest.git_ref, DEFAULT_REF);
        let slugs: Vec<&str> = manifest.entries.iter().map(|e| e.slug.as_str()).collect();
        assert_eq!(
            slugs,
            [
                "good-one",
                "named-only",
                "detection-engineering",
                "opentide-detection-objective",
                "opentide-detection-rule",
                "opentide-threat-vector"
            ]
        );
        // The case-insensitive spelling of the repository is the repository.
        assert_eq!(
            parsed(r#"{"source": "OpenTideHQ/skills", "ref": "v1.2"}"#).git_ref,
            "v1.2"
        );
    }

    #[test]
    fn the_remote_entry_wins_for_a_bundled_slug() {
        let manifest = parsed(
            r#"{"skills": [{"slug": "opentide-detection-rule", "name": "Remote", "description": "r"}]}"#,
        );
        let rule: Vec<&Entry> = manifest
            .entries
            .iter()
            .filter(|e| e.slug == "opentide-detection-rule")
            .collect();
        assert_eq!(rule.len(), 1);
        assert_eq!(rule[0].name, "Remote");
        assert_eq!(manifest.entries.len(), 4);
    }

    #[test]
    fn refs_and_slugs_are_contained() {
        assert!(ref_is_contained("main"));
        assert!(ref_is_contained("release/v1.2_x"));
        assert!(!ref_is_contained("a/../b"));
        assert!(!ref_is_contained("a//b"));
        assert!(!ref_is_contained("a?b"));
        assert!(slug_is_contained("a-b_c1"));
        assert!(!slug_is_contained("-a"));
        assert!(!slug_is_contained("a/b"));
        assert!(!slug_is_contained(""));
    }

    #[test]
    fn descriptions_are_shortened_at_a_word() {
        assert_eq!(shorten("short  text", 20, "…"), "short text");
        assert_eq!(
            shorten("Detection engineering lifecycle across the board", 30, "…"),
            "Detection engineering…"
        );
        assert_eq!(shorten("Abcdefghijklmnopqrstuvwxyz", 10, "…"), "Abcdefghi…");
        assert_eq!(shorten("one two, three", 9, "…"), "one two…");
        // #1946: cut at a word among multi-byte text.
        assert_eq!(shorten("é😀 détection 😀é", 8, "…"), "é😀…");
        assert_eq!(shorten("😀😀😀😀😀😀", 4, "…"), "😀😀😀…");
    }

    #[test]
    fn a_file_outside_the_repository_is_never_fetched() {
        let env = Env::from_pairs([("HTTPS_PROXY", "http://127.0.0.1:9")]);
        let never = || false;
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &never,
        };
        let outside = Err(Failure::Unusable("a file outside the repository is named"));
        assert_eq!(fetch_file("../secrets", DEFAULT_REF, network), outside);
        assert_eq!(fetch_file("manifest.json", "../main", network), outside);
        // Refused by the proxy the environment names: no catalogue.
        assert_eq!(
            load(false, network).unwrap_err(),
            unavailable(&Failure::Unreachable(RAW_HOST))
        );
    }

    /// The skills repository's raw host, answered by a local stand-in through
    /// the recording proxy (nothing is recorded or written): each request's
    /// path gets the status and body *answers* name for it, else a 404.
    /// Several answers for one path are given in turn, the last one from then on.
    pub(crate) struct Catalogue {
        _proxy: opentide_cassette::Proxy,
        _ca: tempfile::NamedTempFile,
        pub(crate) env: Env,
    }

    impl Catalogue {
        pub(crate) fn serving(answers: &[(&str, u16, &str)]) -> Self {
            use std::io::{Read as _, Write as _};
            let mut answers: Vec<(String, u16, String)> = answers
                .iter()
                .map(|(path, status, body)| ((*path).to_owned(), *status, (*body).to_owned()))
                .collect();
            let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            let upstream = format!("http://{}", listener.local_addr().unwrap());
            std::thread::spawn(move || {
                for mut stream in listener.incoming().flatten() {
                    let mut buffer = [0u8; 8192];
                    let read = stream.read(&mut buffer).unwrap_or(0);
                    let request = String::from_utf8_lossy(&buffer[..read]).into_owned();
                    let path = request.split_whitespace().nth(1).unwrap_or("").to_owned();
                    let mut own = (0..answers.len()).filter(|at| answers[*at].0 == path);
                    let (status, body) = match (own.next(), own.next()) {
                        (Some(at), Some(_)) => {
                            let (_, status, body) = answers.remove(at);
                            (status, body)
                        }
                        (Some(at), None) => (answers[at].1, answers[at].2.clone()),
                        (None, _) => (404, "404: Not Found".to_owned()),
                    };
                    let asked = if status == 429 {
                        "Retry-After: 60\r\n"
                    } else {
                        ""
                    };
                    let _ = write!(
                        stream,
                        "HTTP/1.1 {status} X\r\n{asked}Content-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                }
            });
            let proxy = opentide_cassette::Proxy::start(
                opentide_cassette::Mode::Record {
                    routes: std::collections::BTreeMap::from([
                        (RAW_HOST.to_owned(), upstream.clone()),
                        (API_HOST.to_owned(), upstream),
                    ]),
                },
                opentide_cassette::Redaction::default(),
            )
            .unwrap();
            let mut ca = tempfile::NamedTempFile::new().unwrap();
            ca.write_all(proxy.ca_pem().as_bytes()).unwrap();
            let env = Env::from_pairs(
                proxy
                    .client_env(ca.path().to_str().unwrap())
                    .iter()
                    .map(|(name, value)| (name.as_str(), value.as_str())),
            );
            Self {
                _proxy: proxy,
                _ca: ca,
                env,
            }
        }
    }

    const MANIFEST_PATH: &str = "/opentidehq/skills/main/manifest.json";
    const MANIFEST: &str = r#"{"skills": [
        {"slug": "fancy-skill", "name": "Fancy Name", "description": "Remote one"},
        {"slug": "opentide-detection-rule", "name": "Rule", "description": "Rules"}
    ]}"#;

    fn never() -> bool {
        false
    }

    fn network(env: &Env) -> Network<'_> {
        Network {
            env,
            proxy: None,
            interrupted: &never,
        }
    }

    fn data<'a>(report: &'a Report, key: &str) -> &'a Json {
        report
            .outcome
            .data
            .get(key)
            .unwrap_or_else(|| panic!("no {key} in {:?}", report.outcome.data))
    }

    #[test]
    fn a_catalogue_answer_that_is_not_2xx_is_no_catalogue() {
        // The body is a manifest: only the status says it is not one.
        let served = Catalogue::serving(&[(MANIFEST_PATH, 200, MANIFEST)]);
        let manifest = load(false, network(&served.env)).unwrap();
        assert_eq!(manifest.entries[0].slug, "fancy-skill");
        for status in [404, 500] {
            let failing = Catalogue::serving(&[(MANIFEST_PATH, status, MANIFEST)]);
            assert_eq!(
                load(false, network(&failing.env)).unwrap_err(),
                unavailable(&Failure::Status(RAW_HOST, status)),
                "{status}"
            );
            let report = discover(
                &DiscoverArgs {
                    repo: PathBuf::from("."),
                    query: None,
                    installed_only: false,
                    refresh: false,
                },
                network(&failing.env),
                80,
            );
            assert_eq!(report.outcome.exit_code, ExitCode::Failure);
            let failure = report.outcome.failure.as_ref().unwrap();
            assert_eq!(failure.code, "command_failed");
            assert!(
                failure
                    .message
                    .starts_with("Could not fetch skills catalogue")
            );
        }
    }

    #[test]
    fn a_gateways_error_is_asked_again_and_named_when_it_lasts() {
        // #4945: one lost request ended the command.
        let served = Catalogue::serving(&[
            (MANIFEST_PATH, 503, "try again"),
            (MANIFEST_PATH, 200, MANIFEST),
        ]);
        assert!(load(false, network(&served.env)).is_ok());
        let failing = Catalogue::serving(&[(MANIFEST_PATH, 503, "try again")]);
        assert_eq!(
            load(false, network(&failing.env)).unwrap_err(),
            "Could not fetch skills catalogue from opentidehq/skills@main: \
             raw.githubusercontent.com answered HTTP 503. Check network access and that the \
             skills repository is publicly reachable."
        );
        // An answer that is not a manifest is not asked for again.
        let other = Catalogue::serving(&[
            (MANIFEST_PATH, 200, "<html>sign in</html>"),
            (MANIFEST_PATH, 200, MANIFEST),
        ]);
        assert_eq!(
            load(false, network(&other.env)).unwrap_err(),
            unavailable(&Failure::Unusable("the answer is not a manifest"))
        );
    }

    #[test]
    fn a_connection_that_drops_is_made_again_a_few_times() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let proxy = format!("http://{}", listener.local_addr().unwrap());
        let made = std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0));
        let count = std::sync::Arc::clone(&made);
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                drop(stream);
            }
        });
        let env = Env::from_pairs([("HTTPS_PROXY", proxy.as_str())]);
        assert_eq!(
            load(false, network(&env)).unwrap_err(),
            unavailable(&Failure::Unreachable(RAW_HOST))
        );
        assert_eq!(
            made.load(std::sync::atomic::Ordering::SeqCst),
            1 + RetryPolicy::standard().max_retries
        );
    }

    #[test]
    fn a_wait_past_the_end_is_not_waited_for() {
        // The stand-in asks for a minute with every 429.
        let limited = Catalogue::serving(&[(MANIFEST_PATH, 429, "slow down")]);
        let started = std::time::Instant::now();
        assert_eq!(
            load(false, network(&limited.env)).unwrap_err(),
            unavailable(&Failure::Status(RAW_HOST, 429))
        );
        assert!(started.elapsed() < Duration::from_secs(5), "waited");
    }

    #[test]
    fn a_certificate_that_is_not_trusted_is_named_and_not_asked_again() {
        let served = Catalogue::serving(&[(MANIFEST_PATH, 200, MANIFEST)]);
        // The proxy reads the traffic, and its authority is not in the bundle.
        let other = Catalogue::serving(&[]);
        let env = Env::from_pairs(served.env.iter().map(|(name, value)| {
            let foreign = other.env.iter().find(|(at, _)| *at == name);
            match foreign {
                Some((_, bundle)) if name.contains("CA") || name.contains("CERT") => (name, bundle),
                _ => (name, value),
            }
        }));
        let started = std::time::Instant::now();
        assert_eq!(
            load(false, network(&env)).unwrap_err(),
            unavailable(&Failure::Untrusted(RAW_HOST))
        );
        // Sent again, it would be refused each time: 3.5 s of waits.
        assert!(started.elapsed() < Duration::from_secs(3), "sent again");
    }

    #[test]
    fn what_may_be_sent_again() {
        let dropped = TransportFailure::Unreachable {
            reason: "connection reset".into(),
        };
        let dropped = Attempt::of(RAW_HOST, &dropped);
        assert!(dropped.again);
        assert_eq!(dropped.failure, Failure::Unreachable(RAW_HOST));
        let cut = TransportFailure::Answer {
            reason: "cut short".into(),
        };
        assert!(Attempt::of(RAW_HOST, &cut).again);
        assert!(!Attempt::of(RAW_HOST, &TransportFailure::Timeout).again);
        let interrupted = Attempt::of(RAW_HOST, &TransportFailure::Cancelled);
        assert!(!interrupted.again);
        assert_eq!(interrupted.failure, Failure::Interrupted);
    }

    #[test]
    fn installed_skills_are_the_folders_with_a_skill_md() {
        let repo = tempfile::tempdir().unwrap();
        let skills = repo.path().join(".agents").join("skills");
        for slug in ["opentide-detection-rule", "fancy-skill", "no-skill-md"] {
            std::fs::create_dir_all(skills.join(slug)).unwrap();
        }
        std::fs::write(skills.join("opentide-detection-rule").join("SKILL.md"), "x").unwrap();
        std::fs::write(skills.join("fancy-skill").join("SKILL.md"), "x").unwrap();
        // A file named like a skill is not one.
        std::fs::write(skills.join("loose-file"), "x").unwrap();
        assert_eq!(
            installed(repo.path()),
            ["fancy-skill", "opentide-detection-rule"]
        );
        assert!(installed(&repo.path().join("missing")).is_empty());

        let served = Catalogue::serving(&[(MANIFEST_PATH, 200, MANIFEST)]);
        let report = discover(
            &DiscoverArgs {
                repo: repo.path().to_path_buf(),
                query: None,
                installed_only: true,
                refresh: false,
            },
            network(&served.env),
            80,
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        let Json::Array(listed) = data(&report, "skills") else {
            panic!("skills is not a list")
        };
        let slugs: Vec<&Json> = listed
            .iter()
            .filter_map(|entry| entry.get("slug"))
            .collect();
        assert_eq!(
            slugs,
            [
                &Json::str("fancy-skill"),
                &Json::str("opentide-detection-rule")
            ]
        );
        assert!(
            listed
                .iter()
                .all(|entry| entry.get("installed") == Some(&Json::Bool(true)))
        );
        assert_eq!(
            report.outcome.summary,
            Object::from([
                ("skills".to_owned(), Json::Int(2)),
                ("installed".to_owned(), Json::Int(2))
            ])
        );

        // `show` of an installed skill says so and offers no install.
        let shown = show(
            "fancy-skill",
            repo.path(),
            false,
            network(&served.env),
            true,
        );
        assert_eq!(
            data(&shown, "skill").get("installed"),
            Some(&Json::Bool(true))
        );
        assert_eq!(
            shown.body.len(),
            1,
            "no install hint for an installed skill"
        );
        let elsewhere = tempfile::tempdir().unwrap();
        let missing = show(
            "fancy-skill",
            elsewhere.path(),
            false,
            network(&served.env),
            true,
        );
        assert_eq!(
            data(&missing, "skill").get("installed"),
            Some(&Json::Bool(false))
        );
        assert_eq!(missing.body.len(), 2);
    }

    #[test]
    fn show_finds_a_skill_by_its_display_name() {
        let served = Catalogue::serving(&[(MANIFEST_PATH, 200, MANIFEST)]);
        let repo = tempfile::tempdir().unwrap();
        for name in ["Fancy Name", " fancy name ", "FANCY-SKILL"] {
            let report = show(name, repo.path(), false, network(&served.env), true);
            assert_eq!(report.outcome.exit_code, ExitCode::Success, "{name}");
            assert_eq!(
                data(&report, "skill").get("slug"),
                Some(&Json::str("fancy-skill")),
                "{name}"
            );
        }
        let report = show("Fancy", repo.path(), false, network(&served.env), true);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    }

    #[derive(Clone, Default)]
    struct Logged(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);

    impl std::io::Write for Logged {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    /// The log lines `run` writes as JSON, `debug` ones with them when asked.
    pub(crate) fn logged(debug: bool, run: impl FnOnce()) -> String {
        let buffer = Logged::default();
        let sink: crate::logging::Sink = std::sync::Arc::new(std::sync::Mutex::new(buffer.clone()));
        let config = crate::logging::Config {
            debug,
            quiet: false,
            json_lines: true,
            colour: crate::render::text::Colour::None,
        };
        let redactor = crate::redact::Redactor::new(Vec::new(), Vec::new());
        let layer = crate::logging::LogLayer::new(config, sink, redactor, || "t".to_owned());
        tracing::subscriber::with_default(crate::logging::subscriber(layer), run);
        String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap()
    }
    #[test]
    fn a_networks_debug_form_hides_the_proxy() {
        let env = Env::default();
        let network = Network {
            env: &env,
            proxy: Some("http://ana:hunter2@proxy:8080"),
            interrupted: &never,
        };
        assert_eq!(
            format!("{network:?}"),
            "Network { proxy: Some(\"***\"), .. }"
        );
    }

    #[test]
    fn a_rejected_source_or_ref_falls_back_and_is_logged() {
        let mut manifest = None;
        let log = logged(false, || {
            manifest = Some(parsed(r#"{"source": " evil/skills ", "ref": "../x"}"#));
        });
        let manifest = manifest.unwrap();
        assert_eq!(
            (manifest.source.as_str(), manifest.git_ref.as_str()),
            (DEFAULT_SOURCE, "main")
        );
        assert_eq!(
            log,
            "{\"source\":\"evil/skills\",\"fallback\":\"opentidehq/skills\",\
             \"event\":\"skills_manifest_source_rejected\",\"level\":\"warning\",\"timestamp\":\"t\"}\n\
             {\"ref\":\"../x\",\"fallback\":\"main\",\"event\":\"skills_manifest_ref_rejected\",\
             \"level\":\"warning\",\"timestamp\":\"t\"}\n"
        );
        // A ref of spaces only is no ref.
        assert_eq!(parsed(r#"{"ref": "  "}"#).git_ref, "main");
    }

    #[test]
    fn a_tree_is_never_asked_for_a_ref_outside_the_repository() {
        let env = Env::from_pairs([("HTTPS_PROXY", "http://127.0.0.1:9")]);
        let mut read = None;
        let log = logged(false, || read = Some(fetch_tree("../main", network(&env))));
        assert_eq!(
            read.unwrap(),
            Err(Failure::Unusable("a ref outside the repository is named"))
        );
        assert_eq!(
            log,
            "{\"source\":\"opentidehq/skills\",\"ref\":\"../main\",\
             \"event\":\"skills_tree_url_rejected\",\"level\":\"warning\",\"timestamp\":\"t\"}\n"
        );
    }

    #[test]
    fn a_file_list_that_is_cut_short_or_no_list_is_refused() {
        const TREE: &str = "/repos/opentidehq/skills/git/trees/main?recursive=1";
        let cases = [
            (
                r#"{"truncated": true, "tree": [{"type": "blob", "path": "a"}]}"#,
                Err(Failure::Unusable("GitHub cut the list of files short")),
            ),
            (
                r#"{"message": "Not Found"}"#,
                Err(Failure::Unusable("the answer is not a list of files")),
            ),
            (
                r#"{"truncated": false, "tree": [{"type": "tree", "path": "d"}, {"type": "blob", "path": "d/é"}]}"#,
                Ok(vec!["d/é".to_owned()]),
            ),
        ];
        for (body, expected) in cases {
            let served = Catalogue::serving(&[(TREE, 200, body)]);
            assert_eq!(fetch_tree("main", network(&served.env)), expected, "{body}");
        }
    }

    #[test]
    fn a_proxy_that_is_no_url_is_named_as_the_reason() {
        let env = Env::default();
        let message = load(
            false,
            Network {
                env: &env,
                proxy: Some("http://[proxy"),
                interrupted: &never,
            },
        )
        .unwrap_err();
        assert_eq!(
            message,
            unavailable(&Failure::Setup(
                "the proxy is not a proxy URL: invalid IPv6 address".into()
            ))
        );
    }

    #[test]
    fn ctrl_c_during_the_wait_to_ask_again_stops_the_read() {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let proxy = format!("http://{}", listener.local_addr().unwrap());
        let made = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let dropped = std::sync::Arc::clone(&made);
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                drop(stream);
                dropped.store(true, std::sync::atomic::Ordering::SeqCst);
            }
        });
        let env = Env::from_pairs([("HTTPS_PROXY", proxy.as_str())]);
        let pressed = || made.load(std::sync::atomic::Ordering::SeqCst);
        let network = Network {
            env: &env,
            proxy: None,
            interrupted: &pressed,
        };
        assert_eq!(
            fetch_file("manifest.json", "main", network),
            Err(Failure::Interrupted)
        );
    }

    #[test]
    fn each_failure_says_what_happened() {
        assert_eq!(
            Failure::TimedOut(RAW_HOST).to_string(),
            "no answer from raw.githubusercontent.com in time"
        );
        assert_eq!(
            Failure::Setup("the CA bundle does not read".into()).to_string(),
            "the CA bundle does not read"
        );
    }
}

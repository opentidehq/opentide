//! The layering of the configuration files: the bundled defaults, then the workspace's
//! `.opentide/configurations/`, then the parent instance's; each layer merged
//! onto the ones before ([`super::merge::merge_layers`]).
//!
//! A folder's files are read this way: each `.toml` file at
//! the top (but `sharing.toml`, which merges block by block,
//! [`super::sharing`], and `backtest.toml` and `exclusions.toml`, whose arrays
//! merge by name and whole, [`super::backtest`], [`super::exclusions`]) under its name without `.toml`, and each folder at the
//! top that is not hidden (`.x`) or private (`__x`) as a table of its
//! `.toml` files by stem. `systems`, the name 0.x used, is read as an alias
//! of `platforms`: a layer's `systems` table merges into `platforms`, and the
//! resolved tree holds only `platforms` (#1996). Which platforms are on is
//! read only through [`platform_enabled`] and
//! [`Resolved::enabled_platforms`].
//!
//! Resolution happens once per run: every file is parsed once
//! ([`Resolved::parsed`] counts them), and every consumer reads the
//! [`Resolved`] tree.

use super::merge::{empty, merge_layers};
use super::{bundled, checks, exclusions, lint, toml};
use crate::node::Mark;
use crate::platforms::PlatformId;
use crate::tree::{Builder, Node, NodeRef, Scalar, Value};

/// A configuration folder, as the host read it: every file directly in it or
/// in a folder directly under it, by its path relative to the folder
/// (`deployment.toml`, `platforms/splunk.toml`), and every folder directly
/// under it (`platforms`), so that an empty one counts.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Folder {
    /// Where the folder is, for messages (`<workspace>/.opentide/configurations`).
    pub path: String,
    /// `(relative path, text)`.
    pub files: Vec<(String, String)>,
    /// The folders directly under it, by name.
    pub folders: Vec<String>,
}

impl Folder {
    /// The bundled folder.
    pub fn bundled() -> Self {
        let mut folders: Vec<String> = Vec::new();
        for (path, _) in bundled::FILES {
            if let Some((folder, _)) = path.split_once('/')
                && !folders.iter().any(|seen| seen == folder)
            {
                folders.push(folder.to_owned());
            }
        }
        Self {
            path: "opentide/data/configurations".to_owned(),
            files: bundled::FILES
                .iter()
                .map(|(path, text)| ((*path).to_owned(), text().to_owned()))
                .collect(),
            folders,
        }
    }

    fn has_file(&self, name: &str) -> bool {
        self.files.iter().any(|(path, _)| path == name)
    }

    fn has_entry(&self, name: &str) -> bool {
        self.has_file(name) || self.folders.iter().any(|folder| folder == name)
    }
}

/// The folders a workspace's configuration resolves from.
#[derive(Debug, Clone, Default)]
pub struct Instance<'a> {
    /// `<workspace>/.opentide/configurations`, when it exists.
    pub workspace: Option<&'a Folder>,
    /// `<workspace>/../.opentide/configurations`, when it exists and is not
    /// the workspace's own.
    pub parent: Option<&'a Folder>,
    /// Leave [`Self::parent`] out, retired entries included: set it whenever
    /// `OPENTIDE_TIDE_WORKSPACE` is set (generation sets it).
    pub skip_parent: bool,
}

/// Why a workspace's configuration does not resolve; every command stops
/// on it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolveError {
    /// A file is not TOML (`config_parse`).
    Parse {
        /// The file.
        path: String,
        /// What is wrong.
        message: String,
        /// Where, from 1.
        line: Option<usize>,
        /// Where, from 1, in code points.
        column: Option<usize>,
    },
    /// A file or folder opentide no longer reads (`retired_configuration_file`).
    Retired {
        /// The entry.
        path: String,
        /// What replaces it.
        message: String,
    },
    /// A retired proxy setting.
    Proxy(String),
    /// The layers could not be merged into one tree: what the builder said
    /// (more than a tree's `u32` indexes hold).
    Merge(String),
}

impl ResolveError {
    /// The diagnostic code; a retired proxy setting and a merge that failed
    /// have none (the configuration is invalid), and the message says what
    /// is wrong.
    // unproved(pending #5282)
    pub fn code(&self) -> Option<&'static str> {
        match self {
            Self::Parse { path, .. } if path.ends_with("/lint.toml") => {
                Some(super::codes::LINT_INVALID_VALUE)
            }
            Self::Parse { .. } => Some(super::codes::CONFIG_PARSE),
            Self::Retired { .. } => Some(super::codes::RETIRED_CONFIGURATION_FILE),
            Self::Proxy(_) | Self::Merge(_) => None,
        }
    }

    /// What is wrong with a file that is not TOML, what replaces a retired
    /// file, what to do about a retired proxy setting, or why the layers did
    /// not merge.
    pub fn message(&self) -> &str {
        match self {
            Self::Parse { message, .. }
            | Self::Retired { message, .. }
            | Self::Proxy(message)
            | Self::Merge(message) => message,
        }
    }
}

/// The error of layers the builder could not merge into one tree.
pub(crate) fn merge_error(error: crate::tree::BuildError) -> ResolveError {
    ResolveError::Merge(format!(
        "The configuration layers could not be merged: {error}."
    ))
}

/// A resolved configuration: one table per file (`deployment`,
/// `platforms.splunk`, ...).
#[derive(Debug, Clone)]
pub struct Resolved {
    /// The merged tree.
    pub tree: NodeRef,
    /// How many TOML documents resolution parsed: one per file read.
    pub parsed: usize,
    /// `exclusions.toml` across the folders: its arrays merge by name, so it
    /// is not in the tree. A fault in it never stops resolution; `validate`
    /// and the compile report it.
    pub exclusions: std::sync::Arc<exclusions::WorkspaceExclusions>,
    /// The `lint` table of each folder that has one, in order: `lint.toml` is
    /// checked file by file, and its `[[overrides]]` merge by name, which the
    /// tree does not show.
    pub lint_layers: std::sync::Arc<lint::Layers>,
    /// The event source of each rule in the Sysdig tenants' snapshots, which
    /// says what the exclusions of a tuning can compile to. Resolution reads
    /// no snapshot: the workspace that has the files sets it.
    pub sysdig_rule_sources: std::sync::Arc<opentide_core::sysdig::RuleSources>,
}

impl Resolved {
    /// The table of `key` (`deployment`, `platforms`), if any.
    pub fn get(&self, key: &str) -> Option<Node<'_>> {
        self.tree.node().get(key)
    }

    /// `lint.toml` across the folders, its conditions checked against the
    /// workspace's tenants and statuses.
    ///
    /// # Errors
    ///
    /// The first fault of a layer.
    pub fn lint_config(&self) -> Result<lint::LintConfig, lint::LintConfigError> {
        self.lint_layers
            .config(self.get("lint"), &self.lint_names())
    }

    /// The names of this configuration that `lint.toml` may use.
    // unproved(pending #5282)
    pub fn lint_names(&self) -> lint::Names {
        let tenants = self.platforms().map(|platforms| {
            let Value::Map(entries) = platforms.value() else {
                return std::collections::BTreeSet::new();
            };
            entries
                .iter()
                .filter_map(|entry| entry.value.get("tenants")?.items())
                .flatten()
                .filter_map(|tenant| Some(tenant.get("name")?.as_str()?.to_owned()))
                .collect()
        });
        let statuses = self
            .get("deployment")
            .map(|deployment| checks::status_names(deployment).into_iter().collect());
        lint::Names { tenants, statuses }
    }

    /// The tree as JSON ([`super::merge::to_json`]).
    pub fn to_json(&self) -> serde_json::Value {
        super::merge::to_json(self.tree.node())
    }

    /// `validate --check configuration`'s findings ([`checks::workspace_issues`]).
    pub fn issues(&self) -> Vec<super::Finding> {
        checks::workspace_issues(self.tree.node())
    }

    /// [`Resolved::issues`], each with the key of its file and its message
    /// without the place ([`checks::document_issues`]).
    pub fn document_issues(&self) -> Vec<(String, super::Finding)> {
        checks::document_issues(self.tree.node())
    }

    /// The `platforms` table: every platform's merged configuration, by
    /// identifier (the 0.x `systems` merged in).
    pub fn platforms(&self) -> Option<Node<'_>> {
        self.get("platforms")
    }

    /// Whether the configuration enables the platform `id`, built in or a
    /// plugin's ([`platform_enabled`]).
    pub fn platform_enabled(&self, id: &str) -> bool {
        platform_enabled(self.platforms(), id)
    }

    /// The built-in platforms the configuration enables, in
    /// [`crate::platforms::PLATFORMS`]' order: what `deploy`, `doctor`,
    /// `info` and the MCP server call "enabled".
    pub fn enabled_platforms(&self) -> Vec<PlatformId> {
        enabled_platforms(self.platforms())
    }

    /// Every platform the configuration enables, built in or not, in the
    /// configuration's order.
    pub fn enabled_platform_ids(&self) -> Vec<String> {
        enabled_platform_ids(self.platforms())
    }
}

/// Whether the resolved `platforms` table enables the platform `id`: its
/// `platforms.<id>.platform.enabled` is the boolean `true`. The string
/// `"true"`, or an `enabled` anywhere else (directly under
/// `platforms.<id>`), does not count. This is the one rule every command
/// uses (#1935).
pub fn platform_enabled(platforms: Option<Node<'_>>, id: &str) -> bool {
    platforms
        .and_then(|platforms| platforms.get(id))
        .is_some_and(|table| table_enables(table))
}

/// The built-in platforms the resolved `platforms` table enables
/// ([`platform_enabled`]), in [`crate::platforms::PLATFORMS`]' order.
pub fn enabled_platforms(platforms: Option<Node<'_>>) -> Vec<PlatformId> {
    PlatformId::ALL
        .into_iter()
        .filter(|id| platform_enabled(platforms, id.as_str()))
        .collect()
}

/// Every platform the resolved `platforms` table enables
/// ([`platform_enabled`]), built in or a plugin's, in the table's order.
pub fn enabled_platform_ids(platforms: Option<Node<'_>>) -> Vec<String> {
    let Some(Value::Map(entries)) = platforms.map(Node::value) else {
        return Vec::new();
    };
    entries
        .iter()
        .filter(|entry| table_enables(entry.value))
        .map(|entry| entry.key.to_string())
        .collect()
}

/// Whether the text of one platform's file (`platforms/<id>.toml`) enables
/// its platform, for a reader of a single file: the rule of
/// [`platform_enabled`], on TOML as TOML allows it to be written.
///
/// # Errors
///
/// `text` is not TOML: whether it enables the platform is not known.
pub fn file_enables(text: &str) -> Result<bool, toml::ParseError> {
    toml::parse(text).map(|file| table_enables(file.node()))
}

/// Whether one platform's table has `[platform] enabled = true`.
fn table_enables(table: Node<'_>) -> bool {
    matches!(
        table
            .get("platform")
            .and_then(|block| block.get("enabled"))
            .map(Node::value),
        Some(Value::Bool(true))
    )
}

/// A table of `entries`, each value shared, every key and the table at
/// [`Mark::default`].
fn table(entries: &[(String, NodeRef)]) -> NodeRef {
    let mut builder = Builder::new();
    builder.at(Mark::default()).map();
    for (key, value) in entries {
        builder.scalar(Scalar::Str(key)).graft(value.node());
    }
    builder.end();
    // Keys and values alternate in one mapping, so the builder makes a tree.
    builder.finish().unwrap_or_else(|_| empty())
}

/// The name less its last suffix; a dotfile keeps its name.
fn stem(name: &str) -> &str {
    match name.rsplit_once('.') {
        Some(("", _)) | None => name,
        Some((stem, _)) => stem,
    }
}

fn parse(
    folder: &Folder,
    relative: &str,
    text: &str,
    parsed: &mut usize,
) -> Result<NodeRef, ResolveError> {
    *parsed += 1;
    toml::parse(text).map_err(|error| ResolveError::Parse {
        path: format!("{}/{relative}", folder.path),
        message: error.message,
        line: error.line,
        column: error.column,
    })
}

/// A folder's documents.
fn fetch(folder: &Folder, parsed: &mut usize) -> Result<NodeRef, ResolveError> {
    let mut names: Vec<&str> = folder
        .files
        .iter()
        .filter(|(path, _)| !path.contains('/'))
        .map(|(path, _)| path.as_str())
        .chain(folder.folders.iter().map(String::as_str))
        .collect();
    names.sort_unstable();
    names.dedup();
    let mut entries: Vec<(String, NodeRef)> = Vec::new();
    // A key read twice (`platforms.toml` after the folder `platforms`) takes
    // the later entry in name order.
    let mut put = |key: &str, node: NodeRef| match entries.iter_mut().find(|(seen, _)| seen == key)
    {
        Some((_, existing)) => *existing = node,
        None => entries.push((key.to_owned(), node)),
    };
    for name in names {
        if let Some((_, text)) = folder.files.iter().find(|(path, _)| path == name) {
            if !checks::is_toml(name) || checks::READ_BY_OWN_LAYERING.contains(&name) {
                continue;
            }
            let key = name.strip_suffix(".toml").unwrap_or(name);
            put(key, parse(folder, name, text, parsed)?);
            continue;
        }
        if name.starts_with('.') || name.starts_with("__") {
            continue;
        }
        let prefix = format!("{name}/");
        let mut nested: Vec<(&str, &str)> = folder
            .files
            .iter()
            .filter_map(|(path, text)| {
                let file = path.strip_prefix(&prefix)?;
                // 1.3.0's `platforms/sysdig-falco.toml` is never read: its
                // entries belong in `platforms/sysdig.toml`, and the file is
                // refused (`sysdig_falco_file_moved`) by their reader (#3560).
                let moved = path == checks::MOVED_FALCO_FILE_KEY;
                (!moved && !file.contains('/') && checks::is_toml(file))
                    .then_some((file, text.as_str()))
            })
            .collect();
        nested.sort_unstable_by_key(|(file, _)| *file);
        let mut tables = Vec::new();
        for (file, text) in nested {
            let document = parse(folder, &format!("{prefix}{file}"), text, parsed)?;
            tables.push((stem(file).to_owned(), document));
        }
        put(name, table(&tables));
    }
    Ok(table(&entries))
}

fn reject_retired(folder: &Folder) -> Result<(), ResolveError> {
    for (name, replacement) in checks::RETIRED_CONFIGURATIONS {
        if folder.has_entry(name) {
            return Err(ResolveError::Retired {
                path: format!("{}/{name}", folder.path),
                message: format!("{name} is not read by opentide: {replacement}."),
            });
        }
    }
    Ok(())
}

/// A layer as the tables [`merge_layers`] merges, one per key in the layer's
/// order: `systems` is the same table as `platforms`.
fn layer_tables(layer: Node<'_>, into: &mut Vec<NodeRef>) {
    let Value::Map(entries) = layer.value() else {
        return;
    };
    for entry in entries {
        let key = match entry.key.as_str() {
            Some("systems") => "platforms",
            Some(key) => key,
            None => continue,
        };
        into.push(table(&[(key.to_owned(), entry.value.to_ref())]));
    }
}

/// Resolves the configuration of a workspace: the bundled folder, then
/// `instance`'s folders.
///
/// # Errors
///
/// A [`ResolveError`]: a file that is not TOML, a retired file or folder, a
/// retired proxy setting.
// unproved(pending #5282)
pub fn resolve(instance: &Instance<'_>) -> Result<Resolved, ResolveError> {
    let mut parsed = 0;
    let bundled = fetch(&Folder::bundled(), &mut parsed)?;
    let mut layers = Vec::new();
    let mut lint_layers = lint::Layers::default();
    let mut keep_lint = |layer: &NodeRef| {
        lint_layers
            .0
            .extend(layer.node().get("lint").map(|table| table.to_ref()));
    };
    keep_lint(&bundled);
    if bundled.node().get("platforms").is_none() {
        layers.push(table(&[("platforms".to_owned(), empty())]));
    }
    if let Some(workspace) = instance.workspace {
        reject_retired(workspace)?;
        let layer = fetch(workspace, &mut parsed)?;
        keep_lint(&layer);
        layer_tables(layer.node(), &mut layers);
    }
    if let Some(parent) = instance.parent.filter(|_| !instance.skip_parent) {
        reject_retired(parent)?;
        let layer = fetch(parent, &mut parsed)?;
        keep_lint(&layer);
        layer_tables(layer.node(), &mut layers);
    }
    let unified =
        merge_layers(std::iter::once(bundled.node()).chain(layers.iter().map(NodeRef::node)))
            .map_err(merge_error)?;
    reject_retired_proxy(unified.node())?;
    let exclusions = exclusions::of_folders(
        instance
            .workspace
            .into_iter()
            .chain(instance.parent.filter(|_| !instance.skip_parent)),
    );
    Ok(Resolved {
        tree: unified,
        parsed,
        exclusions: std::sync::Arc::new(exclusions),
        lint_layers: std::sync::Arc::new(lint_layers),
        sysdig_rule_sources: std::sync::Arc::default(),
    })
}

fn reject_retired_proxy(unified: Node<'_>) -> Result<(), ResolveError> {
    let message = "Pass the proxy URL with `opentide --proxy http://[user:pass@]host:port`.";
    if let Some(deployment) = unified.get("deployment")
        && matches!(deployment.value(), Value::Map(_))
        && deployment.get("proxy").is_some()
    {
        return Err(ResolveError::Proxy(format!(
            "deployment.toml [proxy] is retired. {message}"
        )));
    }
    if let Some(cve) = unified.get("documentation").and_then(|doc| doc.get("cve"))
        && matches!(cve.value(), Value::Map(_))
        && cve.get("proxy").is_some()
    {
        return Err(ResolveError::Proxy(format!(
            "[cve].proxy is retired. {message}"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder(files: &[(&str, &str)], folders: &[&str]) -> Folder {
        Folder {
            path: "/w/.opentide/configurations".to_owned(),
            files: files
                .iter()
                .map(|(path, text)| ((*path).to_owned(), (*text).to_owned()))
                .collect(),
            folders: folders.iter().map(|name| (*name).to_owned()).collect(),
        }
    }

    /// The bundled files with a layering of their own (`exclusions.toml` has
    /// none bundled).
    fn bundled_read_apart() -> usize {
        bundled::FILES
            .iter()
            .filter(|(name, _)| checks::READ_BY_OWN_LAYERING.contains(name))
            .count()
    }

    #[test]
    fn exclusions_merge_by_name_from_the_workspace_then_the_parent() {
        let entry = |name: &str, owner: &str| {
            format!(
                "[[exclusions]]\nname = \"{name}\"\nreason = \"r\"\nowner = \"{owner}\"\n\
                 expires = 2999-01-01\n[exclusions.conditions]\nflags = [\"f\"]\n\
                 [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"a\"\n"
            )
        };
        let own = entry("shared", "workspace") + &entry("own", "workspace");
        let above = entry("shared", "parent");
        let workspace = folder(&[("exclusions.toml", own.as_str())], &[]);
        let parent = folder(&[("exclusions.toml", above.as_str())], &[]);
        let resolved = resolve(&Instance {
            workspace: Some(&workspace),
            parent: Some(&parent),
            skip_parent: false,
        })
        .unwrap();
        let entries: Vec<(&str, &str)> = resolved
            .exclusions
            .entries
            .iter()
            .map(|entry| (entry.name.as_str(), entry.owner.as_str()))
            .collect();
        assert_eq!(entries, [("shared", "parent"), ("own", "workspace")]);
        assert!(resolved.get("exclusions").is_none());
    }

    #[test]
    fn the_bundled_folder_resolves_with_platforms_once() {
        let resolved = resolve(&Instance::default()).unwrap();
        let json = resolved.to_json();
        assert!(json.get("systems").is_none());
        assert!(json["platforms"]["splunk"].is_object());
        assert!(json.get("sharing").is_none());
        assert!(json.get("backtest").is_none());
        // Every file but those with a layering of their own.
        assert_eq!(resolved.parsed, bundled::FILES.len() - bundled_read_apart());
    }

    /// The resolved configuration of a workspace folder holding `files`.
    fn resolved(files: &[(&str, &str)], folders: &[&str]) -> Resolved {
        let workspace = folder(files, folders);
        resolve(&Instance {
            workspace: Some(&workspace),
            ..Instance::default()
        })
        .unwrap()
    }

    /// Every way TOML writes `platform.enabled = true` enables the platform,
    /// as it does for the commands that read the whole configuration; another
    /// table's `enabled`, another type or text that is not TOML does not.
    #[test]
    fn a_platform_file_enables_its_platform_however_toml_writes_it() {
        for text in [
            "[platform]\nenabled = true\n",
            "[platform]\nenabled = true # production\n",
            "[platform] # production\nenabled=true\n",
            "[platform]\r\n  enabled = true\r\n",
            "[ platform ]\n\t\"enabled\" = true",
            "platform.enabled = true\n",
            "platform = { name = \"x\", enabled = true }\n",
            "[[lists]]\nenabled = false\n[platform]\nenabled = true\n[[tenants]]\n",
        ] {
            assert_eq!(file_enables(text), Ok(true), "{text:?}");
            let resolved = resolved(&[("platforms/splunk.toml", text)], &["platforms"]);
            assert!(resolved.platform_enabled("splunk"), "{text:?}");
        }
        for text in [
            "",
            "enabled = true\n",
            "[platform]\nenabled = false # true\n",
            "[platform]\n# enabled = true\n",
            "[platform]\nenabled = \"true\"\n",
            "[platform]\nname = \"\"\"\nenabled = true\n\"\"\"\n",
            // An entry's `enabled` is not the platform's (#3560).
            "[platform]\nenabled = false\n[[macros]]\nname = \"m\"\nenabled = true\n",
        ] {
            assert_eq!(file_enables(text), Ok(false), "{text:?}");
        }
        let error = file_enables("[platform]\nenabled = True\n").unwrap_err();
        assert_eq!(error.line, Some(2));
    }

    /// A configuration written with the 0.x `systems` key and one written
    /// with `platforms` enable the same platforms (#1935).
    #[test]
    fn systems_and_platforms_enable_the_same_platforms() {
        let by_systems = resolved(
            &[(
                "systems.toml",
                "[splunk.platform]\nenabled = true\n[acme.platform]\nenabled = true\n\
                 [elastic.platform]\nenabled = \"true\"\n[sysdig]\nenabled = true\n",
            )],
            &[],
        );
        let by_platforms = resolved(
            &[
                ("platforms/splunk.toml", "[platform]\nenabled = true\n"),
                ("platforms/acme.toml", "[platform]\nenabled = true\n"),
                ("platforms/elastic.toml", "[platform]\nenabled = \"true\"\n"),
                ("platforms/sysdig.toml", "enabled = true\n"),
            ],
            &["platforms"],
        );
        for resolved in [&by_systems, &by_platforms] {
            // `systems` is an input alias only: the tree holds `platforms`.
            let json = resolved.to_json();
            assert!(json.get("systems").is_none());
            assert_eq!(json["platforms"]["splunk"]["platform"]["enabled"], true);
            assert_eq!(resolved.enabled_platforms(), [PlatformId::Splunk]);
            assert!(resolved.platform_enabled("acme"));
            assert!(!resolved.platform_enabled("elastic"));
            assert!(!resolved.platform_enabled("sysdig"));
            assert!(!resolved.platform_enabled("é😀"));
            let mut ids = resolved.enabled_platform_ids();
            ids.sort();
            assert_eq!(ids, ["acme", "splunk"]);
        }
    }

    #[test]
    fn nothing_is_enabled_without_a_platforms_table() {
        assert!(enabled_platforms(None).is_empty());
        assert!(enabled_platform_ids(None).is_empty());
        assert!(!platform_enabled(None, "splunk"));
        assert!(
            resolve(&Instance::default())
                .unwrap()
                .enabled_platforms()
                .is_empty()
        );
    }

    #[test]
    fn workspace_then_parent_win_and_each_file_is_parsed_once() {
        let workspace = folder(
            &[
                ("deployment.toml", "default_responders = \"soc\"\n"),
                ("platforms/splunk.toml", "[platform]\nenabled = true\n"),
                ("notes.txt", "x"),
            ],
            &["platforms", ".hidden", "empty"],
        );
        let parent = folder(
            &[("deployment.toml", "default_responders = \"cert\"\n")],
            &[],
        );
        let resolved = resolve(&Instance {
            workspace: Some(&workspace),
            parent: Some(&parent),
            skip_parent: false,
        })
        .unwrap();
        let json = resolved.to_json();
        assert_eq!(json["deployment"]["default_responders"], "cert");
        assert_eq!(json["platforms"]["splunk"]["platform"]["enabled"], true);
        assert!(json.get("systems").is_none());
        assert_eq!(json["empty"], serde_json::json!({}));
        assert!(json.get(".hidden").is_none());
        assert_eq!(
            resolved.parsed,
            bundled::FILES.len() - bundled_read_apart() + 3
        );
    }

    #[test]
    fn a_file_replaces_the_folder_of_its_name() {
        // `platforms.toml` sorts after `platforms`: the file wins, and the
        // folder's `enabled = true` is not merged.
        let workspace = folder(
            &[
                ("platforms.toml", "[splunk]\nx = 1\n"),
                ("platforms/splunk.toml", "[platform]\nenabled = true\n"),
            ],
            &["platforms"],
        );
        let resolved = resolve(&Instance {
            workspace: Some(&workspace),
            ..Instance::default()
        })
        .unwrap();
        let json = resolved.to_json();
        assert_eq!(json["platforms"]["splunk"]["x"], 1);
        assert_eq!(json["platforms"]["splunk"]["platform"]["enabled"], false);
        let layer = fetch(&workspace, &mut 0).unwrap();
        let Value::Map(entries) = layer.node().value() else {
            panic!("a table");
        };
        let keys: Vec<_> = entries.iter().map(|entry| entry.key.as_str()).collect();
        assert_eq!(keys, [Some("platforms")]);
    }

    #[test]
    fn skip_parent_leaves_the_parent_out() {
        let workspace = folder(
            &[("deployment.toml", "default_responders = \"soc\"\n")],
            &[],
        );
        let parent = folder(
            &[
                ("deployment.toml", "default_responders = \"cert\"\n"),
                ("global.toml", ""),
            ],
            &[],
        );
        let skipped = resolve(&Instance {
            workspace: Some(&workspace),
            parent: Some(&parent),
            skip_parent: true,
        })
        .unwrap()
        .to_json();
        assert_eq!(skipped["deployment"]["default_responders"], "soc");
        // Without the flag the parent is read, its retired entry included.
        let error = resolve(&Instance {
            workspace: Some(&workspace),
            parent: Some(&parent),
            skip_parent: false,
        })
        .unwrap_err();
        assert_eq!(error.code(), Some("retired_configuration_file"));
    }

    #[test]
    fn retired_entries_and_proxies_stop_resolution() {
        let workspace = folder(&[("global.toml", "")], &[]);
        let error = resolve(&Instance {
            workspace: Some(&workspace),
            ..Instance::default()
        })
        .unwrap_err();
        assert_eq!(error.code(), Some("retired_configuration_file"));
        let systems = folder(&[], &["systems"]);
        assert!(matches!(
            resolve(&Instance {
                workspace: Some(&systems),
                ..Instance::default()
            }),
            Err(ResolveError::Retired { .. })
        ));
        let proxy = folder(&[("deployment.toml", "[proxy]\nurl = \"x\"\n")], &[]);
        assert!(matches!(
            resolve(&Instance {
                workspace: Some(&proxy),
                ..Instance::default()
            }),
            Err(ResolveError::Proxy(_))
        ));
        let broken = folder(&[("paths.toml", "x = = 1\n")], &[]);
        assert!(matches!(
            resolve(&Instance {
                workspace: Some(&broken),
                ..Instance::default()
            }),
            Err(ResolveError::Parse { line: Some(1), .. })
        ));
    }

    #[test]
    fn a_lint_toml_that_does_not_parse_has_its_own_code() {
        for (file, code) in [
            ("lint.toml", "lint_invalid_value"),
            ("paths.toml", super::super::codes::CONFIG_PARSE),
        ] {
            let broken = folder(&[(file, "x = = 1\n")], &[]);
            let error = resolve(&Instance {
                workspace: Some(&broken),
                ..Instance::default()
            })
            .unwrap_err();
            assert_eq!(error.code(), Some(code), "{file}");
        }
    }

    #[test]
    fn the_bundled_folder_names_each_folder_once() {
        // #1614: every bundled platform file sits in one folder.
        assert_eq!(Folder::bundled().folders, ["platforms"]);
    }

    #[test]
    fn a_folder_reads_only_its_own_toml_files() {
        // #1614: a file of another type, and one in a folder below, are not
        // read (neither would parse).
        let workspace = folder(
            &[
                ("platforms/splunk.toml", "[platform]\nenabled = true\n"),
                ("platforms/notes.md", "x = = 1\n"),
                ("platforms/old/splunk.toml", "x = = 1\n"),
            ],
            &["platforms"],
        );
        let resolved = resolve(&Instance {
            workspace: Some(&workspace),
            ..Instance::default()
        })
        .unwrap();
        let json = resolved.to_json();
        assert_eq!(json["platforms"]["splunk"]["platform"]["enabled"], true);
        assert!(json["platforms"].get("notes").is_none());
        assert!(json["platforms"].get("old").is_none());
    }

    #[test]
    fn each_error_carries_its_message() {
        // #1614
        let resolve_in = |workspace: &Folder| {
            resolve(&Instance {
                workspace: Some(workspace),
                ..Instance::default()
            })
            .unwrap_err()
        };
        let retired = resolve_in(&folder(&[("global.toml", "")], &[]));
        assert!(
            retired
                .message()
                .starts_with("global.toml is not read by opentide: "),
            "{}",
            retired.message()
        );
        assert_eq!(
            ResolveError::Proxy("set it here".to_owned()).message(),
            "set it here"
        );
        let broken = resolve_in(&folder(&[("paths.toml", "x = = 1\n")], &[]));
        let ResolveError::Parse { message, .. } = &broken else {
            panic!("{broken:?}");
        };
        assert!(!message.is_empty());
        assert_eq!(broken.message(), message);
    }
}

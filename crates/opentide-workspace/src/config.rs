//! The configuration, resolved once per run.
//!
//! The host's part of UC-1.5: it reads the configuration folders through the
//! [`FileSystem`], hands them to `opentide_schema::configuration::resolve`,
//! checks `paths.toml` against its model, and works out the object folders.
//! The result is immutable and shared ([`std::sync::Arc`]) by everything that
//! reads the workspace.

use std::io;
use std::path::{Path, PathBuf};

use opentide_schema::configuration::codes;
use opentide_schema::configuration::models::PathsConfiguration;
use opentide_schema::configuration::resolve::{Folder, Instance, ResolveError, Resolved, resolve};
use opentide_schema::from_node::Context;
use opentide_schema::tree::Node;
use opentide_schema::{FromNode, Surface};

use crate::fs::{EntryKind, FileSystem};
use crate::root::{OPENTIDE_DIR, Roots};

/// Families the registry never scans (`RegistryBuilder.SKIPS`).
pub const SKIPPED_FAMILIES: [&str; 2] = ["ram", "mdrv2"];

/// The configuration file the layering never reads (`_SKIPPED_CONFIG_FILES`).
const SHARING_FILE: &str = "sharing.toml";
const BACKTEST_FILE: &str = "backtest.toml";

/// The families a `[paths.objects]` folder can name.
const FOLDER_FAMILIES: [&str; 3] = ["threat", "objective", "rule"];

/// Why a workspace's configuration cannot be used; every command stops on it.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum ConfigError {
    /// The layering stopped (a TOML error, a retired file, a retired proxy
    /// setting).
    #[error("{}", resolve_message(.0))]
    Resolve(ResolveError),
    /// A configuration file is not UTF-8 text, or cannot be read.
    #[error("{path}: {message}")]
    Unreadable {
        /// The file.
        path: String,
        /// Why.
        message: String,
    },
    /// The merged `paths.toml` does not fit its model.
    #[error("paths.toml: {}", .problems.join("; "))]
    Paths {
        /// The first problem's code: `missing_field`, `unknown_key` or
        /// `schema_validation`, as `validate`'s configuration check reports
        /// it.
        code: &'static str,
        /// Each problem, `field.path: message`.
        problems: Vec<String>,
    },
}

fn resolve_message(error: &ResolveError) -> String {
    match error {
        ResolveError::Parse { path, message, .. } => format!("{path}: {message}"),
        ResolveError::Retired { message, .. }
        | ResolveError::Proxy(message)
        | ResolveError::Merge(message) => message.clone(),
    }
}

impl ConfigError {
    /// The diagnostic code; `None` for a retired proxy setting.
    pub fn code(&self) -> Option<&'static str> {
        match self {
            Self::Resolve(error) => error.code(),
            Self::Unreadable { .. } => Some(opentide_schema::configuration::codes::CONFIG_PARSE),
            Self::Paths { code, .. } => Some(code),
        }
    }
}

/// One family's object folder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectFolder {
    /// The family (`rule`).
    pub family: String,
    /// The folder, resolved; `None` when `paths.toml` names none.
    pub path: Option<PathBuf>,
}

/// A workspace's resolved configuration.
#[derive(Debug, Clone)]
pub struct Configuration {
    /// The merged files.
    pub resolved: Resolved,
    /// `paths.toml`, checked.
    pub paths: PathsConfiguration,
    /// The families of `[metaschemas]`, in the file's order.
    pub families: Vec<String>,
    /// The folder of each family the registry scans, in that order.
    pub object_folders: Vec<ObjectFolder>,
    /// The configuration folders this configuration reads or would read:
    /// a change inside one of them resolves the configuration again.
    pub folders: Vec<PathBuf>,
    /// Configuration files read.
    pub files_read: usize,
}

impl Configuration {
    /// The object folder of `family`, if it has one.
    pub fn folder(&self, family: &str) -> Option<&Path> {
        self.object_folders
            .iter()
            .find(|folder| folder.family == family)
            .and_then(|folder| folder.path.as_deref())
    }
}

fn unreadable(path: &Path, message: String) -> ConfigError {
    ConfigError::Unreadable {
        path: path.to_string_lossy().into_owned(),
        message,
    }
}

fn folder_for_file(path: &Path) -> ConfigError {
    unreadable(path, "it is a folder, not a file".to_owned())
}

fn not_utf8(path: &Path, error: &std::string::FromUtf8Error) -> ConfigError {
    let offset = error.utf8_error().valid_up_to();
    unreadable(
        path,
        format!("the file is not UTF-8 text (offset {offset}); save it as UTF-8"),
    )
}

/// Reads a configuration folder: each file directly in it or in a folder
/// directly under it, and the names of those folders. `None` when it is not a
/// folder.
/// A folder that is there and cannot be read is an error, never an absent
/// one; above the workspace (`own` false) only a link to nothing is, as a
/// folder outside it may not be the user's to examine.
fn read_folder(
    fs: &dyn FileSystem,
    dir: &Path,
    own: bool,
    files_read: &mut usize,
) -> Result<Option<Folder>, ConfigError> {
    let shown = dir.to_string_lossy().into_owned();
    if !fs.is_dir(dir) {
        return match fs.kind_if_present(dir) {
            Ok(None) => Ok(None),
            Ok(Some(_)) if own => Err(unreadable(dir, "it is not a folder".to_owned())),
            // `Other` is the link to nothing; the disk's errors have kinds of
            // their own.
            Err(error) if own || error.kind() == io::ErrorKind::Other => {
                Err(unreadable(dir, error.to_string()))
            }
            Ok(Some(_)) | Err(_) => Ok(None),
        };
    }
    // An entry that would be merged and leads to nothing, or cannot be
    // examined; `.#name` is an editor's lock, a link to nothing by design.
    let broken = |name: &str, path: &Path| -> Result<(), ConfigError> {
        if name.starts_with(".#") {
            return Ok(());
        }
        fs.kind_if_present(path)
            .map(drop)
            .map_err(|error| unreadable(path, error.to_string()))
    };
    let mut folder = Folder {
        path: shown,
        ..Folder::default()
    };
    let mut read = |path: &Path| -> Result<String, ConfigError> {
        *files_read += 1;
        let bytes = fs
            .read(path)
            .map_err(|error| unreadable(path, error.to_string()))?;
        String::from_utf8(bytes).map_err(|error| not_utf8(path, &error))
    };
    let mut entries = fs
        .read_dir(dir)
        .map_err(|error| unreadable(dir, error.to_string()))?;
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    for entry in entries {
        let path = dir.join(&entry.file_name);
        match entry.kind {
            // Docker makes this folder when the file it mounts is not there.
            EntryKind::Dir
                if own
                    && !entry.name.starts_with('.')
                    && entry.name != SHARING_FILE
                    && entry.name != BACKTEST_FILE
                    && is_toml(&entry.name) =>
            {
                return Err(folder_for_file(&path));
            }
            EntryKind::Dir => {
                folder.folders.push(entry.name.clone());
                // A hidden or private folder is never merged: nothing in it is read.
                if entry.name.starts_with('.') || entry.name.starts_with("__") {
                    continue;
                }
                let mut nested = fs
                    .read_dir(&path)
                    .map_err(|error| unreadable(&path, error.to_string()))?;
                nested.sort_by(|a, b| a.name.cmp(&b.name));
                for file in nested {
                    // Only TOML files are ever parsed; nothing else is read,
                    // nor 1.3.0's `platforms/sysdig-falco.toml`, which is
                    // refused unread (`sysdig_falco::moved`, #3560).
                    let moved = format!("{}/{}", entry.name, file.name)
                        == opentide_schema::configuration::checks::MOVED_FALCO_FILE_KEY;
                    if file.kind == EntryKind::Other && is_toml(&file.name) {
                        broken(&file.name, &path.join(&file.file_name))?;
                    }
                    let platform = own && entry.name == "platforms" && is_toml(&file.name);
                    if platform && file.kind == EntryKind::Dir {
                        return Err(folder_for_file(&path.join(&file.file_name)));
                    }
                    if file.kind == EntryKind::File && is_toml(&file.name) && !moved {
                        let text = read(&path.join(&file.file_name))?;
                        folder
                            .files
                            .push((format!("{}/{}", entry.name, file.name), text));
                    }
                }
            }
            EntryKind::File => {
                // Every top-level file name counts (a retired `global.toml`),
                // but only TOML files are read, and never `sharing.toml`:
                // sharing has a loader of its own (`_SKIPPED_CONFIG_FILES`),
                // so a sharing.toml that is not UTF-8 is `sharing-config`'s
                // finding, not a configuration every command stops on; the
                // same holds for `backtest.toml`, whose arrays merge by name
                // (`configuration::backtest`) and which `validate` reads
                // itself.
                let text = if is_toml(&entry.name)
                    && entry.name != SHARING_FILE
                    && entry.name != BACKTEST_FILE
                {
                    read(&path)?
                } else {
                    String::new()
                };
                folder.files.push((entry.name, text));
            }
            // A platform file, or the `platforms` folder. `sharing.toml` and
            // `backtest.toml` are their own loaders' to refuse.
            EntryKind::Other => {
                if (is_toml(&entry.name)
                    && entry.name != SHARING_FILE
                    && entry.name != BACKTEST_FILE)
                    || entry.name == "platforms"
                {
                    broken(&entry.name, &path)?;
                }
            }
        }
    }
    Ok(Some(folder))
}

/// Whether `name` is a TOML file's: it ends with `.toml`, case-sensitively
/// on every system, so `paths.TOML` is never read and a workspace reads the
/// same files on Linux, macOS and Windows.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "`.toml` is matched case-sensitively on every system, so every OS reads the same files"
)]
fn is_toml(name: &str) -> bool {
    name.ends_with(".toml")
}

fn string_at<'n>(node: Option<Node<'n>>, path: &[&str]) -> Option<&'n str> {
    let mut current = node?;
    for key in path {
        current = current.get(key)?;
    }
    current.as_str()
}

/// The configuration folders read and merged, before `paths.toml` is checked.
struct Merged {
    resolved: Resolved,
    folders: Vec<PathBuf>,
    files_read: usize,
}

/// Reads the configuration folders of the workspace at `roots` and merges
/// them.
fn read(fs: &dyn FileSystem, roots: &Roots) -> Result<Merged, ConfigError> {
    let mut files_read = 0;
    let own_dir = roots.workspace.join(OPENTIDE_DIR).join("configurations");
    // A parent that is a `GIT_CEILING_DIRECTORIES` entry is above the
    // ceiling: its instance is not read (#2279).
    let parent_dir = roots
        .workspace
        .parent()
        .filter(|parent| !roots.ceilings.iter().any(|ceiling| ceiling == parent))
        .map(|parent| parent.join(OPENTIDE_DIR).join("configurations"));
    let own = read_folder(fs, &own_dir, true, &mut files_read)?;
    // `parent_dir` is never `own_dir`: a folder's parent is not the folder.
    let parent = match &parent_dir {
        Some(dir) if !roots.tide_workspace => read_folder(fs, dir, false, &mut files_read)?,
        _ => None,
    };
    let mut resolved = resolve(&Instance {
        workspace: own.as_ref(),
        parent: parent.as_ref(),
        skip_parent: roots.tide_workspace,
    })
    .map_err(ConfigError::Resolve)?;
    resolved.sysdig_rule_sources =
        std::sync::Arc::new(crate::catalogs::sysdig::rule_sources(fs, &roots.workspace));
    let mut folders = vec![own_dir];
    if let Some(dir) = parent_dir.filter(|_| !roots.tide_workspace) {
        folders.push(dir);
    }
    Ok(Merged {
        resolved,
        folders,
        files_read,
    })
}

/// Resolves the configuration of the workspace at `roots` and checks
/// nothing: the merged files, layered, for what reads a configuration whose `paths.toml` its model
/// refuses (`setup ci`'s statuses, #957). [`load`] checks it.
///
/// # Errors
///
/// A [`ConfigError`] other than [`ConfigError::Paths`]: the layering
/// stopped, or a configuration file cannot be read.
pub fn resolve_only(fs: &dyn FileSystem, roots: &Roots) -> Result<Resolved, ConfigError> {
    read(fs, roots).map(|merged| merged.resolved)
}

/// Resolves the configuration of the workspace at `roots` and checks
/// `paths.toml` against its model.
///
/// # Errors
///
/// A [`ConfigError`]: every command stops on it.
pub fn load(fs: &dyn FileSystem, roots: &Roots) -> Result<Configuration, ConfigError> {
    let Merged {
        resolved,
        folders,
        files_read,
    } = read(fs, roots)?;

    let paths_node = resolved.get("paths");
    let paths = match paths_node {
        Some(node) => {
            let mut cx = Context::new();
            let model = PathsConfiguration::from_node(node, &mut cx);
            let errors = cx.into_errors();
            match model {
                Some(model) if errors.is_empty() => model,
                _ => {
                    return Err(ConfigError::Paths {
                        code: errors.first().map_or(codes::SCHEMA_VALIDATION, |error| {
                            error.code(Surface::Configuration)
                        }),
                        problems: errors
                            .iter()
                            .map(|error| {
                                format!("{}: {}", error.field_path().join("."), error.message)
                            })
                            .collect(),
                    });
                }
            }
        }
        None => {
            return Err(ConfigError::Paths {
                code: codes::MISSING_FIELD,
                problems: vec!["the bundled paths.toml is missing".to_owned()],
            });
        }
    };
    let families: Vec<String> = paths_node
        .and_then(|node| node.get("metaschemas"))
        .and_then(Node::entries)
        .map(|entries| entries.iter().map(|entry| entry.key.to_string()).collect())
        .unwrap_or_default();
    let object_folders = families
        .iter()
        .filter(|family| !SKIPPED_FAMILIES.contains(&family.as_str()))
        .map(|family| ObjectFolder {
            family: family.clone(),
            path: FOLDER_FAMILIES
                .contains(&family.as_str())
                .then(|| string_at(paths_node, &["paths", "objects", family]))
                .flatten()
                .filter(|relative| !relative.is_empty())
                .map(|relative| fs.resolve(&roots.workspace.join(relative))),
        })
        .collect();
    Ok(Configuration {
        resolved,
        paths,
        families,
        object_folders,
        folders,
        files_read,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    fn roots(tide_workspace: bool) -> Roots {
        Roots {
            repo: PathBuf::from("/top/ws"),
            workspace: PathBuf::from("/top/ws"),
            tide_workspace,
            ceilings: Vec::new(),
        }
    }

    #[test]
    fn a_file_that_does_not_parse_is_named_from_its_folder() {
        let fs = MemoryFs::new();
        fs.write(
            "/top/ws/.opentide/configurations/deployment.toml",
            "x = [\n",
        );
        let error = resolve_only(&fs, &roots(false)).unwrap_err();
        // #1614: the message is the file's path, from the folder read, and
        // the parser's message. The folder is the path the workspace joins
        // (`\\` between its parts on Windows), the file the resolver's `/`.
        let folder = roots(false)
            .workspace
            .join(OPENTIDE_DIR)
            .join("configurations");
        let prefix = format!("{}/deployment.toml: ", folder.display());
        let text = error.to_string();
        assert!(text.starts_with(&prefix), "{text}");
        assert!(text.len() > prefix.len());
    }

    #[test]
    fn a_tide_workspace_never_reads_its_parents_configuration() {
        let fs = MemoryFs::new();
        fs.write(
            "/top/ws/.opentide/configurations/deployment.toml",
            "x = 1\n",
        );
        // A parent file that would stop the run, were it read.
        fs.write("/top/.opentide/configurations/deployment.toml", "x = [\n");
        // #1614: placed by `OPENTIDE_TIDE_WORKSPACE`, the parent is not read
        // at all: neither its error nor its files count.
        let merged = read(&fs, &roots(true)).unwrap();
        assert_eq!(merged.files_read, 1);
        assert_eq!(
            merged.folders,
            [PathBuf::from("/top/ws/.opentide/configurations")]
        );
        assert!(read(&fs, &roots(false)).is_err());
    }
}

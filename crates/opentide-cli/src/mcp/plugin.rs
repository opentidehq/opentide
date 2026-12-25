//! Which detection workspace the server serves when an Agent Plugin starts it
//! (#431).
//!
//! An Agent Plugins 1.0 client starts a plugin's stdio server in the plugin
//! root. For the opentide skills plugin that root is the skills package, not
//! the user's catalogue. When the server starts in a plugin root that is not
//! itself a workspace, it takes the host's project directory instead, and
//! otherwise refuses the catalogue tools with an error that says how to name
//! the workspace.

use std::path::{Path, PathBuf};

use opentide_workspace::root::{find_workspace_root, is_workspace_root};
use opentide_workspace::{FileSystem, OsFs};

use crate::env::Env;

/// The `$schema` prefix of an Agent Plugins manifest (`plugin.json`).
pub const AGENT_PLUGINS_SCHEMA: &str = "https://agent-plugins.org/schemas/";

/// The variables that name the workspace explicitly.
pub const WORKSPACE_VARIABLES: [&str; 2] = ["OPENTIDE_REPO_ROOT", "OPENTIDE_TIDE_WORKSPACE"];

/// The project directories hosts give the servers they start, most specific
/// first. `PWD` is the directory the host itself was started in.
pub const HOST_PROJECT_VARIABLES: [&str; 2] = ["CLAUDE_PROJECT_DIR", "PWD"];

/// The code of a launch that found no workspace.
pub const WORKSPACE_NOT_FOUND: &str = "workspace_not_found";

/// How the server found its workspace after starting in a plugin root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PluginLaunch {
    /// The plugin root it started in.
    pub plugin_root: PathBuf,
    /// The workspace a host variable named, if one did.
    pub workspace: Option<PathBuf>,
}

impl PluginLaunch {
    /// Why there is no workspace to serve, when there is none.
    pub fn problem(&self) -> Option<String> {
        self.workspace.is_none().then(|| {
            format!(
                "{WORKSPACE_NOT_FOUND}: opentide was started in the Agent Plugin at {}, which is \
                 not a detection workspace, and the host named no project that is one. Set \
                 OPENTIDE_REPO_ROOT to your detection repository in the host's MCP server \
                 settings, or add the server to the project with 'opentide setup mcp'.",
                self.plugin_root.display()
            )
        })
    }
}

/// Whether `path` holds an Agent Plugins manifest (`plugin.json` with its `$schema`).
pub fn is_agent_plugin_root(fs: &dyn FileSystem, path: &Path) -> bool {
    let Ok(bytes) = fs.read(&path.join("plugin.json")) else {
        return false;
    };
    serde_json::from_slice::<serde_json::Value>(&bytes)
        .ok()
        .and_then(|manifest| {
            manifest
                .get("$schema")
                .and_then(serde_json::Value::as_str)
                .map(|schema| schema.starts_with(AGENT_PLUGINS_SCHEMA))
        })
        .unwrap_or(false)
}

/// `None` unless the server starts in `cwd`, an Agent Plugin root that is no
/// workspace. A workspace a variable names wins,
/// and a plugin that is also a detection workspace is served as one.
pub fn resolve(fs: &dyn FileSystem, cwd: &Path, env: &Env) -> Option<PluginLaunch> {
    let set = |name: &str| env.get(name).filter(|value| !value.is_empty());
    if WORKSPACE_VARIABLES
        .iter()
        .filter_map(|name| set(name))
        .any(|value| is_workspace_root(fs, Path::new(value)))
    {
        return None;
    }
    let start = fs.resolve(cwd);
    let ceilings = crate::commands::ceilings(env);
    if !is_agent_plugin_root(fs, &start)
        || is_workspace_root(fs, &find_workspace_root(fs, &start, &ceilings))
    {
        return None;
    }
    for name in HOST_PROJECT_VARIABLES {
        let Some(value) = set(name) else { continue };
        let candidate = find_workspace_root(fs, Path::new(value), &ceilings);
        if candidate != start && is_workspace_root(fs, &candidate) {
            return Some(PluginLaunch {
                plugin_root: start,
                workspace: Some(candidate),
            });
        }
    }
    Some(PluginLaunch {
        plugin_root: start,
        workspace: None,
    })
}

/// The server's environment once `launch` applies: the workspace variables
/// set to the workspace a host named; and why there is none, if so.
pub fn apply(env: Env, launch: Option<&PluginLaunch>) -> (Env, Option<String>) {
    let Some(launch) = launch else {
        return (env, None);
    };
    match &launch.workspace {
        None => (env, launch.problem()),
        Some(workspace) => {
            let shown = workspace.to_string_lossy().into_owned();
            let pairs: Vec<(String, String)> = env
                .iter()
                .filter(|(name, _)| !WORKSPACE_VARIABLES.contains(name))
                .map(|(name, value)| (name.to_owned(), value.to_owned()))
                .chain(
                    WORKSPACE_VARIABLES
                        .iter()
                        .map(|name| ((*name).to_owned(), shown.clone())),
                )
                .collect();
            (Env::from_pairs(pairs), None)
        }
    }
}

/// Why the server has no workspace to serve now, from `cwd` (or `repo`,
/// `--repo`) and the workspace variables of `env`: `--repo` or a set
/// variable naming a folder that does not exist, or neither the repository
/// root nor the Tide workspace being a workspace root
/// ([`crate::commands::unplaced_root`], the command line's test), so
/// `OPENTIDE_REPO_ROOT` on a git root with no markers and
/// `OPENTIDE_TIDE_WORKSPACE` on its detections is served (C1: the catalogue
/// tools answered an empty catalogue, and `validation_report` `ok: true`).
/// `None` when there is a workspace. Read on each call, so a workspace
/// created while the server runs is served.
pub fn missing_workspace(
    fs: &dyn FileSystem,
    env: &Env,
    cwd: &Path,
    repo: Option<&str>,
) -> Option<String> {
    let set = |name: &str| env.get(name).filter(|value| !value.is_empty());
    let named: Vec<(&str, String)> = match repo {
        Some(repo) => vec![("--repo", repo.to_owned())],
        None => WORKSPACE_VARIABLES
            .iter()
            .filter_map(|name| set(name).map(|value| (*name, value.to_owned())))
            .collect(),
    };
    let absolute = |value: &str| {
        let path = Path::new(value);
        if path.is_absolute() {
            path.to_path_buf()
        } else {
            cwd.join(path)
        }
    };
    if let Some((name, value)) = named.iter().find(|(_, value)| !fs.is_dir(&absolute(value))) {
        return Some(format!(
            "{WORKSPACE_NOT_FOUND}: {name} names {value}, which is not a folder. Set \
             OPENTIDE_REPO_ROOT to your detection repository in the host's MCP server \
             settings."
        ));
    }
    let root = crate::commands::unplaced_root(repo, env, cwd)?;
    Some(format!(
        "{WORKSPACE_NOT_FOUND}: no detection workspace at {}: no .opentide/ or objects/ \
         there or above it. Set OPENTIDE_REPO_ROOT to your detection repository in the \
         host's MCP server settings, start the host inside it, or create one with \
         'opentide setup'.",
        root.display()
    ))
}

/// [`resolve`] and [`apply`] on the disk.
pub fn served(env: Env, cwd: &Path) -> (Env, Option<String>) {
    let launch = resolve(&OsFs, cwd, &env);
    apply(env, launch.as_ref())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plugin(dir: &Path) {
        std::fs::write(
            dir.join("plugin.json"),
            r#"{"$schema": "https://agent-plugins.org/schemas/plugin.json"}"#,
        )
        .unwrap();
    }

    #[test]
    fn a_plugin_root_without_a_named_workspace_is_a_problem() {
        let scratch = tempfile::tempdir().unwrap();
        let root = scratch.path().join("plugin");
        std::fs::create_dir_all(&root).unwrap();
        plugin(&root);
        let launch = resolve(&OsFs, &root, &Env::from_pairs::<&str, &str>([])).unwrap();
        assert_eq!(launch.workspace, None);
        let (_, problem) = apply(Env::default(), Some(&launch));
        assert!(
            problem
                .unwrap()
                .starts_with("workspace_not_found: opentide was started"),
            "the refusal names its code"
        );
    }

    #[test]
    fn the_host_project_is_served_from_a_plugin_root() {
        let scratch = tempfile::tempdir().unwrap();
        let root = scratch.path().join("plugin");
        let project = scratch.path().join("project");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::create_dir_all(project.join(".opentide")).unwrap();
        plugin(&root);
        let env = Env::from_pairs([("CLAUDE_PROJECT_DIR", project.to_string_lossy())]);
        let launch = resolve(&OsFs, &root, &env).unwrap();
        assert_eq!(launch.workspace, Some(OsFs.resolve(&project)));
        let (env, problem) = apply(env, Some(&launch));
        assert_eq!(problem, None);
        assert_eq!(
            env.get("OPENTIDE_REPO_ROOT"),
            Some(OsFs.resolve(&project).to_string_lossy().as_ref())
        );
    }

    #[test]
    fn a_named_workspace_or_a_plain_folder_is_no_plugin_launch() {
        let scratch = tempfile::tempdir().unwrap();
        let workspace = scratch.path().join("ws");
        std::fs::create_dir_all(workspace.join(".opentide")).unwrap();
        plugin(scratch.path());
        let env = Env::from_pairs([("OPENTIDE_REPO_ROOT", workspace.to_string_lossy())]);
        assert_eq!(resolve(&OsFs, scratch.path(), &env), None);
        let plain = scratch.path().join("plain");
        std::fs::create_dir_all(&plain).unwrap();
        assert_eq!(resolve(&OsFs, &plain, &Env::default()), None);
        assert!(!is_agent_plugin_root(&OsFs, &plain));
        assert_eq!(apply(Env::default(), None).1, None);
    }

    #[test]
    fn a_relative_workspace_variable_is_read_from_the_servers_folder() {
        let scratch = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(scratch.path().join("ws/.opentide")).unwrap();
        let missing = |value: &str| {
            let env = Env::from_pairs([("OPENTIDE_REPO_ROOT", value)]);
            missing_workspace(&OsFs, &env, scratch.path(), None)
        };
        assert_eq!(missing("ws"), None);
        assert_eq!(
            missing("nowhere"),
            Some(
                "workspace_not_found: OPENTIDE_REPO_ROOT names nowhere, which is not a folder. \
                 Set OPENTIDE_REPO_ROOT to your detection repository in the host's MCP server \
                 settings."
                    .to_owned()
            )
        );
    }
}

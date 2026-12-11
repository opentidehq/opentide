//! The workspace's `falco::1.0` definitions, as name resolution reads them
//! (falco-1.0, Resolution; opentidehq/opentide#3493): a Sysdig rule's bare
//! name resolves against its block, then the definitions that deploy to its
//! tenants, then the tenant snapshot ([`super::sysdig`]).
//!
//! Each definition file directly in the `falco` object folder
//! (`paths.objects.falco`, `objects/falco-definitions/` by default) is read
//! and checked against its model. One that does not read, or does not
//! check, is left out (`opentide validate` reports it on its own file). A
//! file in a subfolder is not read, as everywhere else: an object is a file
//! directly in its family's folder (`discover`, workspace 1.3), and a nested
//! one is only listed. The files are sorted by name, and that is the order
//! in which a name's appends are joined: the base's text, then each append's
//! in file order. Deploy must follow it.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use opentide_core::sysdig::{Definition, DefinitionKind, FalcoWorkspace};
use opentide_schema::objects::falco::{FalcoDefinitionV1_0, FalcoKind};
use opentide_schema::revisions::dispatch::{self, TideObject};

use crate::fs::{EntryKind, FileSystem};
use crate::root::Roots;

/// The default folder of the `falco` family, when the configuration does not
/// set `paths.objects.falco` or cannot be read.
const DEFAULT_FOLDER: &str = "objects/falco-definitions";

/// The strategies under which a definition deploys: any other (`INERT`,
/// `DISABLEMENT`, `DELETION`) leaves it off every tenant.
const DEPLOYING: [&str; 3] = ["PREVIEW", "RELEASE", "UNIVERSAL"];

/// The workspace at `root`: its definitions, in file order, and the Sysdig
/// tenants its configuration names.
pub fn workspace(fs: &dyn FileSystem, root: &Path) -> FalcoWorkspace {
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    let configuration = crate::config::load(fs, &roots).ok();
    let folder: PathBuf = configuration
        .as_ref()
        .and_then(|c| c.folder("falco").map(Path::to_path_buf))
        .unwrap_or_else(|| root.join(DEFAULT_FOLDER));
    let strategies = configuration
        .as_ref()
        .map(|c| crate::catalogue::status_strategies(c.resolved.get("deployment")))
        .unwrap_or_default();
    let tenants = configuration
        .as_ref()
        .map(|c| configured_tenants(c.resolved.platforms()))
        .unwrap_or_default();
    let definitions = match fs.read_dir(&folder) {
        Ok(entries) => read_definitions(fs, root, &folder, entries, &strategies),
        Err(_) => Vec::new(),
    };
    FalcoWorkspace {
        definitions: definitions.into(),
        tenants,
    }
}

/// The names of the `[[tenants]]` of `platforms/sysdig.toml`, in order: the
/// tenants a rule that names none reaches.
fn configured_tenants(platforms: Option<opentide_schema::tree::Node<'_>>) -> Vec<String> {
    let Some(opentide_schema::tree::Value::Seq(tenants)) = platforms
        .and_then(|p| p.get("sysdig"))
        .and_then(|s| s.get("tenants"))
        .map(opentide_schema::tree::Node::value)
    else {
        return Vec::new();
    };
    let mut out: Vec<String> = Vec::new();
    for name in tenants
        .iter()
        .filter_map(|t| t.get("name")?.as_str().map(str::to_owned))
    {
        if !out.contains(&name) {
            out.push(name);
        }
    }
    out
}

fn read_definitions(
    fs: &dyn FileSystem,
    root: &Path,
    folder: &Path,
    mut entries: Vec<crate::fs::DirEntry>,
    strategies: &HashMap<String, String>,
) -> Vec<Definition> {
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    entries
        .into_iter()
        .filter(|entry| {
            entry.kind == EntryKind::File && crate::discover::is_object_file_name(&entry.name)
        })
        .filter_map(|entry| {
            let path = folder.join(&entry.file_name);
            let shown = path
                .strip_prefix(root)
                .map_or_else(|_| path.to_string_lossy().into_owned(), crate::index::posix);
            definition(fs, &path, shown, strategies)
        })
        .collect()
}

/// The definition in the file at `path`, when it reads and checks.
fn definition(
    fs: &dyn FileSystem,
    path: &Path,
    shown: String,
    strategies: &HashMap<String, String>,
) -> Option<Definition> {
    let bytes = fs.read(path).ok()?;
    let document = opentide_core::node::load_bytes(&bytes).ok()?;
    let read = dispatch::read(&document, "falco").ok()?;
    let Ok(TideObject::FalcoV1_0(object)) = read.result else {
        return None;
    };
    from_object(&object, shown, strategies)
}

/// `object` as resolution reads it; `None` when it names no macro or list.
fn from_object(
    object: &FalcoDefinitionV1_0,
    path: String,
    strategies: &HashMap<String, String>,
) -> Option<Definition> {
    let (kind, name) = object.falco.named()?;
    let kind = match kind {
        FalcoKind::Macro => DefinitionKind::Macro,
        FalcoKind::List => DefinitionKind::List,
    };
    let sysdig = &object.configurations.sysdig;
    let deploys = sysdig.enabled
        && strategies
            .get(&sysdig.status)
            .is_some_and(|strategy| DEPLOYING.contains(&strategy.as_str()));
    let tenants = if deploys {
        sysdig.tenants.clone()
    } else {
        Some(Vec::new())
    };
    Some(Definition {
        kind,
        name: name.to_owned(),
        append: object.falco.append,
        condition: object.falco.joined_condition().unwrap_or_default(),
        items: object
            .falco
            .items
            .iter()
            .flatten()
            .map(opentide_schema::objects::falco::FalcoItem::text)
            .collect(),
        tenants,
        path,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    fn object(file: &str, falco: &str, sysdig: &str) -> (String, String) {
        (
            format!("/ws/objects/falco-definitions/{file}"),
            format!(
                "name: A definition\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000001{n:02}\n  schema: falco::1.0\n  version: 1\n  created: '2026-12-11'\n  modified: '2026-12-11'\n  tlp: clear\n  author: Detection Engineering\ndescription: Why.\nfalco:\n{falco}configurations:\n  sysdig:\n{sysdig}",
                n = file.len()
            ),
        )
    }

    /// #3493, falco-1.0 Resolution: each definition that reads and checks,
    /// with the tenants it deploys to: every tenant without `tenants`, none
    /// when it is not enabled or its status's strategy deploys nothing.
    #[test]
    fn definitions_carry_the_tenants_they_deploy_to() {
        let fs = MemoryFs::new();
        for (path, text) in [
            object(
                "a.yaml",
                "  macro: ws_macro\n  condition: evt.type = execve\n",
                "    enabled: true\n    status: PRODUCTION\n",
            ),
            object(
                "bb.yaml",
                "  list: ws_ips\n  items: [10.0.0.1, 7]\n",
                "    enabled: true\n    status: PRODUCTION\n    tenants: [eu3]\n",
            ),
            object(
                "ccc.yaml",
                "  macro: off_macro\n  condition: proc.name = x\n",
                "    status: PRODUCTION\n",
            ),
            object(
                "dddd.yaml",
                "  macro: design_macro\n  condition: proc.name = x\n",
                "    enabled: true\n    status: DESIGN\n",
            ),
        ] {
            fs.write(path, text);
        }
        // Not a definition: left out.
        fs.write("/ws/objects/falco-definitions/e.yaml", "falco: [\n");
        // A valid definition in a file that is no object file: not read.
        let (_, text) = object(
            "a.yaml",
            "  macro: txt_macro\n  condition: evt.type = execve\n",
            "    enabled: true\n    status: PRODUCTION\n",
        );
        fs.write("/ws/objects/falco-definitions/notes.txt", text);
        let read = workspace(&fs, Path::new("/ws")).definitions;
        let shown: Vec<(&str, Option<Vec<String>>, &str)> = read
            .iter()
            .map(|d| (d.name.as_str(), d.tenants.clone(), d.path.as_str()))
            .collect();
        assert_eq!(
            shown,
            [
                ("ws_macro", None, "objects/falco-definitions/a.yaml"),
                (
                    "ws_ips",
                    Some(vec!["eu3".to_owned()]),
                    "objects/falco-definitions/bb.yaml"
                ),
                (
                    "off_macro",
                    Some(Vec::new()),
                    "objects/falco-definitions/ccc.yaml"
                ),
                (
                    "design_macro",
                    Some(Vec::new()),
                    "objects/falco-definitions/dddd.yaml"
                ),
            ]
        );
        assert_eq!(read[0].kind, DefinitionKind::Macro);
        assert_eq!(read[0].condition, "evt.type = execve");
        assert_eq!(read[1].kind, DefinitionKind::List);
        assert_eq!(read[1].items, ["10.0.0.1", "7"]);
        assert!(
            workspace(&MemoryFs::new(), Path::new("/ws"))
                .definitions
                .is_empty()
        );
    }

    /// A rule that names no `tenants` reaches the tenants of
    /// `platforms/sysdig.toml`, by name, in order, once each.
    #[test]
    fn the_configured_sysdig_tenants_are_read_with_the_definitions() {
        let fs = MemoryFs::new();
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n[[tenants]]\nname = \"eu3\"\n",
        );
        assert_eq!(workspace(&fs, Path::new("/ws")).tenants, ["eu3", "us2"]);
        assert!(
            workspace(&MemoryFs::new(), Path::new("/ws"))
                .tenants
                .is_empty()
        );
    }
}

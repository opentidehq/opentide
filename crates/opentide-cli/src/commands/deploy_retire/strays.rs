//! The files that hold a rule deploy does not read (#4728): under the rules
//! folder but in a subfolder (a linked one included) or named `x.YAML`, or in
//! another family's folder. Their rules are not deployed, and not deleted
//! either.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use opentide_workspace::discover::{DEBUG_SUFFIXES, MAX_DEPTH, OBJECT_SUFFIXES};
use opentide_workspace::fs::EntryKind;
use opentide_workspace::{FileSystem, Workspace};

use super::super::deploy_state;

/// The rules of the files deploy does not read.
#[derive(Debug, Default)]
pub(super) struct Strays {
    /// Each rule's canonical UUID, with the first file that holds it.
    pub rules: HashMap<String, PathBuf>,
    /// The files and folders that could not be read, so what they hold is
    /// not known.
    pub unread: Vec<PathBuf>,
}

/// Whether *name* is a YAML file's in any case, but not debug output.
fn named_yaml(name: &str) -> bool {
    let name = name.to_ascii_lowercase();
    let ends = |suffixes: [&str; 2]| suffixes.iter().any(|suffix| name.ends_with(suffix));
    ends(OBJECT_SUFFIXES) && !ends(DEBUG_SUFFIXES)
}

/// The strays of *workspace*. A file that names no UUID holds no rule; one
/// that does not parse, or whose UUID is not one, may.
pub(super) fn strays(workspace: &Workspace) -> Strays {
    let fs = workspace.fs().as_ref();
    let index = workspace.index();
    let mut strays = Strays::default();
    // An object of another family's folder. One that is a rule deploy reads
    // is never looked up here.
    for (uuid, path) in &index.file_paths {
        if let Some(uuid) = deploy_state::canonical(uuid) {
            strays.rules.entry(uuid).or_insert_with(|| path.clone());
        }
    }
    let (folder, _) = opentide_compile::dry_run::rules_folder(workspace);
    let mut entered = HashSet::from([fs.resolve(&folder)]);
    let mut stack = vec![(folder, 0usize)];
    while let Some((folder, depth)) = stack.pop() {
        let Ok(mut entries) = fs.read_dir(&folder) else {
            // No rules folder holds no stray.
            if depth > 0 {
                strays.unread.push(folder);
            }
            continue;
        };
        entries.sort_by(|a, b| a.file_name.cmp(&b.file_name));
        for entry in entries {
            let path = folder.join(&entry.file_name);
            if entry.kind == EntryKind::Dir {
                // A link may lead back to a folder already entered.
                if depth < MAX_DEPTH && entered.insert(fs.resolve(&path)) {
                    stack.push((path, depth + 1));
                }
                continue;
            }
            let read = depth == 0 && opentide_workspace::discover::is_object_file_name(&entry.name);
            if read || !named_yaml(&entry.name) {
                continue;
            }
            match uuids(fs, &path) {
                Some(uuids) => {
                    for uuid in uuids {
                        strays.rules.entry(uuid).or_insert_with(|| path.clone());
                    }
                }
                None => strays.unread.push(path),
            }
        }
    }
    strays
}

/// The UUIDs the file at *path* gives itself (`uuid` and `metadata.uuid`),
/// canonical; `None` when the file, or one of them, does not read.
fn uuids(fs: &dyn FileSystem, path: &Path) -> Option<Vec<String>> {
    let document = opentide_schema::node::load_bytes(&fs.read(path).ok()?).ok()?;
    let Some(root) = document.root_node() else {
        return Some(Vec::new());
    };
    [
        root.get("uuid"),
        root.get("metadata")
            .and_then(|metadata| metadata.get("uuid")),
    ]
    .into_iter()
    .flatten()
    .filter(|uuid| !matches!(uuid.value(), opentide_schema::tree::Value::Null))
    .map(|uuid| deploy_state::canonical(uuid.as_str()?))
    .collect()
}

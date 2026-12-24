//! The files that hold a rule deploy does not read (#4728): under the rules
//! folder but in a subfolder (a linked one included) or named `x.YAML`, or in
//! another family's folder. Their rules are not deployed, and not deleted
//! either.
//!
//! Verus: out of scope (rule 4): walks the rules folder and parses the files in it.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use opentide_schema::tree::Value;
use opentide_workspace::discover::{
    DEBUG_SUFFIXES, MAX_DEPTH, OBJECT_SUFFIXES, is_object_file_name,
};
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

/// How many entries the walk under the rules folder lists: a link may lead to
/// anywhere, and what is past the bound is not known.
const MAX_ENTRIES: usize = 20_000;

/// Whether *path*, from the git top level, names a file under the rules folder
/// *folder* that deploy does not read ([`strays`]).
pub(super) fn is_stray(path: &str, folder: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or(path);
    if !named_yaml(name) {
        return false;
    }
    // The folder alone decides: `x.YAML` is as good as `x.yaml`.
    let beside = path.strip_suffix(name).unwrap_or_default();
    let (top, nested) =
        opentide_compile::git::split_rule_paths(&[format!("{beside}x.yaml")], folder);
    !nested.is_empty() || (!top.is_empty() && !is_object_file_name(name))
}

/// The strays of *workspace*. A file that names no UUID holds no rule; one
/// that looks like a rule and does not parse, or whose UUID is mistyped, may.
pub(super) fn strays(workspace: &Workspace) -> Strays {
    let fs = workspace.fs().as_ref();
    let index = workspace.index();
    let mut strays = Strays::default();
    // An object of another family's folder.
    let read: HashSet<&Path> = (index.rules())
        .map(|object| object.path.as_path())
        .collect();
    for (uuid, path) in &index.file_paths {
        if read.contains(path.as_path()) {
            continue;
        }
        if let Some(uuid) = deploy_state::canonical(uuid) {
            strays.rules.entry(uuid).or_insert_with(|| path.clone());
        }
    }
    let (folder, _) = opentide_compile::dry_run::rules_folder(workspace);
    let mut listed = 0usize;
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
        if depth > 0 {
            listed += entries.len();
        }
        if listed > MAX_ENTRIES {
            strays.unread.push(folder);
            break;
        }
        entries.sort_by(|a, b| a.file_name.cmp(&b.file_name));
        for entry in entries {
            let path = folder.join(&entry.file_name);
            if entry.kind == EntryKind::Dir {
                if depth == MAX_DEPTH {
                    strays.unread.push(path);
                } else if entered.insert(fs.resolve(&path)) {
                    // A link may lead back to a folder already entered.
                    stack.push((path, depth + 1));
                }
                continue;
            }
            if entry.kind == EntryKind::Other {
                // A broken link: to a rule file, or to a folder of them.
                if entry.symlink {
                    strays.unread.push(path);
                }
                continue;
            }
            if (depth == 0 && is_object_file_name(&entry.name)) || !named_yaml(&entry.name) {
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
/// canonical; `None` when it cannot be read, or looks like a rule
/// (`configurations`) and does not parse or mistypes its UUID.
fn uuids(fs: &dyn FileSystem, path: &Path) -> Option<Vec<String>> {
    let bytes = fs.read(path).ok()?;
    let Ok(document) = opentide_schema::node::load_bytes(&bytes) else {
        // A chart's template or a file of several documents is no rule.
        let rule = String::from_utf8_lossy(&bytes).contains("configurations");
        return (!rule).then(Vec::new);
    };
    let Some(root) = document.root_node() else {
        return Some(Vec::new());
    };
    let rule = root.get("configurations").is_some();
    let metadata = root.get("metadata");
    let mut uuids = Vec::new();
    for value in [
        root.get("uuid"),
        metadata.and_then(|metadata| metadata.get("uuid")),
    ] {
        let Some(value) = value else {
            continue;
        };
        match value.as_str().and_then(deploy_state::canonical) {
            Some(uuid) => uuids.push(uuid),
            None if rule && may_be_mistyped(&value.value()) => return None,
            None => {}
        }
    }
    Some(uuids)
}

/// Whether *value*, which is not a UUID, may have been one ([`mistyped`]).
fn may_be_mistyped(value: &Value<'_>) -> bool {
    match value {
        Value::Str(text) => mistyped(text),
        Value::Null | Value::Bool(_) => false,
        _ => true,
    }
}

/// Whether *text*, which is not a UUID, may have been one: a template's
/// placeholder (`<uuid>`) has no digit.
pub(super) fn mistyped(text: &str) -> bool {
    text.contains(|c: char| c.is_ascii_digit())
}

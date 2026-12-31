//! The files that hold a rule deploy does not read (#4728): under the rules
//! folder but in a subfolder (a linked one included) or named `x.YAML`, or in
//! another family's folder, or in the checked-out commit and not in the work
//! tree, as a sparse checkout leaves them (#4729). Their rules are not deployed, and not deleted either.
//!
//! Verus: out of scope (rule 4): walks the rules folder and parses the files in it.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use opentide_compile::git::CheckoutFolder;
use opentide_schema::tree::Value;
use opentide_workspace::discover::{
    DEBUG_SUFFIXES, MAX_DEPTH, OBJECT_SUFFIXES, is_object_file_name,
};
use opentide_workspace::fs::EntryKind;
use opentide_workspace::{FileSystem, Workspace};

use super::super::deploy_state;
use crate::env::Env;

/// The rules of the files deploy does not read.
#[derive(Debug, Default)]
pub(super) struct Strays {
    /// Each rule's canonical UUID, with the first file that holds it.
    pub rules: HashMap<String, PathBuf>,
    /// The same for the files only the checked-out commit holds.
    pub left_out: HashMap<String, PathBuf>,
    /// The files and folders that could not be read, so what they hold is
    /// not known.
    pub unread: Vec<PathBuf>,
    /// Why the checked-out commit could not be read, if it could not.
    pub commit_error: Option<String>,
}

/// Whether *name* is a YAML file's in any case, but not debug output.
fn named_yaml(name: &str) -> bool {
    let name = name.to_ascii_lowercase();
    let ends = |suffixes: [&str; 2]| suffixes.iter().any(|suffix| name.ends_with(suffix));
    ends(OBJECT_SUFFIXES) && !ends(DEBUG_SUFFIXES)
}

/// How the pointer file of Git LFS starts.
const LFS_POINTER: &[u8] = b"version https://git-lfs.github.com/spec/";

/// How many entries the walk under the rules folder lists: a link may lead to
/// anywhere, and what is past the bound is not known.
const MAX_ENTRIES: usize = 20_000;

/// Whether *path*, from the git top level, names a file under the rules folder
/// *folder* that deploy does not read ([`strays`]).
pub(super) fn is_stray(path: &str, folder: &CheckoutFolder) -> bool {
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

/// Whether *path*, from the git top level, names a YAML file that another
/// workspace of the repository may read as a rule: it is outside this one's
/// folder (*root*, *own* in the checkout), below a folder in it that is a
/// workspace too, or in a rules folder spelled as this one's (*spelled*).
/// Another workspace may name its rules folder as it likes. A rule moved to
/// another folder of this workspace alone, such as `archive/`, has no file.
pub(super) fn in_another_workspace(
    path: &str,
    (root, own): (&Path, &CheckoutFolder),
    spelled: &str,
) -> bool {
    if !named_yaml(path) {
        return false;
    }
    let Some(below) = own.below(path) else {
        return true;
    };
    let folder = format!("/{}/", spelled.trim_matches('/'));
    let nested = |at: &Path| !at.as_os_str().is_empty() && root.join(at).join(".opentide").is_dir();
    format!("/{below}").contains(&folder) || Path::new(below).ancestors().skip(1).any(nested)
}

/// The strays of *workspace*. A file that names no UUID holds no rule; one
/// that looks like a rule and does not parse, or whose UUID is mistyped, may.
pub(super) fn strays(workspace: &Workspace, env: &Env) -> Strays {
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
    add_left_out(&mut strays, workspace, env, entered);
    // A rule file that mistypes its UUID holds one the index does not. A
    // template's placeholder is no rule's.
    let typos = (index.rules())
        .filter(|object| deploy_state::canonical(&object.uuid).is_none() && mistyped(&object.uuid));
    strays
        .unread
        .extend(typos.map(|object| object.path.clone()));
    strays
}

/// Adds to *strays* what the checked-out commit holds in the object folders
/// of *workspace*, and in the folders *entered* from them, and the work tree
/// does not.
fn add_left_out(strays: &mut Strays, workspace: &Workspace, env: &Env, entered: HashSet<PathBuf>) {
    let fs = workspace.fs().as_ref();
    let objects = workspace.configuration().object_folders.iter();
    let objects: HashSet<PathBuf> = (objects.filter_map(|folder| folder.path.as_deref()))
        .chain([opentide_compile::dry_run::rules_folder(workspace)
            .0
            .as_path()])
        .map(|folder| fs.resolve(folder))
        .collect();
    let folders: Vec<PathBuf> = objects.iter().cloned().chain(entered).collect();
    let lookup = |name: &str| env.get(name).map(str::to_owned);
    let files =
        opentide_compile::git::left_out_files(workspace.root(), &lookup, &folders, &named_yaml);
    let files = match files {
        Ok(files) => files,
        Err(error) => {
            strays.commit_error = Some(error.message());
            return;
        }
    };
    let root = fs.resolve(workspace.root());
    for file in files {
        let name = file.path.file_name().unwrap_or_default().to_string_lossy();
        // In the work tree it would be an object file, and an error when it is
        // no mapping.
        let object = (file.path.parent()).is_some_and(|folder| objects.contains(folder))
            && is_object_file_name(&name);
        let uuids = (file.bytes.as_deref())
            .filter(|bytes| !object || is_mapping(bytes))
            .and_then(uuids_of);
        // As the workspace spells it, for the warnings.
        let path = match file.path.strip_prefix(&root) {
            Ok(below) => workspace.root().join(below),
            Err(_) => file.path.clone(),
        };
        match uuids {
            Some(uuids) => {
                for uuid in uuids {
                    (strays.left_out.entry(uuid)).or_insert_with(|| path.clone());
                }
            }
            None => strays.unread.push(path),
        }
    }
}

/// Whether *bytes* are a YAML mapping.
fn is_mapping(bytes: &[u8]) -> bool {
    opentide_schema::node::load_bytes(bytes).is_ok_and(|document| {
        (document.root_node()).is_some_and(|root| matches!(root.value(), Value::Map(_)))
    })
}

/// [`uuids_of`] the file at *path*; `None` too when it cannot be read.
fn uuids(fs: &dyn FileSystem, path: &Path) -> Option<Vec<String>> {
    uuids_of(&fs.read(path).ok()?)
}

/// The UUIDs a file of *bytes* gives itself (`uuid` and `metadata.uuid`),
/// canonical; `None` when it looks like a rule (`configurations`) and does
/// not parse or mistypes its UUID, when it is no UTF-8, and for the pointer Git
/// LFS leaves in place of a file.
fn uuids_of(bytes: &[u8]) -> Option<Vec<String>> {
    // UTF-16 of ASCII is UTF-8 too, with a NUL in each character.
    let text = std::str::from_utf8(bytes).is_ok_and(|text| !text.contains('\0'));
    if !text || bytes.starts_with(LFS_POINTER) {
        return None;
    }
    let Ok(document) = opentide_schema::node::load_bytes(bytes) else {
        // A chart's template or a file of several documents is no rule.
        let rule = String::from_utf8_lossy(bytes).contains("configurations");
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
fn mistyped(text: &str) -> bool {
    text.contains(|c: char| c.is_ascii_digit())
}

#[cfg(test)]
mod tests {
    use std::io;
    use std::sync::Arc;

    use opentide_workspace::fs::DirEntry;
    use opentide_workspace::{MemoryFs, Options, RootOptions};

    use super::*;

    const UUID: &str = "00000000-0000-4000-8003-000000000001";

    /// A tree where the folder `denied` cannot be listed.
    struct Denied {
        inner: MemoryFs,
        denied: PathBuf,
    }

    impl FileSystem for Denied {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.inner.read(path)
        }
        fn kind(&self, path: &Path) -> io::Result<EntryKind> {
            self.inner.kind(path)
        }
        fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
            if path == self.denied {
                return Err(io::ErrorKind::PermissionDenied.into());
            }
            self.inner.read_dir(path)
        }
        fn resolve(&self, path: &Path) -> PathBuf {
            self.inner.resolve(path)
        }
    }

    fn strays_of(inner: MemoryFs, denied: &str) -> Strays {
        let fs = Arc::new(Denied {
            inner,
            denied: PathBuf::from(denied),
        });
        let root = PathBuf::from("/ws");
        let options = Options {
            roots: RootOptions {
                repo: Some(root.clone()),
                cwd: root,
                ..RootOptions::default()
            },
        };
        let workspace = Workspace::open(fs, options).unwrap();
        strays(&workspace, &Env::from_pairs(Vec::<(String, String)>::new()))
    }

    /// What a folder deploy cannot list holds is not known, so it is named;
    /// the rules beside it are still found.
    #[test]
    fn a_subfolder_that_cannot_be_listed_is_unread() {
        let tree = || {
            let tree = MemoryFs::new();
            tree.write(
                "/ws/objects/rules/open/a.yaml",
                format!("uuid: {UUID}\nconfigurations: {{}}\n"),
            );
            tree.write("/ws/objects/rules/shut/b.yaml", "name: b\n");
            tree
        };
        let found = strays_of(tree(), "/ws/objects/rules/shut");
        assert_eq!(found.unread, [PathBuf::from("/ws/objects/rules/shut")]);
        assert!(found.rules.contains_key(UUID), "{found:?}");
        let found = strays_of(tree(), "/ws/none");
        assert_eq!(found.unread, Vec::<PathBuf>::new());
    }

    /// The walk stops at its depth bound, and says what it did not enter.
    #[test]
    fn a_folder_past_the_depth_bound_is_unread() {
        for (depth, past) in [(MAX_DEPTH, false), (MAX_DEPTH + 1, true)] {
            let folder = format!("/ws/objects/rules{}", "/d".repeat(depth));
            let tree = MemoryFs::new();
            tree.write(format!("{folder}/a.yaml"), "name: a\n");
            let found = strays_of(tree, "/ws/none");
            let expected: Vec<PathBuf> = past.then(|| PathBuf::from(folder)).into_iter().collect();
            assert_eq!(found.unread, expected, "{depth} folders deep");
        }
    }

    /// The walk lists as many entries as its bound, and no more.
    #[test]
    fn a_folder_past_the_entry_bound_is_unread() {
        for (entries, past) in [(MAX_ENTRIES, false), (MAX_ENTRIES + 1, true)] {
            let tree = MemoryFs::new();
            for n in 0..entries {
                tree.write(format!("/ws/objects/rules/d/{n}.txt"), "");
            }
            let found = strays_of(tree, "/ws/none");
            let expected: Vec<PathBuf> = past
                .then(|| PathBuf::from("/ws/objects/rules/d"))
                .into_iter()
                .collect();
            assert_eq!(found.unread, expected, "{entries} entries");
        }
    }

    /// An empty file and a `uuid` left as no value hold no rule, so neither
    /// keeps a deleted rule from being retired.
    #[test]
    fn a_file_that_clearly_names_no_rule_holds_none() {
        for text in [
            "",
            "# nothing yet\n",
            "uuid: null\nconfigurations: {}\n",
            "uuid: true\nconfigurations: {}\n",
        ] {
            assert_eq!(uuids_of(text.as_bytes()), Some(Vec::new()), "{text:?}");
        }
        assert_eq!(uuids_of(b"uuid: 12\nconfigurations: {}\n"), None);
    }

    /// A stray is a YAML file under the rules folder: one directly in it that
    /// deploy reads is none, and nor is any file outside it, whatever its name.
    #[test]
    fn only_an_unread_file_under_the_rules_folder_is_a_stray() {
        let ws = Path::new("/none/ws");
        let folder = opentide_compile::git::folder_in_checkout(
            ws,
            ws,
            &|_| None,
            &ws.join("objects/rules"),
            "objects/rules",
        );
        for (path, stray) in [
            ("objects/rules/a.yaml", false),
            ("objects/rules/a.YAML", true),
            ("objects/rules/old/a.yaml", true),
            ("archive/a.YAML", false),
            ("archive/a.yaml", false),
        ] {
            assert_eq!(is_stray(path, &folder), stray, "{path}");
        }
    }

    /// The bound is on what is listed below the rules folder: that many
    /// entries are all read, one more is not.
    #[test]
    fn a_walk_that_lists_exactly_its_bound_reads_every_entry() {
        for (files, past) in [(MAX_ENTRIES, false), (MAX_ENTRIES + 1, true)] {
            let tree = MemoryFs::new();
            for file in 0..files {
                tree.write(format!("/ws/objects/rules/sub/{file}.txt"), "");
            }
            let found = strays_of(tree, "/ws/none");
            let expected: Vec<PathBuf> = past
                .then(|| PathBuf::from("/ws/objects/rules/sub"))
                .into_iter()
                .collect();
            assert_eq!(found.unread, expected, "{files} files");
        }
    }
}

//! The workspace's `falco::1.0` definitions as deploy reads them (falco-1.0,
//! "Deploy to Sysdig", #3457): beside what resolution needs, a definition's
//! UUID (the key of its deployment state shard), its title, its status and
//! whether its block is enabled, since the status's strategy decides whether
//! the entry is created, updated, deleted or left alone.
//!
//! Each file directly in the `falco` object folder (`paths.objects.falco`,
//! `objects/falco-definitions/` by default) that reads and checks against its
//! model is a definition; one that does not is left out, and `opentide
//! validate` reports it on its own file.

use std::path::{Path, PathBuf};

use opentide_schema::objects::falco::{FalcoDefinitionV1_0, FalcoItem, FalcoKind};
use opentide_schema::revisions::dispatch::{self, TideObject};

use crate::fs::{EntryKind, FileSystem};

/// The default folder of the `falco` family.
pub const DEFAULT_FOLDER: &str = "objects/falco-definitions";

/// What a definition holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// A macro's condition, its lines joined with single spaces.
    Condition(String),
    /// A list's items, in order.
    Items(Vec<String>),
}

/// One `falco::1.0` definition, as deploy reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DeployDefinition {
    /// The object's canonical UUID: its deployment state shard's name.
    pub uuid: String,
    /// The file, workspace-relative with `/`.
    pub path: String,
    /// The object's `name`: a title for people.
    pub title: String,
    /// The Falco macro's or list's name.
    pub name: String,
    /// Whether the entry appends to the definition of that name.
    pub append: bool,
    /// What it holds.
    pub body: Body,
    /// `configurations.sysdig.enabled`.
    pub enabled: bool,
    /// `configurations.sysdig.status`.
    pub status: String,
    /// `configurations.sysdig.tenants`: `None` is every Sysdig tenant.
    pub tenants: Option<Vec<String>>,
}

impl DeployDefinition {
    /// Whether it is a macro.
    #[must_use]
    pub fn is_macro(&self) -> bool {
        matches!(self.body, Body::Condition(_))
    }

    /// Whether the block names *tenant* (`tenants` absent names every one).
    #[must_use]
    pub fn names_tenant(&self, tenant: &str) -> bool {
        self.tenants
            .as_ref()
            .is_none_or(|tenants| tenants.iter().any(|named| named.trim() == tenant))
    }
}

/// What reading the family's folder found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Read {
    /// Each file that reads and checks, in file-name order.
    pub definitions: Vec<DeployDefinition>,
    /// The object files that do not (workspace-relative): their UUIDs are
    /// unknown, so a shard no definition holds may be theirs.
    pub unread: Vec<String>,
}

/// Every definition of the workspace at *root*, and the files that are none;
/// *folder* is the configured folder of the family, else the default one.
pub fn read_all(fs: &dyn FileSystem, root: &Path, folder: Option<&Path>) -> Read {
    let folder: PathBuf = folder.map_or_else(|| root.join(DEFAULT_FOLDER), Path::to_path_buf);
    let Ok(mut entries) = fs.read_dir(&folder) else {
        return Read::default();
    };
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    let mut found = Read::default();
    for entry in entries.into_iter().filter(|entry| {
        entry.kind == EntryKind::File && crate::discover::is_object_file_name(&entry.name)
    }) {
        let path = folder.join(&entry.file_name);
        let shown = path
            .strip_prefix(root)
            .map_or_else(|_| path.to_string_lossy().into_owned(), crate::index::posix);
        match definition(fs, &path, shown.clone()) {
            Some(definition) => found.definitions.push(definition),
            None => found.unread.push(shown),
        }
    }
    found
}

/// Every definition of the workspace at *root*, in file-name order
/// ([`read_all`] without the files that are none).
pub fn read(fs: &dyn FileSystem, root: &Path, folder: Option<&Path>) -> Vec<DeployDefinition> {
    read_all(fs, root, folder).definitions
}

fn definition(fs: &dyn FileSystem, path: &Path, shown: String) -> Option<DeployDefinition> {
    let bytes = fs.read(path).ok()?;
    let document = opentide_core::node::load_bytes(&bytes).ok()?;
    let read = dispatch::read(&document, "falco").ok()?;
    let Ok(TideObject::FalcoV1_0(object)) = read.result else {
        return None;
    };
    from_object(&object, shown)
}

fn from_object(object: &FalcoDefinitionV1_0, path: String) -> Option<DeployDefinition> {
    let (kind, name) = object.falco.named()?;
    let uuid = crate::state::shard::canonical(&object.metadata.uuid)?;
    let body = match kind {
        FalcoKind::Macro => Body::Condition(object.falco.joined_condition().unwrap_or_default()),
        FalcoKind::List => Body::Items(
            object
                .falco
                .items
                .iter()
                .flatten()
                .map(FalcoItem::text)
                .collect(),
        ),
    };
    let sysdig = &object.configurations.sysdig;
    Some(DeployDefinition {
        uuid,
        path,
        title: object.name.clone(),
        name: name.to_owned(),
        append: object.falco.append,
        body,
        enabled: sysdig.enabled,
        status: sysdig.status.clone(),
        tenants: sysdig.tenants.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    fn object(file: &str, uuid_tail: &str, falco: &str, sysdig: &str) -> (String, String) {
        (
            format!("/ws/objects/falco-definitions/{file}"),
            format!(
                "name: A definition\nmetadata:\n  uuid: 00000000-0000-4000-8003-{uuid_tail}\n  schema: falco::1.0\n  version: 1\n  created: '2026-12-11'\n  modified: '2026-12-11'\n  tlp: clear\n  author: Detection Engineering\ndescription: Why.\nfalco:\n{falco}configurations:\n  sysdig:\n{sysdig}"
            ),
        )
    }

    #[test]
    fn each_definition_is_read_with_its_uuid_status_and_tenants() {
        let fs = MemoryFs::new();
        for (path, text) in [
            object(
                "a.yaml",
                "000000000151",
                "  macro: ws_macro\n  append: true\n  condition: or evt.type = execve\n",
                "    enabled: true\n    status: PRODUCTION\n    tenants: [eu3]\n",
            ),
            object(
                "b.yaml",
                "000000000152",
                "  list: ws_ips\n  items: [10.0.0.1, 7]\n",
                "    status: DESIGN\n",
            ),
        ] {
            fs.write(path, text);
        }
        fs.write("/ws/objects/falco-definitions/c.yaml", "falco: [\n");
        let read = read(&fs, Path::new("/ws"), None);
        assert_eq!(read.len(), 2);
        let (first, second) = (&read[0], &read[1]);
        assert_eq!(first.uuid, "00000000-0000-4000-8003-000000000151");
        assert_eq!(first.path, "objects/falco-definitions/a.yaml");
        assert!(first.append && first.enabled && first.is_macro());
        assert_eq!(first.status, "PRODUCTION");
        assert!(first.names_tenant("eu3") && !first.names_tenant("us"));
        assert_eq!(first.body, Body::Condition("or evt.type = execve".into()));
        assert!(!second.enabled && !second.is_macro());
        assert!(second.names_tenant("anything"));
        assert_eq!(
            second.body,
            Body::Items(vec!["10.0.0.1".into(), "7".into()])
        );
        assert!(read_none().is_empty());
    }

    fn read_none() -> Vec<DeployDefinition> {
        read(&MemoryFs::new(), Path::new("/ws"), None)
    }
}

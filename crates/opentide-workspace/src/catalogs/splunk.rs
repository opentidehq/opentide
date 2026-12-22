//! A Splunk tenant's snapshot (splunk-macros-1.0, "Snapshot", #3554): what
//! `opentide sync splunk` reads from the tenant and writes into the
//! workspace, at `.opentide/catalogs/splunk/<tenant>/`, for validation and
//! the editor to resolve a rule's macro calls against without a connection.
//!
//! Two files, each UTF-8 JSON with sorted keys (each type's fields are
//! declared in that order), two spaces of indentation and one newline at the
//! end ([`text`]):
//!
//! - `meta.json`: the tenant, its URL (never a credential) and when the
//!   snapshot was taken ([`Meta`]);
//! - `macros.json`: `{"macros": [...]}`, one [`SnapshotMacro`] per shared
//!   stanza, sorted by app, then stanza.
//!
//! Only a sync writes them; this module reads them (and gives a writer the
//! types). A tenant has a snapshot when its folder holds `meta.json`.

use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use opentide_core::splunk_macros::{Macro, Origin, Sharing};

use crate::fs::{EntryKind, FileSystem};
use crate::root::OPENTIDE_DIR;

pub use super::sysdig::{is_folder_name, shown_url, text};

/// The folder under `.opentide/` that holds every Splunk tenant's snapshot.
pub const FOLDER: &str = "catalogs/splunk";

/// The file that names the tenant and says when the snapshot was taken.
pub const META_FILE: &str = "meta.json";

/// The file of the tenant's macros.
pub const MACROS_FILE: &str = "macros.json";

/// `meta.json`. Its fields are declared in the order of their keys.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Meta {
    /// When a sync last changed `macros.json`, or the tenant's name or URL
    /// (UTC, RFC 3339).
    pub taken: String,
    /// The tenant.
    pub tenant: String,
    /// Scheme, host, port and path of the management URL; never a
    /// credential.
    pub url: String,
}

impl Meta {
    /// The meta of `tenant` at `url`, taken at `taken`.
    #[must_use]
    pub fn new(taken: String, tenant: String, url: String) -> Self {
        Self { taken, tenant, url }
    }
}

/// One stanza of `macros.json`. Its fields are declared in the order of
/// their keys.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct SnapshotMacro {
    /// The app it is in (`acl.app`).
    pub app: String,
    /// The argument names, in order.
    #[serde(default)]
    pub args: Vec<String>,
    /// What a call expands to.
    pub definition: String,
    /// Splunk's description.
    #[serde(default)]
    pub description: String,
    /// Whether the stanza is disabled.
    #[serde(default)]
    pub disabled: bool,
    /// The message of a failing validation.
    #[serde(default)]
    pub errormsg: String,
    /// The definition is an eval expression.
    #[serde(default)]
    pub iseval: bool,
    /// The name, without the argument count.
    pub name: String,
    /// `acl.owner`.
    #[serde(default)]
    pub owner: String,
    /// `acl.removable`: false for a stanza an app ships.
    #[serde(default)]
    pub removable: bool,
    /// `app` or `global`.
    pub sharing: String,
    /// The stanza name: `name`, or `name(n)`.
    pub stanza: String,
    /// The validation expression.
    #[serde(default)]
    pub validation: String,
}

impl SnapshotMacro {
    /// The stanza as resolution reads it; `None` when it is disabled or not
    /// shared (`app` or `global`), which no saved search of opentide's can
    /// call.
    #[must_use]
    pub fn as_macro(&self) -> Option<Macro> {
        let sharing = Sharing::parse(&self.sharing)?;
        if self.disabled {
            return None;
        }
        Some(Macro {
            name: self.name.clone(),
            args: self.args.clone(),
            definition: self.definition.clone(),
            iseval: self.iseval,
            validation: self.validation.clone(),
            description: self.description.clone(),
            app: Some(self.app.clone()),
            sharing,
            tenants: Vec::new(),
            origin: Origin::Snapshot,
        })
    }
}

/// `macros.json`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Snapshot {
    /// The stanzas, sorted by app, then stanza.
    pub macros: Vec<SnapshotMacro>,
}

impl Snapshot {
    /// The snapshot of `macros`, sorted as a sync writes them.
    #[must_use]
    pub fn new(mut macros: Vec<SnapshotMacro>) -> Self {
        macros.sort_by(|a, b| (&a.app, &a.stanza).cmp(&(&b.app, &b.stanza)));
        Self { macros }
    }

    /// The stanzas resolution reads ([`SnapshotMacro::as_macro`]), in order.
    #[must_use]
    pub fn resolvable(&self) -> Vec<Macro> {
        self.macros
            .iter()
            .filter_map(SnapshotMacro::as_macro)
            .collect()
    }
}

/// Why a snapshot could not be read.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SnapshotError {
    /// The tenant's name cannot name a folder.
    #[error("the tenant name {0:?} cannot name a snapshot folder")]
    Name(String),
    /// A file is missing or unreadable.
    #[error("{path}: {message}")]
    Read {
        /// The file, relative to the workspace.
        path: String,
        /// What went wrong.
        message: String,
    },
    /// A file is not the JSON a sync writes.
    #[error("{path} is not a Splunk snapshot file: {message}")]
    Parse {
        /// The file, relative to the workspace.
        path: String,
        /// What went wrong.
        message: String,
    },
}

/// The folder of `tenant`'s snapshot in the workspace at `root`.
#[must_use]
pub fn folder(root: &Path, tenant: &str) -> PathBuf {
    root.join(OPENTIDE_DIR).join(FOLDER).join(tenant)
}

/// The tenants that have a snapshot in the workspace at `root`, sorted: the
/// folders that hold a `meta.json`.
pub fn tenants(fs: &dyn FileSystem, root: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(&root.join(OPENTIDE_DIR).join(FOLDER)) else {
        return Vec::new();
    };
    let mut out: Vec<String> = entries
        .into_iter()
        .filter(|entry| entry.kind == EntryKind::Dir && is_folder_name(&entry.name))
        .filter(|entry| {
            fs.kind(&folder(root, &entry.name).join(META_FILE))
                .is_ok_and(|kind| kind == EntryKind::File)
        })
        .map(|entry| entry.name)
        .collect();
    out.sort();
    out
}

fn shown(tenant: &str, file: &str) -> String {
    format!("{OPENTIDE_DIR}/{FOLDER}/{tenant}/{file}")
}

fn read_file<T: for<'de> Deserialize<'de>>(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
    file: &str,
) -> Result<Option<T>, SnapshotError> {
    let path = folder(root, tenant).join(file);
    let bytes = match fs.read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => {
            return Err(SnapshotError::Read {
                path: shown(tenant, file),
                message: error.to_string(),
            });
        }
    };
    serde_json::from_slice(&bytes)
        .map(Some)
        .map_err(|error| SnapshotError::Parse {
            path: shown(tenant, file),
            message: error.to_string(),
        })
}

/// `tenant`'s snapshot in the workspace at `root`, `None` when it has none
/// (no `meta.json`).
///
/// # Errors
///
/// A tenant name that cannot name a folder, or a file that cannot be read
/// or is not what a sync writes (a `meta.json` without `macros.json`
/// included).
pub fn read(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
) -> Result<Option<(Snapshot, Meta)>, SnapshotError> {
    if !is_folder_name(tenant) {
        return Err(SnapshotError::Name(tenant.to_owned()));
    }
    let Some(meta) = read_file::<Meta>(fs, root, tenant, META_FILE)? else {
        return Ok(None);
    };
    let snapshot = read_file::<Snapshot>(fs, root, tenant, MACROS_FILE)?.ok_or_else(|| {
        SnapshotError::Read {
            path: shown(tenant, MACROS_FILE),
            message: "missing: run opentide sync splunk again".to_owned(),
        }
    })?;
    let url = shown_url(&meta.url);
    Ok(Some((snapshot, Meta { url, ..meta })))
}

/// Every tenant with a committed snapshot in the workspace at `root`, with
/// the stanzas resolution reads. A snapshot that cannot be read is left out
/// and given to `unread` with why: its tenant then resolves as without one.
pub fn resolvable(
    fs: &dyn FileSystem,
    root: &Path,
    mut unread: impl FnMut(&str, &SnapshotError),
) -> std::collections::BTreeMap<String, std::sync::Arc<[Macro]>> {
    tenants(fs, root)
        .into_iter()
        .filter_map(|tenant| match read(fs, root, &tenant) {
            Ok(Some((snapshot, _))) => Some((tenant, snapshot.resolvable().into())),
            Ok(None) => None,
            Err(error) => {
                unread(&tenant, &error);
                None
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    const FIXTURE: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../testdata/conformance/specifications-splunk-macros/snapshot/splunk-prod"
    );

    fn fixture(file: &str) -> String {
        std::fs::read_to_string(Path::new(FIXTURE).join(file)).unwrap_or_default()
    }

    fn with_fixture() -> MemoryFs {
        let fs = MemoryFs::new();
        let dir = "/ws/.opentide/catalogs/splunk/splunk-prod";
        fs.write(format!("{dir}/meta.json"), fixture("meta.json"));
        fs.write(format!("{dir}/macros.json"), fixture("macros.json"));
        fs
    }

    /// The spec's snapshot reads, and writes back byte for byte.
    #[test]
    fn the_fixture_snapshot_reads_and_writes_back_the_same_bytes() {
        let fs = with_fixture();
        let root = Path::new("/ws");
        assert_eq!(tenants(&fs, root), ["splunk-prod"]);
        let (snapshot, meta) = read(&fs, root, "splunk-prod").unwrap().unwrap();
        assert_eq!(meta.tenant, "splunk-prod");
        assert_eq!(meta.url, "https://splunk.example.com:8089");
        assert_eq!(snapshot.macros.len(), 5);
        assert_eq!(text(&snapshot), fixture("macros.json"));
        assert_eq!(text(&meta), fixture("meta.json"));
        assert_eq!(Snapshot::new(snapshot.macros.clone()), snapshot);
        let resolvable = snapshot.resolvable();
        assert_eq!(resolvable.len(), 5);
        assert_eq!(resolvable[0].stanza(), "drop_dm_object_name(1)");
        assert_eq!(resolvable[0].app.as_deref(), Some("DA-ESS-ContentUpdate"));
        assert_eq!(resolvable[0].origin, Origin::Snapshot);
        let all = super::resolvable(&fs, root, |_, _| panic!("reads"));
        assert_eq!(all.get("splunk-prod").map(|m| m.len()), Some(5));
    }

    /// A folder whose name is no tenant's folder, and a file, are no snapshot.
    #[test]
    fn a_folder_that_names_no_tenant_is_no_snapshot() {
        let fs = with_fixture();
        let splunk = "/ws/.opentide/catalogs/splunk";
        assert!(!is_folder_name("not/a:tenant"));
        fs.write(format!("{splunk}/a:b/meta.json"), fixture("meta.json"));
        fs.write(format!("{splunk}/readme"), "x");
        fs.create_dir(format!("{splunk}/empty"));
        assert_eq!(tenants(&fs, Path::new("/ws")), ["splunk-prod"]);
    }

    /// The URL a snapshot reports is the one `shown_url` prints: a
    /// credential, a query and a fragment in `meta.json` are not given back.
    #[test]
    fn the_url_read_is_the_shown_one() {
        let fs = with_fixture();
        let meta = Meta::new(
            "2026-01-01T00:00:00Z".into(),
            "splunk-prod".into(),
            "https://user:secret@splunk.example.com:8089/mgmt/?token=x#frag".into(),
        );
        fs.write(
            "/ws/.opentide/catalogs/splunk/splunk-prod/meta.json",
            text(&meta),
        );
        let (_, read) = read(&fs, Path::new("/ws"), "splunk-prod").unwrap().unwrap();
        assert_eq!(read.url, "https://splunk.example.com:8089/mgmt");
        assert_eq!(read.tenant, "splunk-prod");
        assert_eq!(read.taken, "2026-01-01T00:00:00Z");
    }

    /// A disabled or private stanza is no macro a saved search can call.
    #[test]
    fn disabled_and_private_stanzas_are_left_out() {
        let base = SnapshotMacro {
            app: "search".into(),
            definition: "x".into(),
            name: "m".into(),
            sharing: "app".into(),
            stanza: "m".into(),
            ..SnapshotMacro::default()
        };
        assert!(base.as_macro().is_some());
        let disabled = SnapshotMacro {
            disabled: true,
            ..base.clone()
        };
        assert!(disabled.as_macro().is_none());
        let private = SnapshotMacro {
            sharing: "user".into(),
            ..base
        };
        assert!(private.as_macro().is_none());
    }

    /// No `meta.json`: no snapshot; `meta.json` alone, or a file that is
    /// not a snapshot's: an error, which `resolvable` leaves out.
    #[test]
    fn a_missing_or_broken_snapshot_is_said() {
        let fs = MemoryFs::new();
        let root = Path::new("/ws");
        assert_eq!(read(&fs, root, "t").unwrap(), None);
        assert!(matches!(
            read(&fs, root, "a/b"),
            Err(SnapshotError::Name(_))
        ));
        fs.write(
            "/ws/.opentide/catalogs/splunk/t/meta.json",
            fixture("meta.json"),
        );
        let missing = read(&fs, root, "t").unwrap_err();
        assert!(
            missing.to_string().contains("run opentide sync splunk"),
            "{missing}"
        );
        // The path is the workspace's, as a user finds the file.
        assert!(
            matches!(&missing, SnapshotError::Read { path, .. }
                if path == ".opentide/catalogs/splunk/t/macros.json"),
            "{missing:?}"
        );
        fs.write("/ws/.opentide/catalogs/splunk/t/macros.json", "[]");
        let broken = read(&fs, root, "t").unwrap_err();
        assert!(
            matches!(&broken, SnapshotError::Parse { path, .. }
                if path == ".opentide/catalogs/splunk/t/macros.json"),
            "{broken:?}"
        );
        assert!(
            broken.to_string().starts_with(
                ".opentide/catalogs/splunk/t/macros.json is not a Splunk snapshot file"
            ),
            "{broken}"
        );
        let mut told = Vec::new();
        assert!(super::resolvable(&fs, root, |tenant, _| told.push(tenant.to_owned())).is_empty());
        assert_eq!(told, ["t"]);
    }

    /// Only a file that is not there is no snapshot: one that cannot be read
    /// (here a folder where `meta.json` should be) is said, with its path.
    #[test]
    fn an_unreadable_meta_file_is_said_not_taken_for_no_snapshot() {
        let fs = MemoryFs::new();
        let root = Path::new("/ws");
        fs.create_dir("/ws/.opentide/catalogs/splunk/t/meta.json");
        let unread = read(&fs, root, "t").unwrap_err();
        assert!(
            matches!(&unread, SnapshotError::Read { path, .. }
                if path == ".opentide/catalogs/splunk/t/meta.json"),
            "{unread:?}"
        );
    }
}

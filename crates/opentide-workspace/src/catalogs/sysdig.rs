//! A Sysdig Secure tenant's snapshot (#3452): what `opentide sync sysdig`
//! reads from the tenant and writes into the workspace, at
//! `.opentide/catalogs/sysdig/<tenant>/`, for validation, the editor and the
//! SDKs to read as data.
//!
//! Five files, each written as [`Snapshot::files`] writes it: sorted, two
//! spaces of indentation, one newline at the end, so that the same tenant
//! gives the same bytes and a sync after Sysdig changed shows that change as
//! a git diff:
//!
//! - `policies.json`: the runtime policies ([`Policy`]), by type, name, id;
//! - `macros.json` and `lists.json`: every definition of each macro
//!   ([`Macro`]) and list ([`List`]), by name, id; a name the tenant
//!   `append`s to has one entry per definition;
//! - `rules.json`: the rules' names, ids, sources and publishers ([`Rule`]),
//!   by name, id; never a rule's condition;
//! - `meta.json`: when the snapshot last changed, the tenant's URL and the
//!   counts ([`Meta`]).
//!
//! The snapshot holds what the tenant serves to the user's own workspace:
//! it is never bundled with opentide.

use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::fs::{EntryKind, FileSystem};
use crate::root::OPENTIDE_DIR;

/// The folder under `.opentide/` that holds every tenant's snapshot.
pub const FOLDER: &str = "catalogs/sysdig";

/// The data files, in the order a sync writes and a check compares them.
pub const DATA_FILES: [&str; 4] = ["policies.json", "macros.json", "lists.json", "rules.json"];

/// The file that says when the snapshot last changed.
pub const META_FILE: &str = "meta.json";

/// A runtime policy.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Policy {
    /// The policy's id: what a rule's block names.
    pub id: i64,
    /// Its name, unique only within its type.
    pub name: String,
    /// Its type: the event source family it holds rules of (`falco`,
    /// `awscloudtrail`, `k8s_audit`, ...).
    #[serde(rename = "type")]
    pub kind: String,
    /// Whether it is enabled.
    pub enabled: bool,
    /// Who made it: `Sysdig`, or `Secure UI` for the tenant's own.
    pub origin: String,
    /// The Sysdig template it comes from; above 0 for a policy Sysdig
    /// manages ([`Policy::managed`]).
    #[serde(rename = "templateId")]
    pub template_id: i64,
    /// The rules it holds, sorted.
    #[serde(rename = "ruleNames")]
    pub rule_names: Vec<String>,
}

impl Policy {
    /// Whether Sysdig manages the policy (it comes from a template).
    #[must_use]
    pub fn managed(&self) -> bool {
        self.template_id > 0
    }
}

/// One definition of a Falco macro.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Macro {
    /// The definition's id.
    pub id: i64,
    /// The macro's name.
    pub name: String,
    /// Its condition, as the tenant serves it.
    pub condition: String,
    /// Who published it: `Sysdig`, or `Secure UI` for the tenant's own.
    pub origin: String,
    /// The published version, as Sysdig names it (`versionId`).
    pub version: String,
    /// Whether it appends to an earlier definition of the name.
    pub append: bool,
}

/// One definition of a Falco list.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct List {
    /// The definition's id.
    pub id: i64,
    /// The list's name.
    pub name: String,
    /// Its items, in the tenant's order.
    pub items: Vec<String>,
    /// Who published it.
    pub origin: String,
    /// The published version (`versionId`).
    pub version: String,
    /// Whether it appends to an earlier definition of the name.
    pub append: bool,
}

/// A rule the tenant has: its name and where it comes from, not its
/// condition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rule {
    /// The rule's id.
    pub id: i64,
    /// Its name.
    pub name: String,
    /// Its event source (`syscall`, `awscloudtrail`, ...).
    pub source: String,
    /// Who published it.
    pub origin: String,
}

/// How many of each a snapshot holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counts {
    /// Policies.
    pub policies: usize,
    /// Macro definitions.
    pub macros: usize,
    /// List definitions.
    pub lists: usize,
    /// Rules.
    pub rules: usize,
}

/// `meta.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Meta {
    /// When a sync last changed the data files (RFC 3339, UTC).
    pub synced_at: String,
    /// The tenant's URL.
    pub url: String,
    /// The counts.
    pub counts: Counts,
}

/// A tenant's snapshot.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Snapshot {
    /// The runtime policies.
    pub policies: Vec<Policy>,
    /// The macros' definitions.
    pub macros: Vec<Macro>,
    /// The lists' definitions.
    pub lists: Vec<List>,
    /// The rules.
    pub rules: Vec<Rule>,
}

impl Snapshot {
    /// The snapshot in its order: policies by type, name and id (and each
    /// policy's rule names sorted); macros, lists and rules by name and id.
    #[must_use]
    pub fn sorted(mut self) -> Self {
        for policy in &mut self.policies {
            policy.rule_names.sort();
        }
        self.policies
            .sort_by(|a, b| (&a.kind, &a.name, a.id).cmp(&(&b.kind, &b.name, b.id)));
        self.macros
            .sort_by(|a, b| (&a.name, a.id).cmp(&(&b.name, b.id)));
        self.lists
            .sort_by(|a, b| (&a.name, a.id).cmp(&(&b.name, b.id)));
        self.rules
            .sort_by(|a, b| (&a.name, a.id).cmp(&(&b.name, b.id)));
        self
    }

    /// The counts.
    #[must_use]
    pub fn counts(&self) -> Counts {
        Counts {
            policies: self.policies.len(),
            macros: self.macros.len(),
            lists: self.lists.len(),
            rules: self.rules.len(),
        }
    }

    /// The data files' names and texts, in [`DATA_FILES`]' order, of the
    /// snapshot as [`sorted`](Self::sorted) orders it.
    #[must_use]
    pub fn files(&self) -> Vec<(&'static str, String)> {
        let sorted = self.clone().sorted();
        vec![
            (DATA_FILES[0], text(&sorted.policies)),
            (DATA_FILES[1], text(&sorted.macros)),
            (DATA_FILES[2], text(&sorted.lists)),
            (DATA_FILES[3], text(&sorted.rules)),
        ]
    }

    /// The policies whose type is `kind`.
    pub fn policies_of<'a>(&'a self, kind: &'a str) -> impl Iterator<Item = &'a Policy> + 'a {
        self.policies
            .iter()
            .filter(move |policy| policy.kind == kind)
    }

    /// The policy with this id.
    #[must_use]
    pub fn policy(&self, id: i64) -> Option<&Policy> {
        self.policies.iter().find(|policy| policy.id == id)
    }
}

/// `value` as a snapshot file writes it.
#[must_use]
pub fn text<T: Serialize + ?Sized>(value: &T) -> String {
    // Serialising these types cannot fail: their maps have string keys.
    let mut out = serde_json::to_string_pretty(value).unwrap_or_default();
    out.push('\n');
    out
}

/// Whether `tenant` can name a snapshot's folder: not empty, not `.` or
/// `..`, no path separator, no control character, no leading dot.
#[must_use]
pub fn is_folder_name(tenant: &str) -> bool {
    !tenant.is_empty()
        && !tenant.starts_with('.')
        && !tenant
            .chars()
            .any(|c| c == '/' || c == '\\' || c == ':' || c.is_control())
}

/// The folder of `tenant`'s snapshot in the workspace at `root`.
#[must_use]
pub fn folder(root: &Path, tenant: &str) -> PathBuf {
    root.join(OPENTIDE_DIR).join(FOLDER).join(tenant)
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
    #[error("{path} is not a Sysdig snapshot file: {message}")]
    Parse {
        /// The file, relative to the workspace.
        path: String,
        /// What went wrong.
        message: String,
    },
}

/// The tenants that have a snapshot in the workspace at `root`, sorted.
pub fn tenants(fs: &dyn FileSystem, root: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(&root.join(OPENTIDE_DIR).join(FOLDER)) else {
        return Vec::new();
    };
    let mut out: Vec<String> = entries
        .into_iter()
        .filter(|entry| entry.kind == EntryKind::Dir && is_folder_name(&entry.name))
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
/// or is not what a sync writes.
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
    let required = |file: &str| SnapshotError::Read {
        path: shown(tenant, file),
        message: "missing: run opentide sync sysdig again".to_owned(),
    };
    let snapshot = Snapshot {
        policies: read_file(fs, root, tenant, DATA_FILES[0])?
            .ok_or_else(|| required(DATA_FILES[0]))?,
        macros: read_file(fs, root, tenant, DATA_FILES[1])?
            .ok_or_else(|| required(DATA_FILES[1]))?,
        lists: read_file(fs, root, tenant, DATA_FILES[2])?
            .ok_or_else(|| required(DATA_FILES[2]))?,
        rules: read_file(fs, root, tenant, DATA_FILES[3])?
            .ok_or_else(|| required(DATA_FILES[3]))?,
    };
    Ok(Some((snapshot, meta)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    fn policy(id: i64, name: &str, kind: &str, template_id: i64, rules: &[&str]) -> Policy {
        Policy {
            id,
            name: name.to_owned(),
            kind: kind.to_owned(),
            enabled: true,
            origin: "Secure UI".to_owned(),
            template_id,
            rule_names: rules.iter().map(|rule| (*rule).to_owned()).collect(),
        }
    }

    fn rule(id: i64, name: &str) -> Rule {
        Rule {
            id,
            name: name.to_owned(),
            source: "syscall".to_owned(),
            origin: "Secure UI".to_owned(),
        }
    }

    fn snapshot() -> Snapshot {
        Snapshot {
            policies: vec![
                policy(3, "Zeta", "falco", 0, &["b", "a"]),
                policy(2, "Alpha", "okta", 7, &[]),
                policy(1, "Zeta", "falco", 0, &[]),
                policy(4, "Beta", "falco", 0, &[]),
            ],
            macros: vec![
                Macro {
                    id: 9,
                    name: "m".into(),
                    condition: "x".into(),
                    origin: "Sysdig".into(),
                    version: "1.0".into(),
                    append: false,
                },
                Macro {
                    id: 2,
                    name: "m".into(),
                    condition: "y".into(),
                    origin: "Secure UI".into(),
                    version: String::new(),
                    append: true,
                },
            ],
            lists: vec![List {
                id: 5,
                name: "l".into(),
                items: vec!["z".into(), "a".into()],
                origin: "Sysdig".into(),
                version: "1.0".into(),
                append: false,
            }],
            rules: vec![rule(8, "b"), rule(7, "a"), rule(6, "b")],
        }
    }

    #[test]
    fn a_snapshot_sorts_by_type_name_and_id_and_keeps_list_items_in_order() {
        let sorted = snapshot().sorted();
        let policies: Vec<(i64, &str)> = sorted
            .policies
            .iter()
            .map(|policy| (policy.id, policy.kind.as_str()))
            .collect();
        assert_eq!(
            policies,
            [(4, "falco"), (1, "falco"), (3, "falco"), (2, "okta")]
        );
        assert_eq!(sorted.policies[2].rule_names, ["a", "b"]);
        let macros: Vec<i64> = sorted.macros.iter().map(|m| m.id).collect();
        assert_eq!(macros, [2, 9]);
        let rules: Vec<i64> = sorted.rules.iter().map(|r| r.id).collect();
        assert_eq!(rules, [7, 6, 8]);
        assert_eq!(sorted.lists[0].items, ["z", "a"]);
    }

    #[test]
    fn the_files_are_the_same_bytes_whatever_the_order_given() {
        let mut shuffled = snapshot();
        shuffled.policies.reverse();
        shuffled.rules.reverse();
        shuffled.macros.reverse();
        assert_eq!(snapshot().files(), shuffled.files());
        let files = snapshot().files();
        let names: Vec<&str> = files.iter().map(|(name, _)| *name).collect();
        assert_eq!(names, DATA_FILES);
        let (_, policies) = &files[0];
        assert!(policies.ends_with("]\n"), "{policies}");
        assert!(policies.contains("\n  {\n    \"id\": 4,\n"), "{policies}");
        assert!(policies.contains("\"type\": \"falco\""), "{policies}");
        assert!(policies.contains("\"templateId\": 0"), "{policies}");
        assert!(policies.contains("\"ruleNames\": ["), "{policies}");
    }

    #[test]
    fn a_policy_from_a_template_is_managed() {
        assert!(policy(1, "p", "falco", 1, &[]).managed());
        assert!(!policy(1, "p", "falco", 0, &[]).managed());
        assert!(!policy(1, "p", "falco", -1, &[]).managed());
    }

    #[test]
    fn counts_and_lookups() {
        let snapshot = snapshot();
        assert_eq!(
            snapshot.counts(),
            Counts {
                policies: 4,
                macros: 2,
                lists: 1,
                rules: 3
            }
        );
        assert_eq!(snapshot.policies_of("falco").count(), 3);
        assert_eq!(snapshot.policies_of("okta").count(), 1);
        assert_eq!(snapshot.policy(2).map(|p| p.name.as_str()), Some("Alpha"));
        assert!(snapshot.policy(99).is_none());
    }

    #[test]
    fn only_a_plain_name_names_a_folder() {
        for good in ["eu3", "prod-eu", "Prod EU", "é"] {
            assert!(is_folder_name(good), "{good}");
        }
        for bad in ["", ".", "..", ".hidden", "a/b", "a\\b", "c:", "a\nb"] {
            assert!(!is_folder_name(bad), "{bad:?}");
        }
    }

    fn written(snapshot: &Snapshot, tenant: &str) -> MemoryFs {
        let root = Path::new("/ws");
        let mut files: Vec<(PathBuf, String)> = snapshot
            .files()
            .into_iter()
            .map(|(name, text)| (folder(root, tenant).join(name), text))
            .collect();
        let meta = Meta {
            synced_at: "2026-12-10T00:00:00Z".into(),
            url: "https://sysdig.invalid".into(),
            counts: snapshot.counts(),
        };
        files.push((folder(root, tenant).join(META_FILE), text(&meta)));
        let fs = MemoryFs::new();
        for (path, text) in files {
            fs.write(path, text);
        }
        fs
    }

    #[test]
    fn a_snapshot_reads_back_as_written() {
        let fs = written(&snapshot(), "eu3");
        let root = Path::new("/ws");
        let (read_back, meta) = read(&fs, root, "eu3").unwrap().unwrap();
        assert_eq!(read_back, snapshot().sorted());
        assert_eq!(meta.counts.rules, 3);
        assert_eq!(meta.url, "https://sysdig.invalid");
        assert_eq!(tenants(&fs, root), ["eu3"]);
        assert_eq!(read(&fs, root, "other").unwrap(), None);
        assert!(matches!(
            read(&fs, root, "../x"),
            Err(SnapshotError::Name(_))
        ));
    }

    #[test]
    fn a_missing_or_broken_data_file_is_an_error_naming_it() {
        let root = Path::new("/ws");
        let meta = text(&Meta {
            synced_at: String::new(),
            url: String::new(),
            counts: Counts::default(),
        });
        let fs = MemoryFs::new();
        fs.write(folder(root, "eu3").join(META_FILE), meta.clone());
        let error = read(&fs, root, "eu3").unwrap_err();
        assert_eq!(
            error.to_string(),
            ".opentide/catalogs/sysdig/eu3/policies.json: missing: run opentide sync sysdig again"
        );
        let fs = MemoryFs::new();
        fs.write(folder(root, "eu3").join(META_FILE), meta);
        fs.write(folder(root, "eu3").join("policies.json"), "{");
        let error = read(&fs, root, "eu3").unwrap_err();
        assert!(
            error.to_string().starts_with(
                ".opentide/catalogs/sysdig/eu3/policies.json is not a Sysdig snapshot file"
            ),
            "{error}"
        );
    }
}

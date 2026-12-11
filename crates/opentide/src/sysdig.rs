//! A Sysdig Secure tenant's snapshot (#3452): what `opentide sync sysdig`
//! wrote into the workspace at `.opentide/catalogs/sysdig/<tenant>/`, read
//! as data ([`Workspace::sysdig_snapshot`](crate::Workspace::sysdig_snapshot)).
//! The files' format is sysdig-1.1's "Tenant snapshot"; a type serialises
//! (`serde`) to its file's JSON.

use serde::Serialize;

pub use opentide_workspace::catalogs::sysdig::{List, Macro, Meta, Policy, Rule, Snapshot};

use crate::Error;

/// A tenant's snapshot and its `meta.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct SysdigSnapshot {
    /// `meta.json`: the tenant, its URL (without a user, password, query or
    /// fragment, whatever the file holds) and when the snapshot was taken.
    pub meta: Meta,
    /// The policies, rules, macros and lists.
    #[serde(flatten)]
    pub snapshot: Snapshot,
}

/// The code of a snapshot file that is not what `opentide sync sysdig`
/// writes.
pub const SNAPSHOT_INVALID: &str = "sysdig_snapshot_invalid";

impl crate::Workspace {
    /// The tenants with a Sysdig snapshot in the workspace, sorted: the
    /// folders that hold a `meta.json`, so [`Self::sysdig_snapshot`] never
    /// answers `None` for one.
    ///
    /// ```
    /// let ws = opentide::Workspace::from_files("/ws", [
    ///     (".opentide/catalogs/sysdig/eu3/meta.json", "{}"),
    /// ])?;
    /// assert_eq!(ws.sysdig_tenants(), ["eu3"]);
    /// # Ok::<(), opentide::Error>(())
    /// ```
    pub fn sysdig_tenants(&self) -> Vec<String> {
        opentide_workspace::catalogs::sysdig::tenants(
            self.inner().fs().as_ref(),
            self.inner().root(),
        )
    }

    /// `tenant`'s Sysdig snapshot, `None` when the workspace has none.
    ///
    /// ```
    /// let ws = opentide::Workspace::from_files("/ws", [
    ///     (".opentide/catalogs/sysdig/eu3/meta.json",
    ///      r#"{"taken": "2026-12-10T00:00:00Z", "tenant": "eu3", "url": "https://sysdig.invalid"}"#),
    ///     (".opentide/catalogs/sysdig/eu3/policies.json",
    ///      r#"[{"enabled": true, "id": 12, "managed": false, "name": "Runtime", "type": "falco"}]"#),
    ///     (".opentide/catalogs/sysdig/eu3/rules.json", "[]"),
    ///     (".opentide/catalogs/sysdig/eu3/macros.json", "[]"),
    ///     (".opentide/catalogs/sysdig/eu3/lists.json", "[]"),
    /// ])?;
    /// let synced = ws.sysdig_snapshot("eu3")?.expect("a snapshot");
    /// assert_eq!(synced.meta.url, "https://sysdig.invalid");
    /// assert_eq!(synced.snapshot.policy(12).map(|policy| policy.name.as_str()), Some("Runtime"));
    /// assert!(ws.sysdig_snapshot("other")?.is_none());
    /// # Ok::<(), opentide::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::Usage`] (`usage_invalid_value`) for a `tenant` that cannot
    /// name a folder; [`Error::Io`] for a file that cannot be read, or a
    /// data file missing beside `meta.json`; [`Error::Configuration`]
    /// ([`SNAPSHOT_INVALID`]) for a file that is not what a sync writes.
    pub fn sysdig_snapshot(&self, tenant: &str) -> Result<Option<SysdigSnapshot>, Error> {
        use opentide_workspace::catalogs::sysdig::{SnapshotError, read};
        match read(self.inner().fs().as_ref(), self.inner().root(), tenant) {
            Ok(found) => Ok(found.map(|(snapshot, meta)| SysdigSnapshot { meta, snapshot })),
            Err(error @ SnapshotError::Name(_)) => Err(Error::Usage {
                code: "usage_invalid_value",
                message: error.to_string(),
            }),
            Err(SnapshotError::Read { path, message }) => Err(Error::Io {
                path: self.inner().root().join(path),
                message,
            }),
            Err(error @ SnapshotError::Parse { .. }) => Err(Error::Configuration {
                code: SNAPSHOT_INVALID,
                message: error.to_string(),
            }),
        }
    }
}

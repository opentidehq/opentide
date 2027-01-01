//! The deployment state shards: one `<uuid>.json` per rule under
//! `.opentide/states/deployment/`, each `(platform, tenant)` bound to the id
//! the platform gave the rule. [`bindings`] reads them for the catalogue's
//! `deployment`: a shard that fails a check of `parse` (its schema, its
//! `object_uuid`, a platform that keeps ids, each tenant and id in shape) is
//! skipped there as a whole; `validate` reports it. [`shard`] models one
//! shard for a run that changes it, and [`record_created`] and
//! [`record_deleted`] write it back.

use std::collections::HashMap;
use std::path::Path;

use indexmap::IndexMap;
use serde::Serialize;

use crate::fs::{EntryKind, FileSystem};

pub mod delete;
pub mod exclusions;
pub mod fold;
pub mod fold_named;
pub mod inflight;
pub mod lock;
pub mod migrate;
pub mod replay;
pub mod retire;
pub mod retire_named;
pub mod shard;
mod slot;
pub mod sysdig;
mod write;

pub use write::{
    falco_record_write, inflight_created, inflight_deleted, inflight_derived, inflight_forgotten,
    inflight_joined, inflight_released, inflight_superseded, inflight_sysdig, inflight_sysdig_used,
    inflight_unbound, inflight_used, macros_record_write, record_created, record_deleted,
    record_sysdig, settle_joined,
};

/// The `schema` a shard declares.
pub const SCHEMA_ID: &str = "deployment.state::1.0";
/// Platforms whose deployer addresses the remote rule by a vendor id, in the
/// platform table's order ([`opentide_schema::platforms::state_platforms`]).
pub fn state_platforms() -> Vec<&'static str> {
    opentide_schema::platforms::state_platforms()
}
/// Whether a shard may bind *platform*'s rules to ids: a built-in platform
/// whose deployer addresses the remote rule by a vendor id
/// ([`state_platforms`]), or a platform plugin's (UC-4.5b, #835): an
/// identifier (lower case letters, digits and `_`, starting with a letter)
/// that no built-in platform has. Whether that plugin is installed where the
/// shard is read does not matter: the shard is the deploying run's record.
pub fn stores_ids(platform: &str) -> bool {
    opentide_schema::platforms::get(platform).is_some_and(|row| row.external_id.is_stored())
        || (!crate::validate::objects::PLATFORMS.contains(&platform)
            && platform.starts_with(|ch: char| ch.is_ascii_lowercase())
            && platform
                .bytes()
                .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_'))
}

/// One binding, as `info catalog` lists it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Binding {
    /// The platform the rule is deployed to (`sentinel`).
    pub platform: String,
    /// The tenant's name.
    pub tenant: String,
    /// Always `true`: a binding is a deployed rule.
    pub deployed: bool,
    /// The platform's id of the rule.
    pub rule_id: String,
}

/// A shard's [`Binding`], and whether it names a Sysdig tuning (its
/// object's `tuning`): a binding names its tuning, so no other tuning of
/// that name is created (sysdig-1.1, line 591). `false` on any other
/// platform.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct ShardBinding {
    /// The binding.
    pub binding: Binding,
    /// Whether it names a Sysdig tuning.
    pub tuning: bool,
}

/// Whether `text` is a UUID in lowercase canonical form
/// (`xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`, [`opentide_core::ids::is_canonical`]).
pub fn is_canonical_uuid(text: &str) -> bool {
    opentide_core::ids::is_canonical(text)
}

/// The bindings of one shard's text, or `None` when any part is refused:
/// JSON that is not a shard, a `schema` other than [`SCHEMA_ID`], an
/// `object_uuid` other than the file's stem, a platform that keeps no ids,
/// a tenant that is blank or padded, or an id that is not a string, is blank
/// or is not in its platform's shape.
fn parse(stem: &str, text: &str) -> Option<Vec<ShardBinding>> {
    #[derive(serde::Deserialize)]
    struct Shard {
        schema: Option<serde_json::Value>,
        object_uuid: Option<serde_json::Value>,
        // Ordered as written: the tenants' order is the file's.
        platforms: Option<IndexMap<String, IndexMap<String, serde_json::Value>>>,
    }
    let shard: Shard = serde_json::from_str(text).ok()?;
    if shard.schema.as_ref().and_then(serde_json::Value::as_str) != Some(SCHEMA_ID)
        || shard
            .object_uuid
            .as_ref()
            .and_then(serde_json::Value::as_str)
            != Some(stem)
    {
        return None;
    }
    let platforms = shard.platforms?;
    let mut bindings = Vec::new();
    for (platform, tenants) in platforms {
        if !stores_ids(&platform) {
            return None;
        }
        for (tenant, id) in tenants {
            let (id, tuning) = if platform == sysdig::PLATFORM {
                // A Sysdig binding is an object; a bare id is out of shape.
                let (id, recorded) = sysdig::read(&id).ok()?;
                (id, recorded.tuning)
            } else {
                let serde_json::Value::String(id) = id else {
                    return None;
                };
                (id, false)
            };
            if tenant.trim().is_empty()
                || tenant != tenant.trim()
                || id.trim().is_empty()
                || id_kind(&platform).shape_problem(&id).is_some()
            {
                return None;
            }
            bindings.push(ShardBinding {
                binding: Binding {
                    platform: platform.clone(),
                    tenant,
                    deployed: true,
                    rule_id: id,
                },
                tuning,
            });
        }
    }
    Some(bindings)
}

/// How *platform* stores its external ids ([`opentide_schema::platforms`]).
/// The tests add one patterned platform the table does not have yet.
pub(crate) fn id_kind(platform: &str) -> opentide_schema::platforms::ExternalId {
    #[cfg(test)]
    if platform == test_platform::PATTERNED {
        return test_platform::KIND;
    }
    opentide_schema::platforms::external_id_kind(platform)
}

/// A test-only platform whose ids are patterned text, until the table has
/// one (Bitdefender, Graylog, Exabeam, Google SecOps).
#[cfg(test)]
pub(crate) mod test_platform {
    use opentide_schema::platforms::{ExternalId, IdPattern};

    /// Its identifier: a plugin's to the table, so it stores ids.
    pub(crate) const PATTERNED: &str = "patterned_test";
    /// Its ids: 24 lower-case hex digits, as Graylog's and Bitdefender's.
    pub(crate) const KIND: ExternalId = ExternalId::Text {
        pattern: Some(IdPattern {
            regex: "[0-9a-f]{24}",
            shape: "24 lower-case hex digits",
        }),
    };
}

/// Each rule's bindings, by its canonical UUID, from
/// `<workspace>/.opentide/states/deployment/*.json`. The folder is listed
/// once; a shard that cannot be used is skipped ([`bindings_whole`] names
/// it).
pub fn bindings(fs: &dyn FileSystem, workspace: &Path) -> HashMap<String, Vec<Binding>> {
    bindings_whole(fs, workspace).0
}

/// [`bindings`], and the file names of the shards that could not be used
/// (unreadable, not UTF-8, or not a shard), in name order: when there are
/// any, the bindings are not known to be whole.
pub fn bindings_whole(
    fs: &dyn FileSystem,
    workspace: &Path,
) -> (HashMap<String, Vec<Binding>>, Vec<String>) {
    let (found, unusable) = shard_bindings_whole(fs, workspace);
    let found = found
        .into_iter()
        .map(|(uuid, found)| (uuid, found.into_iter().map(|found| found.binding).collect()))
        .collect();
    (found, unusable)
}

/// [`bindings_whole`], each binding with whether it names a Sysdig tuning
/// ([`ShardBinding`]).
// unproved(pending #5279): every shard listed is read, named as unusable, or gone by then
pub fn shard_bindings_whole(
    fs: &dyn FileSystem,
    workspace: &Path,
) -> (HashMap<String, Vec<ShardBinding>>, Vec<String>) {
    let folder = workspace
        .join(".opentide")
        .join("states")
        .join("deployment");
    let mut entries = match fs.read_dir_if_present(&folder) {
        Ok(entries) => entries.unwrap_or_default(),
        // One that cannot be listed holds unknown shards.
        Err(_) => {
            let unusable = vec![folder.to_string_lossy().into_owned()];
            return (HashMap::new(), unusable);
        }
    };
    entries.sort_by(|a, b| a.file_name.cmp(&b.file_name));
    let mut out = HashMap::new();
    let mut unusable = Vec::new();
    for entry in entries {
        let Some(stem) = entry.name.strip_suffix(".json") else {
            continue;
        };
        let broken =
            entry.kind == EntryKind::Other && fs.kind(&folder.join(&entry.file_name)).is_err();
        if !(entry.kind == EntryKind::File || broken) || !is_canonical_uuid(stem) {
            continue;
        }
        let path = folder.join(&entry.file_name);
        let found = fs
            .read(&path)
            .ok()
            .and_then(|bytes| String::from_utf8(bytes).ok())
            .and_then(|text| parse(stem, &text));
        match found {
            Some(found) => {
                out.insert(stem.to_owned(), found);
            }
            // Another tenant's delete removed it since the listing: it binds nothing.
            None if shard::gone(fs, &path) => {}
            None => unusable.push(entry.name.clone()),
        }
    }
    (out, unusable)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    /// The catalogue lists a Sysdig binding by its rule id, and skips a
    /// shard whose binding is out of shape: a bare id is (#3448).
    #[test]
    fn a_sysdig_binding_lists_by_its_id_and_a_bare_one_not_at_all() {
        let fs = MemoryFs::new();
        let dir = Path::new("/ws/.opentide/states/deployment");
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        fs.write(
            dir.join(format!("{UUID}.json")),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"sysdig": {{"eu": {{"id": "20482", "name": "Shell", "policies": [7]}}, "us": {{"id": "5", "name": "Other", "policies": [], "tuning": true}}}}}}}}"#
            ),
        );
        fs.write(
            dir.join(format!("{other}.json")),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{other}", "platforms": {{"sysdig": {{"eu": {{"id": "1", "policies": [7]}}}}}}}}"#
            ),
        );
        let found = bindings(&fs, Path::new("/ws"));
        let ids: Vec<(&str, &str)> = found[UUID]
            .iter()
            .map(|binding| (binding.tenant.as_str(), binding.rule_id.as_str()))
            .collect();
        assert_eq!(ids, [("eu", "20482"), ("us", "5")]);
        // A binding names its tuning (sysdig-1.1, line 591), beside the
        // catalogue's bindings, in their order.
        let (shards, unusable) = shard_bindings_whole(&fs, Path::new("/ws"));
        let tunings: Vec<(&str, bool)> = shards[UUID]
            .iter()
            .map(|found| (found.binding.rule_id.as_str(), found.tuning))
            .collect();
        assert_eq!(tunings, [("20482", false), ("5", true)]);
        assert_eq!(unusable, [format!("{other}.json")]);
        assert!(!found.contains_key(other));
        fs.write(
            dir.join(format!("{other}.json")),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{other}", "platforms": {{"sysdig": {{"eu": "1"}}}}}}"#
            ),
        );
        assert!(!bindings(&fs, Path::new("/ws")).contains_key(other));
    }

    #[test]
    fn a_shard_with_any_part_refused_is_skipped_whole() {
        let fs = MemoryFs::new();
        let dir = Path::new("/ws/.opentide/states/deployment");
        fs.write(
            dir.join(format!("{UUID}.json")),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"sentinel_one": {{"prod": "17", "dev": "4"}}, "crowdstrike": {{}}}}}}"#
            ),
        );
        // Each of these is skipped.
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        for (name, body) in [
            ("1B4D0E4E-1C33-4F53-8A6B-4C5B6E7F8A9B.json", String::new()),
            (
                &*format!("{other}.json"),
                format!(
                    r#"{{"schema": "deployment.state::1.0", "object_uuid": "{other}", "platforms": {{"sentinel_one": {{"p": "017"}}}}}}"#
                ),
            ),
            ("notes.json", "{}".to_owned()),
        ] {
            fs.write(dir.join(name), body);
        }
        let found = bindings(&fs, Path::new("/ws"));
        assert_eq!(found.len(), 1);
        let tenants: Vec<(&str, &str)> = found[UUID]
            .iter()
            .map(|b| (b.tenant.as_str(), b.rule_id.as_str()))
            .collect();
        assert_eq!(tenants, [("prod", "17"), ("dev", "4")]);
        assert!(bindings(&fs, Path::new("/nowhere")).is_empty());
        // The shard of a rule that could not be used is named; a file that is
        // not a rule's shard is not.
        let (whole, unusable) = bindings_whole(&fs, Path::new("/ws"));
        assert_eq!(whole, found);
        assert_eq!(unusable, [format!("{other}.json")]);
        assert_eq!(
            bindings_whole(&fs, Path::new("/nowhere")),
            (HashMap::new(), Vec::new())
        );
    }

    #[test]
    fn a_plugins_ids_may_be_kept_but_not_a_builtin_platforms_without_state() {
        for platform in ["crowdstrike", "sysdig", "acme", "acme_2"] {
            assert!(stores_ids(platform), "{platform}");
        }
        for platform in [
            "sentinel", "splunk", "elastic", "Acme", "2acme", "ac-me", "",
        ] {
            assert!(!stores_ids(platform), "{platform}");
        }
        let fs = MemoryFs::new();
        fs.write(
            format!("/ws/.opentide/states/deployment/{UUID}.json"),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"acme": {{"lab": "acme-rule-17"}}}}}}"#
            ),
        );
        let found = bindings(&fs, Path::new("/ws"));
        assert_eq!(found[UUID][0].platform, "acme");
        assert_eq!(found[UUID][0].rule_id, "acme-rule-17");
    }

    #[test]
    fn a_patterned_platforms_binding_is_kept_only_with_an_id_of_its_shape() {
        use super::test_platform::PATTERNED;
        let fs = MemoryFs::new();
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        let third = "2b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        for (uuid, id) in [
            (UUID, r#""0123456789abcdef01234567""#),
            (other, r#""12""#),
            (third, "12"),
        ] {
            fs.write(
                format!("/ws/.opentide/states/deployment/{uuid}.json"),
                format!(
                    r#"{{"schema": "deployment.state::1.0", "object_uuid": "{uuid}", "platforms": {{"{PATTERNED}": {{"lab": {id}}}}}}}"#
                ),
            );
        }
        let found = bindings(&fs, Path::new("/ws"));
        // Text that is not the shape, and a number, are not ids: skipped.
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[UUID][0].rule_id, "0123456789abcdef01234567");
    }

    #[test]
    fn the_checks() {
        assert!(is_canonical_uuid(UUID));
        assert!(!is_canonical_uuid(&UUID.to_uppercase()));
        assert!(!is_canonical_uuid(&UUID.replace('-', "")));
        let shard = |platforms: &str| {
            parse(
                UUID,
                &format!(
                    r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {platforms}}}"#
                ),
            )
        };
        assert!(shard(r#"{"elastic": {"t": "x"}}"#).is_none());
        assert!(shard(r#"{"crowdstrike": {" t": "x"}}"#).is_none());
        assert!(shard(r#"{"crowdstrike": {"t": 5}}"#).is_none());
        assert!(shard(r#"{"crowdstrike": {"t": " "}}"#).is_none());
        assert!(shard(r#"[]"#).is_none());
        assert_eq!(shard(r#"{"crowdstrike": {"t": "x-1"}}"#).unwrap().len(), 1);
        assert!(parse(UUID, "{}").is_none());
    }

    #[test]
    fn a_shard_is_refused_for_each_part_alone() {
        let shard = |schema: &str, uuid: &str, tenant: &str, id: &str| {
            parse(
                UUID,
                &format!(
                    r#"{{"schema": "{schema}", "object_uuid": "{uuid}", "platforms": {{"crowdstrike": {{"{tenant}": "{id}"}}}}}}"#
                ),
            )
        };
        assert_eq!(shard(SCHEMA_ID, UUID, "t", "x").unwrap().len(), 1);
        // #1614: each refusal on its own, every other part being right.
        for (schema, uuid, tenant, id) in [
            ("deployment.state::2.0", UUID, "t", "x"),
            (SCHEMA_ID, "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b", "t", "x"),
            (SCHEMA_ID, UUID, "", "x"),
            (SCHEMA_ID, UUID, " ", "x"),
            (SCHEMA_ID, UUID, " t", "x"),
            (SCHEMA_ID, UUID, "t ", "x"),
            (SCHEMA_ID, UUID, "t", ""),
            (SCHEMA_ID, UUID, "t", " "),
        ] {
            assert!(
                shard(schema, uuid, tenant, id).is_none(),
                "{schema} {uuid} {tenant:?} {id:?}"
            );
        }
    }

    #[test]
    fn only_a_file_named_by_a_canonical_uuid_is_a_shard() {
        let fs = MemoryFs::new();
        let dir = Path::new("/ws/.opentide/states/deployment");
        // #1614: a shard whose `object_uuid` matches its stem, but the stem
        // is not a canonical UUID: skipped.
        let upper = UUID.to_uppercase();
        fs.write(
            dir.join(format!("{upper}.json")),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{upper}", "platforms": {{"crowdstrike": {{"t": "x"}}}}}}"#
            ),
        );
        assert!(bindings(&fs, Path::new("/ws")).is_empty());
    }

    #[test]
    fn the_platforms_that_keep_state() {
        // #1614: the registry's platforms whose deployer keeps a vendor id.
        assert_eq!(
            state_platforms(),
            opentide_schema::platforms::state_platforms()
        );
        assert!(!state_platforms().is_empty());
        assert!(
            state_platforms()
                .iter()
                .all(|platform| stores_ids(platform))
        );
    }

    /// A file of the folder that is no `.json` file is no shard, and not one
    /// that cannot be used.
    #[test]
    fn a_file_without_the_json_suffix_is_no_shard() {
        let fs = MemoryFs::new();
        let dir = Path::new("/ws/.opentide/states/deployment");
        fs.write(dir.join(format!("{UUID}.json.bak")), "{");
        fs.write(dir.join("README.md"), "notes");
        let (found, unusable) = bindings_whole(&fs, Path::new("/ws"));
        assert!(found.is_empty(), "{found:?}");
        assert_eq!(unusable, Vec::<String>::new());
    }
}

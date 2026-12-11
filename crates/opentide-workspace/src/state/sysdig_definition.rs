//! A `falco::1.0` definition's Sysdig binding (deployment-state 1.16, falco-1.0
//! "Deployment state", #3457): the macro or list entry's id, its name, its
//! kind and whether it appends, with the `version` deploy last left and the
//! entry a replacement is retiring.
//!
//! The shard of a definition binds `sysdig` alone, and each tenant's value is
//! the object `{"id", "name", "kind", "append", "version"?, "replaces"?,
//! "replaces_name"?, "replaces_kind"?}`. It sits beside a rule's binding in the
//! shard's Sysdig map ([`Shard::sysdig`]); the two are told apart by `kind`.

use serde_json::{Map, Value};

use super::shard::{ExternalId, Shard, StateError, normalise_external_id, tenant_key};
use super::sysdig::PLATFORM;

/// The keys a definition binding may hold.
const KEYS: [&str; 8] = [
    "id",
    "name",
    "kind",
    "append",
    "version",
    "replaces",
    "replaces_name",
    "replaces_kind",
];

/// Whether an entry is a Falco macro or a Falco list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum EntryKind {
    /// A macro (`kind: "macro"`).
    Macro,
    /// A list (`kind: "list"`).
    List,
}

impl EntryKind {
    /// The text a binding and the API path use.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Macro => "macro",
            Self::List => "list",
        }
    }

    /// The kind written as *text*.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "macro" => Some(Self::Macro),
            "list" => Some(Self::List),
            _ => None,
        }
    }
}

/// The entry a replacement is retiring (falco-1.0, Replacement), until it is
/// deleted. Built with [`ReplacedEntry::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ReplacedEntry {
    /// Its id, a canonical decimal integer.
    pub id: String,
    /// Its name, recorded at the replacement's create.
    pub name: String,
    /// Whether it is a macro or a list.
    pub kind: EntryKind,
}

impl ReplacedEntry {
    /// The entry *id*, named *name*, of *kind*.
    pub fn new(id: impl Into<String>, name: impl Into<String>, kind: EntryKind) -> Self {
        Self {
            id: id.into(),
            name: name.into(),
            kind,
        }
    }
}

/// What a definition's Sysdig binding records. Built with
/// [`DefinitionBinding::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionBinding {
    /// The Sysdig entry id, a canonical decimal integer.
    pub id: String,
    /// The macro or list name as deployed.
    pub name: String,
    /// A macro or a list.
    pub kind: EntryKind,
    /// Whether the entry appends to the definition of that name.
    pub append: bool,
    /// The entry's `version` as deploy last left it; `None` on an adopted
    /// entry until deploy first writes it.
    pub version: Option<u64>,
    /// The entry a replacement is retiring.
    pub replaces: Option<ReplacedEntry>,
}

impl DefinitionBinding {
    /// The entry *id* named *name*, of *kind*, with no version and no
    /// replacement pending.
    pub fn new(
        id: impl Into<String>,
        name: impl Into<String>,
        kind: EntryKind,
        append: bool,
    ) -> Self {
        Self {
            id: id.into(),
            name: name.into(),
            kind,
            append,
            version: None,
            replaces: None,
        }
    }

    /// The same binding, at *version* (`None`: unknown).
    #[must_use]
    pub fn with_version(mut self, version: Option<u64>) -> Self {
        self.version = version;
        self
    }

    /// The same binding, retiring *replaces* (`None`: nothing pending).
    #[must_use]
    pub fn replacing(mut self, replaces: Option<ReplacedEntry>) -> Self {
        self.replaces = replaces;
        self
    }
}

/// Whether *value* is a definition binding rather than a rule's: it names a
/// `kind`.
#[must_use]
pub fn is_definition(value: &Value) -> bool {
    value
        .as_object()
        .is_some_and(|object| object.contains_key("kind"))
}

/// A binding's value as a shard holds it.
///
/// # Errors
///
/// Why *value* is no definition binding, as the end of a sentence that names
/// it (`"has key \"x\"; ..."`).
pub fn read(value: &Value) -> Result<DefinitionBinding, String> {
    let Value::Object(object) = value else {
        return Err("is not a Sysdig definition binding object".to_owned());
    };
    if let Some(key) = object.keys().find(|key| !KEYS.contains(&key.as_str())) {
        return Err(format!(
            "has key {key:?}; a Sysdig definition binding holds only id, name, kind, append, \
             version, replaces, replaces_name and replaces_kind"
        ));
    }
    let Some(Value::String(id)) = object.get("id") else {
        return Err("has no string id".to_owned());
    };
    if let Err(error) = normalise_external_id(PLATFORM, &ExternalId::Text(id.clone())) {
        return Err(error.message);
    }
    let name = named(object.get("name"), "name")?;
    let kind = kind_of(object.get("kind"), "kind")?;
    let append = match object.get("append") {
        Some(Value::Bool(append)) => *append,
        _ => return Err("has no boolean append".to_owned()),
    };
    let version = match object.get("version") {
        None => None,
        Some(value) => match value.as_u64().filter(|version| *version >= 1) {
            Some(version) => Some(version),
            None => {
                return Err(format!(
                    "has version {value}, which is not an integer of at least 1"
                ));
            }
        },
    };
    let replaces = match (
        object.get("replaces"),
        object.get("replaces_name"),
        object.get("replaces_kind"),
    ) {
        (None, None, None) => None,
        (Some(Value::String(old)), Some(old_name), Some(old_kind)) => {
            if let Err(error) = normalise_external_id(PLATFORM, &ExternalId::Text(old.clone())) {
                return Err(format!("replaces: {}", error.message));
            }
            if old == id {
                return Err(format!("replaces entry {id}, itself"));
            }
            Some(ReplacedEntry {
                id: old.clone(),
                name: named(Some(old_name), "replaces_name")?,
                kind: kind_of(Some(old_kind), "replaces_kind")?,
            })
        }
        (Some(Value::String(_)), _, _) => {
            return Err("has replaces without replaces_name and replaces_kind".to_owned());
        }
        (None, _, _) => return Err("has replaces_name or replaces_kind without replaces".into()),
        (Some(_), _, _) => return Err("has replaces that is not a string".to_owned()),
    };
    Ok(DefinitionBinding {
        id: id.clone(),
        name,
        kind,
        append,
        version,
        replaces,
    })
}

fn named(value: Option<&Value>, key: &str) -> Result<String, String> {
    match value {
        Some(Value::String(text)) if !text.trim().is_empty() => Ok(text.clone()),
        Some(Value::String(_)) => Err(format!("has a blank {key}")),
        _ => Err(format!("has no string {key}")),
    }
}

fn kind_of(value: Option<&Value>, key: &str) -> Result<EntryKind, String> {
    match value {
        Some(Value::String(text)) => EntryKind::parse(text)
            .ok_or_else(|| format!("has {key} {text:?}, which is neither \"macro\" nor \"list\"")),
        _ => Err(format!("has no string {key}")),
    }
}

/// The object form of *binding*: `version`, and `replaces` with its two
/// companions, only when set.
#[must_use]
pub fn object(binding: &DefinitionBinding) -> Value {
    let mut object = Map::new();
    object.insert("id".into(), binding.id.clone().into());
    object.insert("name".into(), binding.name.clone().into());
    object.insert("kind".into(), binding.kind.as_str().into());
    object.insert("append".into(), binding.append.into());
    if let Some(version) = binding.version {
        object.insert("version".into(), version.into());
    }
    if let Some(old) = &binding.replaces {
        object.insert("replaces".into(), old.id.clone().into());
        object.insert("replaces_name".into(), old.name.clone().into());
        object.insert("replaces_kind".into(), old.kind.as_str().into());
    }
    Value::Object(object)
}

impl Shard {
    /// Whether some tenant's binding is a definition's: the shard of a
    /// `falco::1.0` object, never of a rule.
    #[must_use]
    pub fn is_definition_shard(&self) -> bool {
        self.sysdig.values().any(is_definition)
    }

    /// The tenant's definition binding: `None` without one, and for an object
    /// that is a rule's, or stale (its id is not the tenant's).
    #[must_use]
    pub fn sysdig_definition(&self, tenant: &str) -> Option<DefinitionBinding> {
        let id = self.get(PLATFORM, tenant)?;
        let value = self.sysdig.get(tenant_key(tenant))?;
        match read(value) {
            Ok(binding) if binding.id == id => Some(binding),
            _ => None,
        }
    }

    /// Binds the tenant's Sysdig entry as *binding* says.
    ///
    /// # Errors
    ///
    /// The id is not a canonical decimal integer, a name is blank, or the entry
    /// replaced is the entry itself (`deployment_state_shape`); the shard is
    /// left as it was.
    pub fn set_sysdig_definition(
        &mut self,
        tenant: &str,
        binding: &DefinitionBinding,
    ) -> Result<String, StateError> {
        let refuse = |problem: String| {
            StateError::new(
                "deployment_state_shape",
                format!(
                    "the {PLATFORM} definition binding for tenant {:?} {problem}",
                    tenant.trim()
                ),
            )
        };
        if binding.name.trim().is_empty() {
            return Err(refuse("has a blank name".to_owned()));
        }
        if binding.version == Some(0) {
            return Err(refuse("has version 0".to_owned()));
        }
        if let Some(old) = &binding.replaces {
            if old.name.trim().is_empty() {
                return Err(refuse("has a blank replaces_name".to_owned()));
            }
            normalise_external_id(PLATFORM, &ExternalId::Text(old.id.clone()))
                .map_err(|error| refuse(format!("replaces: {}", error.message)))?;
            if old.id == binding.id {
                return Err(refuse(format!("replaces entry {}, itself", binding.id)));
            }
        }
        let stored = self.set(PLATFORM, tenant, &ExternalId::Text(binding.id.clone()))?;
        let mut kept = binding.clone();
        kept.id.clone_from(&stored);
        self.sysdig
            .insert(tenant_key(tenant).to_owned(), object(&kept));
        Ok(stored)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;
    use std::path::Path;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn shard_with(fs: &MemoryFs, binding: &str) -> Result<Shard, StateError> {
        let path = Path::new("/ws/.opentide/states/deployment").join(format!("{UUID}.json"));
        fs.write(
            &path,
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"sysdig": {{"eu3": {binding}}}}}}}"#
            ),
        );
        Shard::load(fs, Path::new("/ws"), UUID)
    }

    #[test]
    fn a_definition_binding_reads_whole() {
        let fs = MemoryFs::new();
        let shard = shard_with(
            &fs,
            r#"{"id": "5120", "name": "ci", "kind": "list", "append": false, "version": 2,
                "replaces": "5004", "replaces_name": "old", "replaces_kind": "macro"}"#,
        )
        .unwrap();
        let held = shard.sysdig_definition("eu3").unwrap();
        assert_eq!(held.id, "5120");
        assert_eq!(held.kind, EntryKind::List);
        assert!(!held.append);
        assert_eq!(held.version, Some(2));
        assert_eq!(
            held.replaces,
            Some(ReplacedEntry::new("5004", "old", EntryKind::Macro))
        );
        // It is no rule's binding.
        assert_eq!(shard.sysdig_recorded("eu3"), None);
    }

    #[test]
    fn a_binding_out_of_shape_refuses_the_shard() {
        for (body, says) in [
            (
                r#"{"id": "1", "name": "n", "kind": "rule", "append": false}"#,
                "neither",
            ),
            (
                r#"{"id": "1", "name": "n", "kind": "list"}"#,
                "boolean append",
            ),
            (
                r#"{"id": "1", "name": "n", "kind": "list", "append": false, "policies": [1]}"#,
                "policies",
            ),
            (
                r#"{"id": "1", "name": "n", "kind": "list", "append": false, "version": 0}"#,
                "version 0",
            ),
            (
                r#"{"id": "1", "name": "n", "kind": "list", "append": false, "replaces": "2", "replaces_name": "m"}"#,
                "without replaces_name and replaces_kind",
            ),
            (
                r#"{"id": "1", "name": "n", "kind": "list", "append": false, "replaces": "1", "replaces_name": "m", "replaces_kind": "list"}"#,
                "itself",
            ),
            (
                r#"{"id": "01", "name": "n", "kind": "list", "append": false}"#,
                "canonical decimal",
            ),
            (
                r#"{"id": "1", "name": " ", "kind": "list", "append": false}"#,
                "blank name",
            ),
        ] {
            let fs = MemoryFs::new();
            let error = shard_with(&fs, body).unwrap_err();
            assert_eq!(error.code, "deployment_state_shape", "{body}");
            assert!(error.message.contains(says), "{body}: {}", error.message);
        }
    }

    /// The specifications' fixtures of deployment-state 1.16
    /// (`fixtures/deployment/valid/...000000000013.json`, and the invalid
    /// `sysdig-definition-kind`, `-replaces-kind` and `-policies`).
    #[test]
    fn the_specifications_fixtures_read_or_are_refused() {
        let shard = |platforms: &str| {
            let fs = MemoryFs::new();
            let path = Path::new("/ws/.opentide/states/deployment")
                .join("00000000-0000-4000-8003-000000000013.json");
            crate::fs::FileSystem::write(
                &fs,
                &path,
                format!(
                    r#"{{"object_uuid": "00000000-0000-4000-8003-000000000013", "platforms": {platforms}, "schema": "deployment.state::1.0"}}"#
                ),
            );
            Shard::load(
                &fs,
                Path::new("/ws"),
                "00000000-0000-4000-8003-000000000013",
            )
        };
        let valid = shard(
            r#"{"sysdig": {
              "sysdig-eu3": {"append": true, "id": "7301", "kind": "macro",
                "name": "user_expected_terminal_shell_in_container_conditions", "version": 3},
              "sysdig-us2": {"append": false, "id": "5120", "kind": "list",
                "name": "ci_runner_images", "replaces": "5004", "replaces_kind": "list",
                "replaces_name": "ci_images", "version": 1}}}"#,
        )
        .unwrap();
        let eu3 = valid.sysdig_definition("sysdig-eu3").unwrap();
        assert!(eu3.append && eu3.version == Some(3));
        let us2 = valid.sysdig_definition("sysdig-us2").unwrap();
        assert_eq!(
            us2.replaces,
            Some(ReplacedEntry::new("5004", "ci_images", EntryKind::List))
        );
        for invalid in [
            r#"{"sysdig": {"sysdig-eu3": {"append": false, "id": "7301", "kind": "rule", "name": "ci_runner_images"}}}"#,
            r#"{"sysdig": {"sysdig-eu3": {"append": false, "id": "5120", "kind": "list", "name": "ci_runner_images", "replaces": "5004", "replaces_name": "ci_images"}}}"#,
            r#"{"sysdig": {"sysdig-eu3": {"append": false, "id": "5120", "kind": "list", "name": "ci_runner_images", "policies": [103]}}}"#,
        ] {
            let error = shard(invalid).unwrap_err();
            assert_eq!(error.code, "deployment_state_shape", "{invalid}");
        }
    }

    #[test]
    fn a_binding_set_is_written_in_its_object_form() {
        let mut shard = Shard::load(&MemoryFs::new(), Path::new("/ws"), UUID).unwrap();
        let binding =
            DefinitionBinding::new("7301", "hook", EntryKind::Macro, true).with_version(Some(3));
        assert_eq!(
            shard.set_sysdig_definition(" eu3 ", &binding).unwrap(),
            "7301"
        );
        assert_eq!(shard.sysdig_definition("eu3"), Some(binding.clone()));
        let blank = DefinitionBinding::new("7301", " ", EntryKind::Macro, true);
        assert!(shard.set_sysdig_definition("eu3", &blank).is_err());
        let itself = binding.replacing(Some(ReplacedEntry::new("7301", "x", EntryKind::Macro)));
        assert!(shard.set_sysdig_definition("eu3", &itself).is_err());
    }
}

//! Verus: out of scope (rule 3): reading and rendering a JSON file, each rule held by a fixture test.
//!
//! The name-keyed inflight records (deployment-state "Name-keyed state in
//! pull requests"): what pull or merge request runs created or adopted on one
//! staging tenant, for the two platforms whose entries are keyed by name and
//! have no marker to find them by.
//!
//! - [`FalcoRecord`] (`sysdig.falco.inflight::1.0`,
//!   `.opentide/inflight/sysdig-falco/<tenant>.json`): Sysdig Falco macros and
//!   lists, keyed by (kind, name, append), with the Sysdig id, plus the root
//!   `duplicates` and `displaced` ids.
//! - [`MacrosRecord`] (`splunk.macros.inflight::1.0`,
//!   `.opentide/inflight/splunk-macros/<tenant>.json`): Splunk search macros,
//!   keyed by (app, name, arity). A macro has no vendor id, so there is no
//!   `duplicates` and no `displaced`.
//!
//! Each is its platform's state file's format ([`crate::sysdig_falco::State`])
//! with a `changes` list on every entry, the [`Change`]s of the deployment
//! record without a `version`. The text is the same canonical form: sorted
//! keys, a two-space indent, one trailing newline, root keys this version does
//! not know kept as written. A record holding nothing is deleted, not written.

use std::cmp::Ordering;
use std::path::{Path, PathBuf};

use opentide_core::splunk_macros::Sharing;
use serde_json::{Map, Value};

use super::{Change, add, check_change_list, parse_changes_at, render_changes};
use crate::fs::{FileSystem, WriteFs};
use crate::splunk_macros::is_name;
use crate::state::shard::{StateError, json_kind, pretty_state};
use crate::sysdig_falco::{Key, Kind, canonical_decimal, is_name_pattern};

/// The `schema` a Sysdig Falco record declares.
pub const FALCO_SCHEMA: &str = "sysdig.falco.inflight::1.0";

/// The `schema` a Splunk macros record declares.
pub const MACROS_SCHEMA: &str = "splunk.macros.inflight::1.0";

/// The only `owner` a macro entry has.
const OWNER: &str = "nobody";

/// The root keys the Falco record's model reads; any other is kept as written.
const FALCO_ROOT_KEYS: [&str; 5] = ["displaced", "duplicates", "entries", "schema", "tenant"];

/// The root keys the macros record's model reads; any other is kept as written.
const MACROS_ROOT_KEYS: [&str; 3] = ["entries", "schema", "tenant"];

/// The keys of a Falco entry.
const FALCO_ENTRY_KEYS: [&str; 6] = ["append", "changes", "id", "kind", "name", "version"];

/// The keys of an item of `duplicates` or `displaced`.
const FALCO_ID_KEYS: [&str; 4] = ["append", "id", "kind", "name"];

/// The keys of a macro entry.
const MACRO_ENTRY_KEYS: [&str; 7] = [
    "app", "arity", "changes", "name", "owner", "sharing", "updated",
];

/// `.opentide/inflight/sysdig-falco/` of *workspace*.
#[must_use]
pub fn falco_record_dir(workspace: &Path) -> PathBuf {
    workspace
        .join(".opentide")
        .join("inflight")
        .join("sysdig-falco")
}

/// `.opentide/inflight/splunk-macros/` of *workspace*.
#[must_use]
pub fn macros_record_dir(workspace: &Path) -> PathBuf {
    workspace
        .join(".opentide")
        .join("inflight")
        .join("splunk-macros")
}

// ---- What both records share. ----

/// Why *tenant* cannot name a record file, or `None`: it is the file's stem,
/// so it is not empty, has no surrounding white space and is a plain name.
fn tenant_problem(tenant: &str) -> Option<&'static str> {
    if tenant.is_empty() {
        Some("is empty")
    } else if tenant != tenant.trim() {
        Some("has surrounding white space")
    } else if tenant.contains(['/', '\\', '\0']) || tenant == "." || tenant == ".." {
        Some("is not a plain file name")
    } else {
        None
    }
}

/// The file of *tenant* in *dir*.
fn locate(dir: &Path, tenant: &str) -> Result<PathBuf, StateError> {
    if let Some(problem) = tenant_problem(tenant) {
        return Err(StateError::shape(
            dir,
            &format!("cannot hold a record of tenant {tenant:?}: the name {problem}"),
        ));
    }
    Ok(dir.join(format!("{tenant}.json")))
}

/// The file's text, or `deployment_state_shape` when it cannot be read.
fn read_text(fs: &dyn FileSystem, path: &Path) -> Result<String, StateError> {
    fs.read(path)
        .map_err(|error| error.to_string())
        .and_then(|bytes| String::from_utf8(bytes).map_err(|error| error.to_string()))
        .map_err(|error| StateError::shape(path, &format!("cannot be read as JSON: {error}")))
}

/// The root object of *text*, a record declaring *schema* of the tenant the
/// file's name gives; and that tenant.
fn read_root(
    path: &Path,
    text: &str,
    schema: &str,
) -> Result<(Map<String, Value>, String), StateError> {
    let payload: Value = serde_json::from_str(text)
        .map_err(|error| StateError::shape(path, &format!("cannot be read as JSON: {error}")))?;
    let Value::Object(root) = payload else {
        return Err(StateError::shape(path, "is not a JSON object"));
    };
    if root.get("schema").and_then(Value::as_str) != Some(schema) {
        let shown = root
            .get("schema")
            .map_or_else(|| "null".to_owned(), Value::to_string);
        return Err(StateError::shape(
            path,
            &format!("has schema {shown}, expected {schema:?}"),
        ));
    }
    let stem = path
        .file_name()
        .and_then(|name| name.to_str())
        .and_then(|name| name.strip_suffix(".json"))
        .ok_or_else(|| StateError::shape(path, "is not named <tenant>.json"))?;
    let tenant = match root.get("tenant") {
        Some(Value::String(tenant)) => tenant,
        Some(other) => {
            return Err(StateError::shape(
                path,
                &format!("tenant is {}, not a string", json_kind(other)),
            ));
        }
        None => return Err(StateError::shape(path, "has no tenant")),
    };
    if tenant != stem {
        return Err(StateError::shape(
            path,
            &format!("records tenant {tenant:?}, but its file name is {stem:?}"),
        ));
    }
    if let Some(problem) = tenant_problem(tenant) {
        return Err(StateError::shape(
            path,
            &format!("tenant {tenant:?} {problem}"),
        ));
    }
    let tenant = tenant.clone();
    Ok((root, tenant))
}

/// The `entries` array of *root*.
fn entries_of<'a>(path: &Path, root: &'a Map<String, Value>) -> Result<&'a [Value], StateError> {
    match root.get("entries") {
        Some(Value::Array(items)) => Ok(items),
        Some(other) => Err(StateError::shape(
            path,
            &format!("entries is {}, not a list", json_kind(other)),
        )),
        None => Err(StateError::shape(path, "has no entries list")),
    }
}

/// The root keys of *root* that *known* does not list, as written.
fn extras(root: &Map<String, Value>, known: &[&str]) -> Map<String, Value> {
    root.iter()
        .filter(|(key, _)| !known.contains(&key.as_str()))
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect()
}

/// *value* as an object with no key outside *allowed*.
fn object_of<'a>(
    path: &Path,
    at: &str,
    value: &'a Value,
    allowed: &[&str],
) -> Result<&'a Map<String, Value>, StateError> {
    let Value::Object(object) = value else {
        return Err(StateError::shape(
            path,
            &format!("{at} is {}, not an object", json_kind(value)),
        ));
    };
    for key in object.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(StateError::shape(
                path,
                &format!("{at} has the unknown key {key:?}"),
            ));
        }
    }
    Ok(object)
}

/// The string at *key* of *object*.
fn string_of<'a>(
    path: &Path,
    at: &str,
    object: &'a Map<String, Value>,
    key: &str,
) -> Result<&'a str, StateError> {
    match object.get(key) {
        Some(Value::String(text)) => Ok(text),
        Some(other) => Err(StateError::shape(
            path,
            &format!("{at}.{key} is {}, not a string", json_kind(other)),
        )),
        None => Err(StateError::shape(path, &format!("{at} has no {key}"))),
    }
}

/// The boolean at *key* of *object*.
fn bool_of(
    path: &Path,
    at: &str,
    object: &Map<String, Value>,
    key: &str,
) -> Result<bool, StateError> {
    match object.get(key) {
        Some(Value::Bool(flag)) => Ok(*flag),
        Some(other) => Err(StateError::shape(
            path,
            &format!("{at}.{key} is {}, not a boolean", json_kind(other)),
        )),
        None => Err(StateError::shape(path, &format!("{at} has no {key}"))),
    }
}

/// The non-negative integer at *key* of *object*, when it is there.
fn count_of(
    path: &Path,
    at: &str,
    object: &Map<String, Value>,
    key: &str,
) -> Result<Option<u64>, StateError> {
    match object.get(key) {
        None => Ok(None),
        Some(value) => value.as_u64().map(Some).ok_or_else(|| {
            StateError::shape(path, &format!("{at}.{key} is not a non-negative integer"))
        }),
    }
}

/// The `changes` list of an entry.
fn changes_of(
    path: &Path,
    at: &str,
    object: &Map<String, Value>,
) -> Result<Vec<Change>, StateError> {
    let Some(value) = object.get("changes") else {
        return Err(StateError::shape(path, &format!("{at} has no changes")));
    };
    parse_changes_at(path, &format!("{at}.changes"), value, false)
}

/// *items* strictly ascending: sorted, with no repeat. *name* is the list's
/// place in the file, *what* the thing a repeat repeats and *order* how the
/// list is sorted, for the message.
fn check_order<T: Ord>(
    path: &Path,
    name: &str,
    items: &[T],
    what: &str,
    order: &str,
) -> Result<(), StateError> {
    for (index, pair) in items.windows(2).enumerate() {
        match pair[0].cmp(&pair[1]) {
            Ordering::Less => {}
            Ordering::Equal => {
                return Err(StateError::shape(
                    path,
                    &format!("{name}[{}] repeats {what}", index + 1),
                ));
            }
            Ordering::Greater => {
                return Err(StateError::shape(
                    path,
                    &format!("{name}[{}] is out of order (sorted by {order})", index + 1),
                ));
            }
        }
    }
    Ok(())
}

/// The tenant as a record keeps it: the file's stem.
fn check_tenant(path: &Path, tenant: &str) -> Result<(), StateError> {
    if let Some(problem) = tenant_problem(tenant) {
        return Err(StateError::shape(
            path,
            &format!("tenant {tenant:?} {problem}"),
        ));
    }
    let stem = path
        .file_name()
        .and_then(|name| name.to_str())
        .and_then(|name| name.strip_suffix(".json"));
    if stem != Some(tenant) {
        return Err(StateError::shape(
            path,
            &format!("records tenant {tenant:?}, but its file name is not {tenant}.json"),
        ));
    }
    Ok(())
}

/// Writes the record durably through *fs*, or removes the file when it
/// *is_empty*. Whether the file exists afterwards.
fn persist(
    fs: &dyn WriteFs,
    path: &Path,
    is_empty: bool,
    render: impl FnOnce() -> std::io::Result<String>,
) -> std::io::Result<bool> {
    if is_empty {
        fs.remove_durable(path)?;
        return Ok(false);
    }
    fs.write_durable(path, render()?.as_bytes())?;
    Ok(true)
}

/// The error of a record that holds nothing: it is deleted, not written.
fn empty_error(path: &Path, what: &str) -> StateError {
    StateError::shape(
        path,
        &format!("holds no {what}: a record with none is deleted"),
    )
}

/// The record's text: *payload* pretty printed, one trailing newline.
fn text_of(payload: Map<String, Value>) -> std::io::Result<String> {
    let mut text = pretty_state(&Value::Object(payload))?;
    text.push('\n');
    Ok(text)
}

/// A refused record as the I/O error a write returns.
fn refused(error: &StateError) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, error.to_string())
}

// ---- Sysdig Falco. ----

/// One definition the record holds: a macro, a list or an append, with the
/// Sysdig id it got and the changes that hold it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalcoEntry {
    /// The key: kind, name and append flag.
    pub key: Key,
    /// The Sysdig id, a canonical decimal integer.
    pub id: String,
    /// The Sysdig `version` of the entry as deploy last left it (as in the
    /// state file), at least 1; not a change's.
    pub version: Option<u64>,
    /// The pull or merge requests that hold it: never empty, sorted by forge
    /// and number, without a `version`.
    pub changes: Vec<Change>,
}

impl FalcoEntry {
    fn json(&self) -> Value {
        let mut object = id_object(&self.key, &self.id);
        if let Some(version) = self.version {
            object.insert("version".into(), version.into());
        }
        object.insert("changes".into(), render_changes(&self.changes, false));
        Value::Object(object)
    }
}

/// An id of an entry that the record does not hold: an item of `duplicates`
/// or `displaced`. Ordered as they are sorted: by key, then id (as text).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FalcoId {
    /// The key the id was found under.
    pub key: Key,
    /// The Sysdig id, a canonical decimal integer.
    pub id: String,
}

impl FalcoId {
    /// The id *id* found under *key*.
    #[must_use]
    pub fn new(key: Key, id: impl Into<String>) -> Self {
        Self { key, id: id.into() }
    }
}

/// `{append, id, kind, name}` as the file writes it.
fn id_object(key: &Key, id: &str) -> Map<String, Value> {
    let mut object = Map::new();
    object.insert("kind".into(), key.kind.as_str().into());
    object.insert("name".into(), key.name.clone().into());
    object.insert("append".into(), key.append.into());
    object.insert("id".into(), id.to_owned().into());
    object
}

/// *key* and *id* as the record's reader requires them: a Falco name and a
/// canonical decimal id.
fn check_falco_id(path: &Path, at: &str, key: &Key, id: &str) -> Result<(), StateError> {
    if !is_name_pattern(&key.name) {
        return Err(StateError::shape(
            path,
            &format!("{at} has name {:?}, which is no Falco name", key.name),
        ));
    }
    if !canonical_decimal(id) {
        return Err(StateError::shape(
            path,
            &format!("{at} has id {id:?}, which is no canonical decimal integer"),
        ));
    }
    Ok(())
}

/// *entry* as the reader requires it, apart from its place among the others.
fn check_falco_entry(path: &Path, at: &str, entry: &FalcoEntry) -> Result<(), StateError> {
    check_falco_id(path, at, &entry.key, &entry.id)?;
    if entry.version == Some(0) {
        return Err(StateError::shape(
            path,
            &format!("{at}.version is not an integer of at least 1"),
        ));
    }
    check_change_list(path, &format!("{at}.changes"), &entry.changes, false)
}

/// A list of `duplicates` or `displaced` as the reader requires it: each in
/// shape, sorted by key then id with no repeat, and no id an entry holds.
fn check_falco_ids(
    path: &Path,
    name: &str,
    list: &[FalcoId],
    entries: &[FalcoEntry],
) -> Result<(), StateError> {
    for (index, item) in list.iter().enumerate() {
        check_falco_id(path, &format!("{name}[{index}]"), &item.key, &item.id)?;
    }
    check_order(path, name, list, "an id", "kind, name, append, then id")?;
    for (index, item) in list.iter().enumerate() {
        if entries
            .iter()
            .any(|entry| entry.key == item.key && entry.id == item.id)
        {
            return Err(StateError::shape(
                path,
                &format!("{name}[{index}] is the id of an entry of the record"),
            ));
        }
    }
    Ok(())
}

/// One Sysdig id is bound under at most one key (sysdig-falco 1.2).
fn check_entry_ids(path: &Path, entries: &[FalcoEntry]) -> Result<(), StateError> {
    for (index, entry) in entries.iter().enumerate() {
        if let Some(first) = entries[..index].iter().position(|held| held.id == entry.id) {
            return Err(StateError::shape(
                path,
                &format!("entries[{index}] binds the id of entries[{first}]"),
            ));
        }
    }
    Ok(())
}

fn parse_falco_entry(path: &Path, at: &str, value: &Value) -> Result<FalcoEntry, StateError> {
    let object = object_of(path, at, value, &FALCO_ENTRY_KEYS)?;
    let key = falco_key(path, at, object)?;
    let id = string_of(path, at, object, "id")?.to_owned();
    let version = count_of(path, at, object, "version")?;
    let changes = changes_of(path, at, object)?;
    Ok(FalcoEntry {
        key,
        id,
        version,
        changes,
    })
}

fn falco_key(path: &Path, at: &str, object: &Map<String, Value>) -> Result<Key, StateError> {
    let kind = string_of(path, at, object, "kind")?;
    let kind = Kind::parse(kind).ok_or_else(|| {
        StateError::shape(
            path,
            &format!("{at}.kind {kind:?} is neither \"macro\" nor \"list\""),
        )
    })?;
    Ok(Key {
        kind,
        name: string_of(path, at, object, "name")?.to_owned(),
        append: bool_of(path, at, object, "append")?,
    })
}

/// A root list of ids (`duplicates`, `displaced`): absent is empty, and an
/// empty list is refused, as the schema's `minItems` does.
fn parse_falco_ids(
    path: &Path,
    root: &Map<String, Value>,
    name: &str,
) -> Result<Vec<FalcoId>, StateError> {
    let Some(value) = root.get(name) else {
        return Ok(Vec::new());
    };
    let Value::Array(items) = value else {
        return Err(StateError::shape(
            path,
            &format!("{name} is {}, not a list", json_kind(value)),
        ));
    };
    if items.is_empty() {
        return Err(StateError::shape(path, &format!("{name} is an empty list")));
    }
    items
        .iter()
        .enumerate()
        .map(|(index, item)| {
            let at = format!("{name}[{index}]");
            let object = object_of(path, &at, item, &FALCO_ID_KEYS)?;
            Ok(FalcoId {
                key: falco_key(path, &at, object)?,
                id: string_of(path, &at, object, "id")?.to_owned(),
            })
        })
        .collect()
}

/// One Sysdig tenant's inflight record of Falco macros and lists
/// (`sysdig.falco.inflight::1.0`).
#[derive(Clone, Debug, PartialEq)]
pub struct FalcoRecord {
    /// The file.
    pub path: PathBuf,
    /// The tenant, equal to the file's stem.
    pub tenant: String,
    /// The entries, sorted by kind, name, then append (`false` first), one
    /// per key.
    pub entries: Vec<FalcoEntry>,
    /// Ids the record replay found in conflict, sorted by key then id, none
    /// an entry's.
    pub duplicates: Vec<FalcoId>,
    /// Ids the production fold took out of the state file, in the same form.
    pub displaced: Vec<FalcoId>,
    /// Root keys this version does not read, kept as written.
    pub extra: Map<String, Value>,
    /// Whether the file exists.
    pub exists: bool,
}

impl FalcoRecord {
    /// Reads and checks the record of *tenant*. A missing file is an empty
    /// record.
    ///
    /// # Errors
    ///
    /// *tenant* cannot name a file, or the file cannot be used
    /// ([`StateError::code`] says why: `deployment_state_shape`).
    pub fn load(fs: &dyn FileSystem, workspace: &Path, tenant: &str) -> Result<Self, StateError> {
        let path = locate(&falco_record_dir(workspace), tenant)?;
        if !fs.is_file(&path) {
            fs.kind_if_present(&path)
                .map_err(|error| StateError::shape(&path, &format!("cannot be read: {error}")))?;
            return Ok(Self {
                path,
                tenant: tenant.to_owned(),
                entries: Vec::new(),
                duplicates: Vec::new(),
                displaced: Vec::new(),
                extra: Map::new(),
                exists: false,
            });
        }
        let text = read_text(fs, &path)?;
        Self::from_file(&path, &text)
    }

    /// Parses one record file: *text*, which *path* names. The tenant must be
    /// *path*'s stem.
    ///
    /// # Errors
    ///
    /// `deployment_state_shape` naming *path* for any part out of shape: the
    /// schema, the tenant, an entry, a change, the order, a repeated key or
    /// an id in a list that an entry holds, or a record that holds nothing.
    pub fn from_file(path: &Path, text: &str) -> Result<Self, StateError> {
        let (root, tenant) = read_root(path, text, FALCO_SCHEMA)?;
        let entries = entries_of(path, &root)?
            .iter()
            .enumerate()
            .map(|(index, item)| parse_falco_entry(path, &format!("entries[{index}]"), item))
            .collect::<Result<Vec<_>, _>>()?;
        let record = Self {
            path: path.to_path_buf(),
            tenant,
            entries,
            duplicates: parse_falco_ids(path, &root, "duplicates")?,
            displaced: parse_falco_ids(path, &root, "displaced")?,
            extra: extras(&root, &FALCO_ROOT_KEYS),
            exists: true,
        };
        record.validate()?;
        if record.is_empty() {
            return Err(empty_error(path, "entry, duplicate or displaced id"));
        }
        Ok(record)
    }

    /// The file's text: sorted keys, a two-space indent, one trailing
    /// newline; `duplicates` and `displaced` only when they hold something.
    ///
    /// # Errors
    ///
    /// When the record is one [`load`](Self::load) would refuse
    /// ([`Self::validate`]; `deployment_state_shape` in the message, kind
    /// `InvalidData`), when it holds nothing, or when the payload does not
    /// serialise.
    pub fn render(&self) -> std::io::Result<String> {
        self.validate().map_err(|error| refused(&error))?;
        if self.is_empty() {
            return Err(refused(&empty_error(
                &self.path,
                "entry, duplicate or displaced id",
            )));
        }
        let mut payload = self.extra.clone();
        payload.insert("schema".into(), FALCO_SCHEMA.into());
        payload.insert("tenant".into(), self.tenant.clone().into());
        payload.insert(
            "entries".into(),
            Value::Array(self.entries.iter().map(FalcoEntry::json).collect()),
        );
        for (name, list) in [
            ("duplicates", &self.duplicates),
            ("displaced", &self.displaced),
        ] {
            if !list.is_empty() {
                payload.insert(
                    name.into(),
                    Value::Array(
                        list.iter()
                            .map(|item| Value::Object(id_object(&item.key, &item.id)))
                            .collect(),
                    ),
                );
            }
        }
        text_of(payload)
    }

    /// Whether what [`render`](Self::render) would write is a record
    /// [`load`](Self::load) takes back as it is: every rule the reader holds a
    /// file to, held to the record in memory. Every writer goes through it,
    /// so a record that cannot be read back is never written.
    ///
    /// # Errors
    ///
    /// `deployment_state_shape` naming the part out of shape.
    pub fn validate(&self) -> Result<(), StateError> {
        let path = &self.path;
        check_tenant(path, &self.tenant)?;
        for (index, entry) in self.entries.iter().enumerate() {
            check_falco_entry(path, &format!("entries[{index}]"), entry)?;
        }
        let keys: Vec<&Key> = self.entries.iter().map(|entry| &entry.key).collect();
        check_order(
            path,
            "entries",
            &keys,
            "a key",
            "kind, name, then append (false first)",
        )?;
        check_entry_ids(path, &self.entries)?;
        check_falco_ids(path, "duplicates", &self.duplicates, &self.entries)?;
        check_falco_ids(path, "displaced", &self.displaced, &self.entries)
    }

    /// The entry of *key*.
    #[must_use]
    pub fn get(&self, key: &Key) -> Option<&FalcoEntry> {
        self.entries
            .binary_search_by(|held| held.key.cmp(key))
            .ok()
            .map(|at| &self.entries[at])
    }

    /// Binds *key* to *id* at *version* (replacing the id and version of the
    /// entry that was there, which keeps its other changes) and adds *change*
    /// to the entry's changes. An id the entry held before is not kept:
    /// `duplicates` holds only the ids a replay found in conflict
    /// (sysdig-falco 1.2), and a name-keyed object shares its name with
    /// production on a tenant that accepts `RELEASE`, so the cleanup is not
    /// given one more to delete.
    ///
    /// # Errors
    ///
    /// *key*'s name or *id* is not in shape, *version* is 0, *change* is not
    /// a change of this record (it has a `version`, or a number of 0, or no
    /// `url` or `recorded_at`), the id is one the record holds under
    /// `duplicates` or `displaced` (under any key), or another key's entry
    /// binds it
    /// (`deployment_state_shape`); the record is left as it was.
    pub fn bind(
        &mut self,
        key: &Key,
        id: &str,
        version: Option<u64>,
        change: Change,
    ) -> Result<(), StateError> {
        let entry = FalcoEntry {
            key: key.clone(),
            id: id.to_owned(),
            version,
            changes: vec![change.clone()],
        };
        check_falco_entry(&self.path, "the entry", &entry)?;
        for (name, list) in [
            ("duplicates", &self.duplicates),
            ("displaced", &self.displaced),
        ] {
            if let Some(held) = list.iter().find(|held| held.id == id) {
                return Err(StateError::shape(
                    &self.path,
                    &format!(
                        "{id:?} is held under {name} (of {:?}), so no entry can have it",
                        held.key
                    ),
                ));
            }
        }
        if let Some(other) = self
            .entries
            .iter()
            .find(|held| held.id == id && held.key != *key)
        {
            return Err(StateError::shape(
                &self.path,
                &format!("{id:?} is bound under {:?} already", other.key),
            ));
        }
        match self.entries.binary_search_by(|held| held.key.cmp(key)) {
            Ok(at) => {
                let held = &mut self.entries[at];
                held.id = entry.id;
                held.version = version;
                add(&mut held.changes, change);
            }
            Err(at) => self.entries.insert(at, entry),
        }
        Ok(())
    }

    /// Removes the entry of *key* and its changes; the entry removed.
    pub fn unbind(&mut self, key: &Key) -> Option<FalcoEntry> {
        let at = self
            .entries
            .binary_search_by(|held| held.key.cmp(key))
            .ok()?;
        Some(self.entries.remove(at))
    }

    /// Sets the ids found in conflict: sorted by key then id with no repeat,
    /// none an entry's. An empty list clears them.
    ///
    /// # Errors
    ///
    /// *ids* are out of shape (`deployment_state_shape`); the record is left
    /// as it was.
    pub fn set_duplicates(&mut self, ids: Vec<FalcoId>) -> Result<(), StateError> {
        check_falco_ids(&self.path, "duplicates", &ids, &self.entries)?;
        self.duplicates = ids;
        Ok(())
    }

    /// Sets the state file ids the fold displaced, as
    /// [`Self::set_duplicates`] sets its.
    ///
    /// # Errors
    ///
    /// As [`Self::set_duplicates`].
    pub fn set_displaced(&mut self, ids: Vec<FalcoId>) -> Result<(), StateError> {
        check_falco_ids(&self.path, "displaced", &ids, &self.entries)?;
        self.displaced = ids;
        Ok(())
    }

    /// Whether the record holds no entry, no duplicate and no displaced id:
    /// such a record is deleted, not written.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty() && self.duplicates.is_empty() && self.displaced.is_empty()
    }

    /// Writes the record durably through *fs*, or removes the file when it
    /// [`is_empty`](Self::is_empty).
    ///
    /// # Errors
    ///
    /// The record is one [`load`](Self::load) would refuse
    /// ([`Self::validate`]; nothing is written then), or the file cannot be
    /// written or removed.
    pub fn save(&mut self, fs: &dyn WriteFs) -> std::io::Result<()> {
        self.exists = persist(fs, &self.path, self.is_empty(), || self.render())?;
        Ok(())
    }
}

// ---- Splunk search macros. ----

/// The identity of a macro on a tenant: its app, its name and the number of
/// its arguments. Ordered as the record sorts them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MacroKey {
    /// The app that holds the stanza (`acl.app`), without white space.
    pub app: String,
    /// The name without its arity: `^[A-Za-z0-9_-]+$`.
    pub name: String,
    /// The number of arguments.
    pub arity: u64,
}

/// One macro the record holds, with the changes that hold it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroEntry {
    /// The identity.
    pub key: MacroKey,
    /// The stanza's owner: always `nobody`.
    pub owner: String,
    /// Who can call it.
    pub sharing: Sharing,
    /// The stanza's `updated` as deploy last left it (as in the state file),
    /// not empty; not a change's.
    pub updated: Option<String>,
    /// The pull or merge requests that hold it: never empty, sorted by forge
    /// and number, without a `version`.
    pub changes: Vec<Change>,
}

impl MacroEntry {
    fn json(&self) -> Value {
        let mut object = Map::new();
        object.insert("app".into(), self.key.app.clone().into());
        object.insert("name".into(), self.key.name.clone().into());
        object.insert("arity".into(), self.key.arity.into());
        object.insert("owner".into(), self.owner.clone().into());
        object.insert("sharing".into(), self.sharing.as_str().into());
        if let Some(updated) = &self.updated {
            object.insert("updated".into(), updated.clone().into());
        }
        object.insert("changes".into(), render_changes(&self.changes, false));
        Value::Object(object)
    }
}

/// *entry* as the reader requires it, apart from its place among the others.
fn check_macro_entry(path: &Path, at: &str, entry: &MacroEntry) -> Result<(), StateError> {
    let app = &entry.key.app;
    if app.is_empty() || app.chars().any(char::is_whitespace) {
        return Err(StateError::shape(
            path,
            &format!("{at}.app {app:?} is not a non-empty string without white space"),
        ));
    }
    if !is_name(&entry.key.name) {
        return Err(StateError::shape(
            path,
            &format!(
                "{at}.name {:?} is not a macro name (letters, digits, _ and -)",
                entry.key.name
            ),
        ));
    }
    if entry.owner != OWNER {
        return Err(StateError::shape(
            path,
            &format!("{at}.owner {:?} is not {OWNER:?}", entry.owner),
        ));
    }
    if entry.updated.as_deref() == Some("") {
        return Err(StateError::shape(
            path,
            &format!("{at}.updated is not a non-empty string"),
        ));
    }
    check_change_list(path, &format!("{at}.changes"), &entry.changes, false)
}

fn parse_macro_entry(path: &Path, at: &str, value: &Value) -> Result<MacroEntry, StateError> {
    let object = object_of(path, at, value, &MACRO_ENTRY_KEYS)?;
    let app = string_of(path, at, object, "app")?.to_owned();
    let name = string_of(path, at, object, "name")?.to_owned();
    let Some(arity) = count_of(path, at, object, "arity")? else {
        return Err(StateError::shape(path, &format!("{at} has no arity")));
    };
    let owner = string_of(path, at, object, "owner")?.to_owned();
    let sharing = string_of(path, at, object, "sharing")?;
    let sharing = Sharing::parse(sharing).ok_or_else(|| {
        StateError::shape(
            path,
            &format!("{at}.sharing {sharing:?} is neither \"app\" nor \"global\""),
        )
    })?;
    let updated = match object.get("updated") {
        None => None,
        Some(_) => Some(string_of(path, at, object, "updated")?.to_owned()),
    };
    Ok(MacroEntry {
        key: MacroKey { app, name, arity },
        owner,
        sharing,
        updated,
        changes: changes_of(path, at, object)?,
    })
}

/// One Splunk tenant's inflight record of search macros
/// (`splunk.macros.inflight::1.0`).
#[derive(Clone, Debug, PartialEq)]
pub struct MacrosRecord {
    /// The file.
    pub path: PathBuf,
    /// The tenant, equal to the file's stem.
    pub tenant: String,
    /// The entries, sorted by app, name, then arity, one per identity.
    pub entries: Vec<MacroEntry>,
    /// Root keys this version does not read, kept as written.
    pub extra: Map<String, Value>,
    /// Whether the file exists.
    pub exists: bool,
}

impl MacrosRecord {
    /// Reads and checks the record of *tenant*. A missing file is an empty
    /// record.
    ///
    /// # Errors
    ///
    /// *tenant* cannot name a file, or the file cannot be used
    /// ([`StateError::code`] says why: `deployment_state_shape`).
    pub fn load(fs: &dyn FileSystem, workspace: &Path, tenant: &str) -> Result<Self, StateError> {
        let path = locate(&macros_record_dir(workspace), tenant)?;
        if !fs.is_file(&path) {
            fs.kind_if_present(&path)
                .map_err(|error| StateError::shape(&path, &format!("cannot be read: {error}")))?;
            return Ok(Self {
                path,
                tenant: tenant.to_owned(),
                entries: Vec::new(),
                extra: Map::new(),
                exists: false,
            });
        }
        let text = read_text(fs, &path)?;
        Self::from_file(&path, &text)
    }

    /// Parses one record file: *text*, which *path* names. The tenant must be
    /// *path*'s stem.
    ///
    /// # Errors
    ///
    /// `deployment_state_shape` naming *path* for any part out of shape: the
    /// schema, the tenant, an entry, a change, the order, a repeated identity,
    /// a `duplicates` or `displaced` (a macro has no vendor id), or a record
    /// that holds no entry.
    pub fn from_file(path: &Path, text: &str) -> Result<Self, StateError> {
        let (root, tenant) = read_root(path, text, MACROS_SCHEMA)?;
        for name in ["duplicates", "displaced"] {
            if root.contains_key(name) {
                return Err(StateError::shape(
                    path,
                    &format!("has {name}, which a macro has none of: it has no vendor id"),
                ));
            }
        }
        let entries = entries_of(path, &root)?
            .iter()
            .enumerate()
            .map(|(index, item)| parse_macro_entry(path, &format!("entries[{index}]"), item))
            .collect::<Result<Vec<_>, _>>()?;
        let record = Self {
            path: path.to_path_buf(),
            tenant,
            entries,
            extra: extras(&root, &MACROS_ROOT_KEYS),
            exists: true,
        };
        record.validate()?;
        if record.is_empty() {
            return Err(empty_error(path, "entry"));
        }
        Ok(record)
    }

    /// The file's text: sorted keys, a two-space indent, one trailing
    /// newline.
    ///
    /// # Errors
    ///
    /// When the record is one [`load`](Self::load) would refuse
    /// ([`Self::validate`]; `deployment_state_shape` in the message, kind
    /// `InvalidData`), when it holds nothing, or when the payload does not
    /// serialise.
    pub fn render(&self) -> std::io::Result<String> {
        self.validate().map_err(|error| refused(&error))?;
        if self.is_empty() {
            return Err(refused(&empty_error(&self.path, "entry")));
        }
        let mut payload = self.extra.clone();
        payload.insert("schema".into(), MACROS_SCHEMA.into());
        payload.insert("tenant".into(), self.tenant.clone().into());
        payload.insert(
            "entries".into(),
            Value::Array(self.entries.iter().map(MacroEntry::json).collect()),
        );
        text_of(payload)
    }

    /// Whether what [`render`](Self::render) would write is a record
    /// [`load`](Self::load) takes back as it is, as
    /// [`FalcoRecord::validate`] holds its record to.
    ///
    /// # Errors
    ///
    /// `deployment_state_shape` naming the part out of shape.
    pub fn validate(&self) -> Result<(), StateError> {
        let path = &self.path;
        check_tenant(path, &self.tenant)?;
        for name in ["duplicates", "displaced"] {
            if self.extra.contains_key(name) {
                return Err(StateError::shape(
                    path,
                    &format!("has {name}, which a macro has none of: it has no vendor id"),
                ));
            }
        }
        for (index, entry) in self.entries.iter().enumerate() {
            check_macro_entry(path, &format!("entries[{index}]"), entry)?;
        }
        let keys: Vec<&MacroKey> = self.entries.iter().map(|entry| &entry.key).collect();
        check_order(
            path,
            "entries",
            &keys,
            "an identity",
            "app, name, then arity",
        )
    }

    /// The entry of *key*.
    #[must_use]
    pub fn get(&self, key: &MacroKey) -> Option<&MacroEntry> {
        self.entries
            .binary_search_by(|held| held.key.cmp(key))
            .ok()
            .map(|at| &self.entries[at])
    }

    /// Binds *key* with *sharing* and *updated* (replacing those of the entry
    /// that was there, which keeps its other changes) and adds *change* to the
    /// entry's changes.
    ///
    /// # Errors
    ///
    /// *key* is not in shape, *updated* is empty, or *change* is not a change
    /// of this record (it has a `version`, or a number of 0, or no `url` or
    /// `recorded_at`) (`deployment_state_shape`); the record is left as it
    /// was.
    pub fn bind(
        &mut self,
        key: &MacroKey,
        sharing: Sharing,
        updated: Option<&str>,
        change: Change,
    ) -> Result<(), StateError> {
        let entry = MacroEntry {
            key: key.clone(),
            owner: OWNER.to_owned(),
            sharing,
            updated: updated.map(str::to_owned),
            changes: vec![change.clone()],
        };
        check_macro_entry(&self.path, "the entry", &entry)?;
        match self.entries.binary_search_by(|held| held.key.cmp(key)) {
            Ok(at) => {
                let held = &mut self.entries[at];
                held.sharing = sharing;
                held.updated = entry.updated;
                add(&mut held.changes, change);
            }
            Err(at) => self.entries.insert(at, entry),
        }
        Ok(())
    }

    /// Removes the entry of *key* and its changes; the entry removed.
    pub fn unbind(&mut self, key: &MacroKey) -> Option<MacroEntry> {
        let at = self
            .entries
            .binary_search_by(|held| held.key.cmp(key))
            .ok()?;
        Some(self.entries.remove(at))
    }

    /// Whether the record holds no entry: such a record is deleted, not
    /// written.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Writes the record durably through *fs*, or removes the file when it
    /// [`is_empty`](Self::is_empty).
    ///
    /// # Errors
    ///
    /// The record is one [`load`](Self::load) would refuse
    /// ([`Self::validate`]; nothing is written then), or the file cannot be
    /// written or removed.
    pub fn save(&mut self, fs: &dyn WriteFs) -> std::io::Result<()> {
        self.exists = persist(fs, &self.path, self.is_empty(), || self.render())?;
        Ok(())
    }
}

#[cfg(test)]
#[path = "named_tests.rs"]
mod tests;

//! One vocabulary: a `{field}.vocab.toml` document read into metadata and
//! keyed entries.

use std::sync::OnceLock;

use indexmap::IndexMap;
use opentide_core::json::{Json, Object, TOML_DATETIME_KEY, TomlTable, TomlValue};
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};

use super::{Version, VocabError};

/// The file name suffix of a vocabulary document.
pub const SUFFIX: &str = ".vocab.toml";

/// What entries are indexed by.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyKind {
    /// The entry's `name` (`tlp`: `amber`).
    Name,
    /// The entry's external `id` (`att&ck`: `T1059`).
    Id,
}

/// A stage of a vocabulary: a group of its entries (`surface`'s `OS`,
/// `att&ck`'s tactics). A stage written as a bare string has a name and no id.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Stage {
    /// The stage id, the prefix of a scoped value (`OS` in `OS::Windows`).
    pub id: Option<String>,
    /// The display name.
    pub name: Option<String>,
    /// The description.
    pub description: Option<String>,
}

/// A vocabulary's metadata: everything in the document but its entries.
#[derive(Debug, Clone, PartialEq)]
pub struct Metadata {
    /// The display name (`Traffic Light Protocol`).
    pub name: String,
    /// The field name, which is also the file name's stem (`tlp`).
    pub field: String,
    /// The description.
    pub description: String,
    /// The icon.
    pub icon: String,
    /// What entries are indexed by.
    pub key: KeyKind,
    /// The stages, in order.
    pub stages: Vec<Stage>,
    /// Every other top-level key (`source_version`, `reference`,
    /// `vocab.search_hints`, …).
    pub extra: Object,
}

/// The line of a bundled entry that holds its description.
const DESCRIPTION_LINE: &str = "description = ";

/// An entry's description: its text, or for a bundled vocabulary its entry's
/// line of the compiled-in descriptions, decoded and read the first time it
/// is asked for. A validation reads keys, names and versions, never a
/// description: the bundled descriptions were most of the vocabularies' text,
/// parsed and kept for nothing (#1071), and are now not even decompressed
/// (#1743). It reads, compares and prints as its text.
#[derive(Clone, Default)]
pub struct Description(DescriptionText);

/// A bundled vocabulary's descriptions: a line an entry, decoded when the
/// first is asked for ([`crate::vocab::bundled::DESCRIPTIONS`]).
pub struct Descriptions {
    text: opentide_dataset::TextFn,
    lines: OnceLock<Vec<&'static str>>,
}

impl Descriptions {
    /// The descriptions `text` decodes to, a line an entry.
    pub const fn new(text: opentide_dataset::TextFn) -> Self {
        Self {
            text,
            lines: OnceLock::new(),
        }
    }

    /// The `description = "..."` line of entry `index`; empty for an entry without one.
    fn line(&self, index: usize) -> &'static str {
        self.lines
            .get_or_init(|| (self.text)().lines().collect())
            .get(index)
            .copied()
            .unwrap_or_default()
    }
}

#[derive(Clone)]
enum DescriptionText {
    Text(String),
    Bundled {
        descriptions: &'static Descriptions,
        index: usize,
        read: OnceLock<String>,
    },
}

impl Default for DescriptionText {
    fn default() -> Self {
        Self::Text(String::new())
    }
}

impl Description {
    /// The description of entry `index` of a bundled document.
    fn bundled(descriptions: &'static Descriptions, index: usize) -> Self {
        Self(DescriptionText::Bundled {
            descriptions,
            index,
            read: OnceLock::new(),
        })
    }

    /// The text.
    pub fn as_str(&self) -> &str {
        match &self.0 {
            DescriptionText::Text(text) => text,
            DescriptionText::Bundled {
                descriptions,
                index,
                read,
            } => read.get_or_init(|| {
                Some(descriptions.line(*index))
                    .filter(|line| line.starts_with(DESCRIPTION_LINE))
                    .and_then(|line| toml::from_str::<TomlTable>(line.trim_end()).ok())
                    .and_then(|TomlTable(line)| line.get("description").and_then(text_of))
                    .unwrap_or_default()
            }),
        }
    }
}

impl std::ops::Deref for Description {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl From<String> for Description {
    fn from(text: String) -> Self {
        Self(DescriptionText::Text(text))
    }
}

impl From<&str> for Description {
    fn from(text: &str) -> Self {
        Self(DescriptionText::Text(text.to_owned()))
    }
}

impl PartialEq for Description {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl PartialEq<str> for Description {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Description {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl std::fmt::Debug for Description {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), f)
    }
}

impl std::fmt::Display for Description {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One vocabulary entry.
#[derive(Debug, Clone, PartialEq)]
pub struct Entry {
    /// The key it is indexed by: its name or its id.
    pub key: String,
    /// The display name.
    pub name: String,
    /// The version that added it.
    pub version: Version,
    /// The version that removed it, if any.
    pub removed: Option<Version>,
    /// The description ([`Description`]: a bundled vocabulary's is read
    /// the first time it is asked for).
    pub description: Description,
    /// The icon.
    pub icon: String,
    /// The entry's reference URL (`link`: ATT&CK's page for an ATT&CK entry).
    pub link: String,
    /// The stages it belongs to (`tide.vocab.stages`), in order.
    pub stages: Vec<String>,
    /// Every other key of the entry (`id`, `alias`, `misp`, …).
    pub extra: Object,
}

impl Entry {
    /// Whether the entry belongs to a vocabulary pinned at `pin`: added at or
    /// before it, and not removed at or before it.
    pub fn active_at(&self, pin: Version) -> bool {
        pin.admits(self.version, self.removed)
    }
}

/// A loaded vocabulary.
#[derive(Debug, Clone, PartialEq)]
pub struct Vocabulary {
    /// Everything in the document but its entries.
    pub metadata: Metadata,
    /// The entries by key, in the document's order.
    pub entries: IndexMap<String, Entry>,
    /// Entries the document holds that could not be read, each with why.
    /// They are left out; the vocabulary still loads.
    pub skipped: Vec<String>,
}

impl Vocabulary {
    /// The field name.
    pub fn field(&self) -> &str {
        &self.metadata.field
    }

    /// The ids of the stages that have one, in order.
    pub fn stage_ids(&self) -> impl Iterator<Item = &str> {
        self.metadata.stages.iter().filter_map(|s| s.id.as_deref())
    }

    /// Whether editors get search hints for it (`vocab.search_hints`, on
    /// unless set to false).
    pub fn search_hints(&self) -> bool {
        !matches!(
            self.metadata.extra.get("vocab.search_hints"),
            Some(Json::Bool(false))
        )
    }

    /// Reads the document `text` of the file `file_name`
    /// (`{field}.vocab.toml`), whose `field` must be the file name's stem.
    pub fn from_file(file_name: &str, text: &str) -> Result<Self, VocabError> {
        let vocabulary = Self::parse(text, file_name)?;
        Self::named(file_name, vocabulary)
    }

    /// Reads a bundled document `text` (`{field}.vocab.toml`, compiled in)
    /// item by item, as the engine's catalogs are read (ADR 0013): its
    /// preamble, then its `[[stages]]` and `[[keys]]` one batch at a time, so
    /// no whole TOML document of it is built. The largest were several MiB
    /// each, and vocabularies a validation reads on several threads at once
    /// built theirs together (#1071). The result is [`Vocabulary::from_file`]'s
    /// (a test holds every bundled file to it). A user's own vocabulary is
    /// hand-written, not in the loader's form: it is read whole.
    pub fn from_bundled_file(
        file_name: &str,
        text: &'static str,
        descriptions: &'static Descriptions,
    ) -> Result<Self, VocabError> {
        use opentide_core::catalog::{CatalogError, array_items, preamble};
        let toml_error = |error: CatalogError| VocabError::Toml {
            file: file_name.to_owned(),
            message: error.to_string(),
        };
        let TomlTable(mut table) = preamble(text).map_err(toml_error)?;
        // Most documents have no `[[stages]]` (theirs, if any, is a preamble
        // list): no pass over the whole text to find none.
        if !table.contains_key("stages")
            && (text.starts_with("[[stages]]") || text.contains("\n[[stages]]"))
        {
            let stages = toml_items(text, "stages").map_err(toml_error)?;
            table.insert("stages".to_owned(), Json::Array(stages));
        }
        // The entries, in the document `text` that has no descriptions: those
        // are `descriptions`' lines, read when one is asked for ([`Description`]).
        let keys = if table.contains_key("keys") {
            Keys::Value(table.shift_remove("keys"))
        } else {
            Keys::Read(array_items(text, "keys").map_err(toml_error)?)
        };
        let vocabulary = Self::from_parts(table, keys, file_name, Some(descriptions))?;
        Self::named(file_name, vocabulary)
    }

    /// `vocabulary`, read from `file_name`, whose stem must be its field.
    fn named(file_name: &str, vocabulary: Self) -> Result<Self, VocabError> {
        let stem = file_name
            .strip_suffix(SUFFIX)
            .ok_or_else(|| VocabError::NotAVocabularyFile(file_name.to_owned()))?;
        if vocabulary.field() != stem {
            return Err(VocabError::FieldMismatch {
                file: file_name.to_owned(),
                field: vocabulary.field().to_owned(),
                expected: stem.to_owned(),
            });
        }
        Ok(vocabulary)
    }

    /// Reads a vocabulary document; `source` names it in errors.
    pub fn parse(text: &str, source: &str) -> Result<Self, VocabError> {
        let TomlTable(table) = toml::from_str(text).map_err(|error| VocabError::Toml {
            file: source.to_owned(),
            message: error.to_string(),
        })?;
        Self::from_object(table, source)
    }

    /// Reads a vocabulary document held as a value: the document's top-level
    /// keys (`name`, `field`, `keys`, ...), whether it came from TOML text or
    /// a workspace made it.
    pub fn from_object(mut object: Object, source: &str) -> Result<Self, VocabError> {
        let keys = Keys::Value(object.shift_remove("keys"));
        Self::from_parts(object, keys, source, None)
    }

    /// [`Vocabulary::from_object`] for a document `table` without its `keys`,
    /// which are `keys`; with `descriptions`, those of a bundled document, a
    /// line for each entry.
    fn from_parts(
        mut table: Object,
        keys: Keys,
        source: &str,
        descriptions: Option<&'static Descriptions>,
    ) -> Result<Self, VocabError> {
        let missing = |key: &str| VocabError::MissingKey {
            file: source.to_owned(),
            key: key.to_owned(),
        };
        let invalid = |key: &str, why: &str| VocabError::InvalidKey {
            file: source.to_owned(),
            key: key.to_owned(),
            why: why.to_owned(),
        };
        let name = table.shift_remove("name").ok_or_else(|| missing("name"))?;
        let name = text_of(&name).ok_or_else(|| invalid("name", "not a string"))?;
        let field = table
            .shift_remove("field")
            .ok_or_else(|| missing("field"))?;
        let Json::Str(field) = field else {
            return Err(invalid("field", "not a string"));
        };
        if field.is_empty() {
            return Err(invalid("field", "empty"));
        }
        let key = match (table.shift_remove("key"), table.shift_remove("model")) {
            (Some(Json::Str(key)), _) if key == "name" => KeyKind::Name,
            (Some(Json::Str(key)), _) if key == "id" => KeyKind::Id,
            (Some(_), _) => return Err(invalid("key", "neither `name` nor `id`")),
            (None, Some(Json::Bool(true))) => KeyKind::Id,
            (None, Some(Json::Bool(false)) | None) => KeyKind::Name,
            (None, Some(_)) => return Err(invalid("model", "not a boolean")),
        };
        let entries_raw = match keys {
            Keys::Read(items) => Entries::Read(items),
            Keys::Value(None) => Entries::Read(Vec::new()),
            Keys::Value(Some(Json::Array(entries))) => Entries::Value(entries),
            Keys::Value(Some(_)) => return Err(invalid("keys", "not a list")),
        };
        let stages = match table.shift_remove("stages") {
            None => Vec::new(),
            Some(Json::Array(stages)) => stages
                .iter()
                .map(|stage| {
                    stage_of(stage)
                        .ok_or_else(|| invalid("stages", "a stage is neither a string nor a table"))
                })
                .collect::<Result<_, _>>()?,
            Some(_) => return Err(invalid("stages", "not a list")),
        };
        let description = take_text(&mut table, "description")
            .map_err(|()| invalid("description", "not a string"))?;
        let icon = take_text(&mut table, "icon").map_err(|()| invalid("icon", "not a string"))?;

        let (entries, skipped) = build_entries(entries_raw, key, source, descriptions)?;
        Ok(Self {
            metadata: Metadata {
                name,
                field,
                description,
                icon,
                key,
                stages,
                extra: table,
            },
            entries,
            skipped,
        })
    }
}

/// The entries of a document, and what was skipped of them, each by why.
fn build_entries(
    entries_raw: Entries,
    key: KeyKind,
    source: &str,
    descriptions: Option<&'static Descriptions>,
) -> Result<(IndexMap<String, Entry>, Vec<String>), VocabError> {
    let mut entries = IndexMap::with_capacity(match &entries_raw {
        Entries::Read(items) => items.len(),
        Entries::Value(values) => values.len(),
    });
    let mut skipped = Vec::new();
    let mut add = |index: usize, raw: Option<Raw>| -> Result<(), VocabError> {
        match raw
            .ok_or(EntryError::NotATable)
            .and_then(|raw| entry_of(raw, key))
        {
            Ok(mut entry) => {
                // Only a description the read left out: one written
                // otherwise was parsed, and keeps its text.
                if entry.description.is_empty()
                    && let Some(descriptions) = descriptions
                {
                    entry.description = Description::bundled(descriptions, index);
                }
                if entries.contains_key(&entry.key) {
                    return Err(VocabError::DuplicateKey {
                        file: source.to_owned(),
                        key: entry.key,
                        index,
                    });
                }
                entries.insert(entry.key.clone(), entry);
            }
            Err(why) => skipped.push(format!("entry {index}: {why}")),
        }
        Ok(())
    };
    match entries_raw {
        Entries::Read(items) => {
            for (index, raw) in items.into_iter().enumerate() {
                add(index, Some(raw))?;
            }
        }
        Entries::Value(values) => {
            for (index, value) in values.into_iter().enumerate() {
                add(index, Raw::of(value))?;
            }
        }
    }
    Ok((entries, skipped))
}

/// The entries a document holds, as they are passed on to be built.
enum Keys {
    /// Read from TOML items.
    Read(Vec<Raw>),
    /// A document's own `keys` value, if it has one.
    Value(Option<Json>),
}

/// [`Keys`], checked to be a list.
enum Entries {
    Read(Vec<Raw>),
    Value(Vec<Json>),
}

/// One entry of `keys`, its known keys apart from the rest: what the reader
/// takes of it, and `extra`, the other keys in the order a `toml::Table` held
/// them (sorted) when it was read from TOML.
#[derive(Default)]
struct Raw {
    name: Option<Json>,
    version: Option<Json>,
    removed: Option<Json>,
    stages: Option<Json>,
    description: Option<Json>,
    icon: Option<Json>,
    link: Option<Json>,
    extra: Object,
}

impl Raw {
    /// The entry a value is; `None` when it is not a table.
    fn of(value: Json) -> Option<Self> {
        let Json::Object(mut table) = value else {
            return None;
        };
        Some(Self {
            name: table.shift_remove("name"),
            version: table.shift_remove("version"),
            removed: table.shift_remove("removed"),
            stages: table.shift_remove("tide.vocab.stages"),
            description: table.shift_remove("description"),
            icon: table.shift_remove("icon"),
            link: table.shift_remove("link"),
            extra: table,
        })
    }

    /// Holds `key`'s `value`.
    fn put(&mut self, key: String, value: Json) {
        let known = match key.as_str() {
            "name" => &mut self.name,
            "version" => &mut self.version,
            "removed" => &mut self.removed,
            "tide.vocab.stages" => &mut self.stages,
            "description" => &mut self.description,
            "icon" => &mut self.icon,
            "link" => &mut self.link,
            _ => {
                self.extra.insert(key, value);
                return;
            }
        };
        *known = Some(value);
    }
}

/// A `[[keys]]` table straight from TOML text, with no `toml::Value` of it:
/// each key goes to its place as it is read.
impl<'de> Deserialize<'de> for Raw {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct RawVisitor;

        impl<'de> Visitor<'de> for RawVisitor {
            type Value = Raw;

            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("a TOML table")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Raw, A::Error> {
                let mut raw = Raw::default();
                while let Some(key) = map.next_key::<String>()? {
                    if key == TOML_DATETIME_KEY {
                        return Err(serde::de::Error::invalid_type(
                            serde::de::Unexpected::Other("a date"),
                            &self,
                        ));
                    }
                    let TomlValue(value) = map.next_value()?;
                    raw.put(key, value);
                }
                if !raw.extra.keys().is_sorted() {
                    raw.extra.sort_unstable_keys();
                }
                Ok(raw)
            }
        }

        deserializer.deserialize_any(RawVisitor)
    }
}

/// A scalar's text: a string as written, a number or a boolean in decimal
/// or `true`/`false`. Arrays, tables and dates are not text.
fn text_of(value: &Json) -> Option<String> {
    match value {
        Json::Str(text) => Some(text.clone()),
        Json::Int(number) => Some(number.to_string()),
        Json::UInt(number) => Some(number.to_string()),
        Json::Float(number) if number.fract() == 0.0 && number.is_finite() => {
            Some(format!("{number:.1}"))
        }
        Json::Float(number) => Some(number.to_string()),
        Json::Bool(flag) => Some(flag.to_string()),
        Json::Null | Json::Array(_) | Json::Object(_) => None,
    }
}

/// [`text_of`] for a value that is not wanted after: a string is its own text.
fn text_owned(value: Json) -> Option<String> {
    match value {
        Json::Str(text) => Some(text),
        value => text_of(&value),
    }
}

/// The items of `[[key]]` in a bundled document's `text`, read as TOML.
fn toml_items(text: &str, key: &str) -> Result<Vec<Json>, opentide_core::catalog::CatalogError> {
    let items: Vec<TomlValue> = opentide_core::catalog::array_items(text, key)?;
    Ok(items.into_iter().map(|TomlValue(item)| item).collect())
}

/// Why an entry of a vocabulary is skipped: what [`Vocabulary::skipped`]
/// says of it, as data until it is written down.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
enum EntryError {
    /// A TOML float for a version, which keeps no trailing zero.
    #[error(
        "`{key}` {number} is a number, which drops trailing zeros (1.10 reads as 1.1): write it \
         as a string, \"M.m\""
    )]
    FloatVersion { key: &'static str, number: f64 },
    /// A version or `removed` that is not `M.m`.
    #[error("`{key}` {shown} is not M.m")]
    NotAVersion { key: &'static str, shown: String },
    /// An entry that is not a table.
    #[error("not a table")]
    NotATable,
    /// No `name`.
    #[error("no `name`")]
    NoName,
    /// No `id`, on a vocabulary keyed by it.
    #[error("no `id`")]
    NoId,
    /// A key that is not text.
    #[error("`{0}` is not text")]
    NotText(&'static str),
    /// An empty key.
    #[error("an empty key")]
    EmptyKey,
    /// A `removed` that is not after `version`.
    #[error("`removed` {removed} is not later than `version` {version}: the entry is never active")]
    NeverActive { removed: Version, version: Version },
    /// A stage that is not a string.
    #[error("stage {0} is not a string")]
    StageNotText(String),
    /// `tide.vocab.stages` that is not a list.
    #[error("`tide.vocab.stages` {0} is not a list")]
    StagesNotAList(String),
}

/// An entry's `version` or `removed`: `M.m`, written as a string. A TOML
/// float is refused, since it keeps no trailing zero (`1.10` reads as `1.1`,
/// another version).
fn version_of(key: &'static str, value: &Json) -> Result<Version, EntryError> {
    match value {
        Json::Float(number) => Err(EntryError::FloatVersion {
            key,
            number: *number,
        }),
        value => text_of(value)
            .and_then(|text| text.parse().ok())
            .ok_or_else(|| EntryError::NotAVersion {
                key,
                shown: value.to_compact(),
            }),
    }
}

fn take_text(table: &mut Object, key: &str) -> Result<String, ()> {
    match table.shift_remove(key) {
        None => Ok(String::new()),
        Some(Json::Str(text)) => Ok(text),
        Some(_) => Err(()),
    }
}

fn stage_of(value: &Json) -> Option<Stage> {
    match value {
        Json::Str(name) => Some(Stage {
            id: None,
            name: Some(name.clone()),
            description: None,
        }),
        Json::Object(table) => {
            let text = |key: &str| table.get(key).and_then(text_of);
            Some(Stage {
                id: text("id"),
                name: text("name"),
                description: text("description"),
            })
        }
        _ => None,
    }
}

fn entry_of(raw: Raw, key: KeyKind) -> Result<Entry, EntryError> {
    let Raw {
        name,
        version,
        removed,
        stages: stages_raw,
        description,
        icon,
        link,
        extra,
    } = raw;
    let name = name.ok_or(EntryError::NoName)?;
    let name = text_owned(name).ok_or(EntryError::NotText("name"))?;
    let key_text = match key {
        KeyKind::Name => name.clone(),
        KeyKind::Id => extra
            .get("id")
            .ok_or(EntryError::NoId)
            .and_then(|id| text_of(id).ok_or(EntryError::NotText("id")))?,
    };
    if key_text.is_empty() {
        return Err(EntryError::EmptyKey);
    }
    let version = match version {
        None => Version::new(1, 0),
        Some(value) => version_of("version", &value)?,
    };
    let removed = match removed {
        None | Some(Json::Bool(false)) => None,
        Some(Json::Str(text)) if text.is_empty() => None,
        Some(value) => Some(version_of("removed", &value)?),
    };
    if let Some(removed) = removed.filter(|removed| *removed <= version) {
        return Err(EntryError::NeverActive { removed, version });
    }
    let stages_raw = stages_raw.or_else(|| {
        extra
            .get("tide")
            .and_then(|tide| tide.get("vocab"))
            .and_then(|vocab| vocab.get("stages"))
            .cloned()
    });
    let stages = match stages_raw {
        None => Vec::new(),
        Some(Json::Str(stage)) => vec![stage],
        Some(Json::Array(stages)) => stages
            .into_iter()
            .map(|stage| match stage {
                Json::Str(stage) => Ok(stage),
                other => Err(EntryError::StageNotText(other.to_compact())),
            })
            .collect::<Result<_, _>>()?,
        Some(other) => {
            return Err(EntryError::StagesNotAList(other.to_compact()));
        }
    };
    let text = |key: &'static str, value: Option<Json>| -> Result<String, EntryError> {
        match value {
            None => Ok(String::new()),
            Some(value) => text_owned(value).ok_or(EntryError::NotText(key)),
        }
    };
    let description = Description::from(text("description", description)?);
    let icon = text("icon", icon)?;
    let link = text("link", link)?;
    Ok(Entry {
        key: key_text,
        name,
        version,
        removed,
        description,
        icon,
        link,
        stages,
        extra,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const TLP: &str = r#"
name = "Traffic Light Protocol"
field = "tlp"
key = "name"
[[keys]]
version = "1.0"
id = "TLP:CLEAR"
name = "clear"
[[keys]]
name = "amber"
version = "1.1"
removed = "2.0"
"tide.vocab.stages" = "Sharing"
[[keys]]
version = "1.0"
[[keys]]
name = "red"
version = "one"
"#;

    #[test]
    fn reads_metadata_and_entries_in_order() {
        let tlp = Vocabulary::from_file("tlp.vocab.toml", TLP).unwrap();
        assert_eq!(tlp.metadata.name, "Traffic Light Protocol");
        assert_eq!(tlp.metadata.key, KeyKind::Name);
        assert_eq!(tlp.entries.keys().collect::<Vec<_>>(), ["clear", "amber"]);
        let amber = &tlp.entries["amber"];
        assert_eq!(amber.version, Version::new(1, 1));
        assert_eq!(amber.removed, Some(Version::new(2, 0)));
        assert_eq!(amber.stages, ["Sharing"]);
        assert_eq!(tlp.entries["clear"].extra["id"].as_str(), Some("TLP:CLEAR"));
        // The entry without a name and the one with a bad version are skipped, and said so.
        assert_eq!(tlp.skipped.len(), 2, "{:?}", tlp.skipped);
        assert!(tlp.search_hints());
    }

    #[test]
    fn pins_admit_cumulative_minors_until_removal() {
        let tlp = Vocabulary::from_file("tlp.vocab.toml", TLP).unwrap();
        let amber = &tlp.entries["amber"];
        assert!(!amber.active_at(Version::new(1, 0)));
        assert!(amber.active_at(Version::new(1, 1)));
        assert!(amber.active_at(Version::new(1, 9)));
        assert!(!amber.active_at(Version::new(2, 0)));
    }

    #[test]
    fn the_field_must_match_the_file_name() {
        let error = Vocabulary::from_file("pap.vocab.toml", TLP).unwrap_err();
        assert!(matches!(error, VocabError::FieldMismatch { .. }), "{error}");
        let error = Vocabulary::from_file("tlp.toml", TLP).unwrap_err();
        assert!(matches!(error, VocabError::NotAVocabularyFile(_)));
    }

    #[test]
    fn id_keyed_and_legacy_model_flag() {
        let text = "name = \"G\"\nfield = \"g\"\nmodel = true\n[[keys]]\nid = \"G1\"\nname = \"One\"\n[[keys]]\nname = \"no id\"\n";
        let groups = Vocabulary::parse(text, "g").unwrap();
        assert_eq!(groups.metadata.key, KeyKind::Id);
        assert_eq!(groups.entries.keys().collect::<Vec<_>>(), ["G1"]);
        assert_eq!(groups.skipped, ["entry 1: no `id`"]);
    }

    #[test]
    fn stages_as_strings_or_tables_and_nested_entry_stages() {
        let text = r#"
name = "S"
field = "s"
stages = ["Execution", { id = "OS", name = "Operating Systems" }]
[[keys]]
name = "Windows"
tide = { vocab = { stages = ["OS"] } }
"#;
        let surface = Vocabulary::parse(text, "s").unwrap();
        assert_eq!(
            surface.metadata.stages[0].name.as_deref(),
            Some("Execution")
        );
        assert_eq!(surface.metadata.stages[0].id, None);
        assert_eq!(surface.stage_ids().collect::<Vec<_>>(), ["OS"]);
        assert_eq!(surface.entries["Windows"].stages, ["OS"]);
    }

    #[test]
    fn document_errors() {
        let duplicate =
            "name = \"T\"\nfield = \"t\"\n[[keys]]\nname = \"a\"\n[[keys]]\nname = \"a\"\n";
        assert!(matches!(
            Vocabulary::parse(duplicate, "t").unwrap_err(),
            VocabError::DuplicateKey { index: 1, .. }
        ));
        assert!(matches!(
            Vocabulary::parse("field = \"t\"\n", "t").unwrap_err(),
            VocabError::MissingKey { .. }
        ));
        assert!(matches!(
            Vocabulary::parse("name = \"T\"\nfield = \"t\"\nkey = \"uuid\"\n", "t").unwrap_err(),
            VocabError::InvalidKey { .. }
        ));
        assert!(matches!(
            Vocabulary::parse("name = \"T\"\nfield = \"t\"\nkeys = 3\n", "t").unwrap_err(),
            VocabError::InvalidKey { .. }
        ));
        assert!(matches!(
            Vocabulary::parse("name = [", "t").unwrap_err(),
            VocabError::Toml { .. }
        ));
    }

    fn entries(keys: &str) -> Vocabulary {
        Vocabulary::parse(&format!("name = \"T\"\nfield = \"t\"\n{keys}"), "t").unwrap()
    }

    #[test]
    fn removed_false_or_empty_means_never_removed() {
        let set = entries(
            "[[keys]]\nname = \"a\"\nremoved = false\n[[keys]]\nname = \"b\"\nremoved = \"\"\n\
             [[keys]]\nname = \"c\"\nremoved = true\n",
        );
        assert_eq!(set.entries["a"].removed, None);
        assert_eq!(set.entries["b"].removed, None);
        assert!(set.entries["a"].active_at(Version::new(99, 0)));
        assert!(set.entries["b"].active_at(Version::new(99, 0)));
        // `true` is no version: the entry is skipped, not kept as never removed.
        assert!(!set.entries.contains_key("c"));
        assert_eq!(set.skipped, ["entry 2: `removed` true is not M.m"]);
    }

    /// #1950: every reason an entry is skipped, with the words it has always
    /// been given.
    #[test]
    fn an_entry_error_keeps_its_words() {
        let cases = [
            (
                EntryError::FloatVersion {
                    key: "version",
                    number: 1.1,
                },
                "`version` 1.1 is a number, which drops trailing zeros (1.10 reads as 1.1): \
                 write it as a string, \"M.m\"",
            ),
            (
                EntryError::NotAVersion {
                    key: "removed",
                    shown: "true".into(),
                },
                "`removed` true is not M.m",
            ),
            (EntryError::NotATable, "not a table"),
            (EntryError::NoName, "no `name`"),
            (EntryError::NoId, "no `id`"),
            (EntryError::NotText("icon"), "`icon` is not text"),
            (EntryError::EmptyKey, "an empty key"),
            (
                EntryError::NeverActive {
                    removed: Version::new(1, 0),
                    version: Version::new(1, 0),
                },
                "`removed` 1.0 is not later than `version` 1.0: the entry is never active",
            ),
            (
                EntryError::StageNotText("1".into()),
                "stage 1 is not a string",
            ),
            (
                EntryError::StagesNotAList("{}".into()),
                "`tide.vocab.stages` {} is not a list",
            ),
        ];
        for (error, words) in cases {
            assert_eq!(error.to_string(), words);
        }
    }

    #[test]
    fn an_empty_key_is_skipped() {
        let names = entries("[[keys]]\nname = \"\"\n[[keys]]\nname = \"x\"\n");
        assert_eq!(names.entries.keys().collect::<Vec<_>>(), ["x"]);
        assert_eq!(names.skipped, ["entry 0: an empty key"]);
        let ids = Vocabulary::parse(
            "name = \"T\"\nfield = \"t\"\nkey = \"id\"\n[[keys]]\nname = \"x\"\nid = \"\"\n",
            "t",
        )
        .unwrap();
        assert!(ids.entries.is_empty());
        assert_eq!(ids.skipped, ["entry 0: an empty key"]);
    }

    #[test]
    fn search_hints_are_on_unless_set_to_false() {
        assert!(entries("").search_hints());
        assert!(entries("\"vocab.search_hints\" = true\n").search_hints());
        assert!(!entries("\"vocab.search_hints\" = false\n").search_hints());
        // Anything but the boolean false leaves them on.
        assert!(entries("\"vocab.search_hints\" = \"false\"\n").search_hints());
    }

    /// A TOML float keeps no trailing zero, so `version = 1.10` would read as
    /// 1.1: refused, with what to write instead. A string or an integer reads.
    #[test]
    fn a_float_version_is_refused() {
        let set = entries(
            "[[keys]]\nname = \"a\"\nversion = 1.10\n[[keys]]\nname = \"b\"\nremoved = 2.0\n\
             [[keys]]\nname = \"c\"\nversion = \"1.10\"\n[[keys]]\nname = \"d\"\nversion = 2\n",
        );
        assert_eq!(set.entries.keys().collect::<Vec<_>>(), ["c", "d"]);
        assert_eq!(set.entries["c"].version, Version::new(1, 10));
        assert_eq!(set.entries["d"].version, Version::new(2, 0));
        assert_eq!(set.skipped.len(), 2, "{:?}", set.skipped);
        assert!(
            set.skipped[0]
                .starts_with("entry 0: `version` 1.1 is a number, which drops trailing zeros"),
            "{}",
            set.skipped[0]
        );
        assert!(set.skipped[0].ends_with("write it as a string, \"M.m\""));
        assert!(
            set.skipped[1].starts_with("entry 1: `removed` 2 is a number"),
            "{}",
            set.skipped[1]
        );
    }

    #[test]
    fn an_entry_removed_before_it_was_added_is_refused() {
        let set = entries(
            "[[keys]]\nname = \"a\"\nversion = \"1.2\"\nremoved = \"1.2\"\n\
             [[keys]]\nname = \"b\"\nversion = \"1.2\"\nremoved = \"1.1\"\n\
             [[keys]]\nname = \"c\"\nversion = \"1.2\"\nremoved = \"1.3\"\n",
        );
        assert_eq!(set.entries.keys().collect::<Vec<_>>(), ["c"]);
        assert_eq!(
            set.skipped,
            [
                "entry 0: `removed` 1.2 is not later than `version` 1.2: the entry is never active",
                "entry 1: `removed` 1.1 is not later than `version` 1.2: the entry is never active",
            ]
        );
    }

    /// What a vocabulary's other keys hold reaches a reader as the document
    /// wrote it (#1967): a nested table, non-ASCII text, an integer at the `i64`
    /// bounds, a float, a date as its text, and a list, at the top level and in
    /// an entry; the same document read whole and item by item.
    #[test]
    fn extra_keys_keep_their_values() {
        const TEXT: &str = r#"
name = "Edge"
field = "edge"
key = "name"
released = 2024-05-06
"vocab.search_hints" = false
[reference]
title = "日本語 é 😀"
pages = [1, 2]
[reference.nested]
deep = { x = 9223372036854775807, y = -9223372036854775808 }
[[keys]]
name = "ünï"
ratio = 1.0
alias = ["Ä", 2, true]
seen = 2023-01-02T03:04:05Z
[keys.more]
"dotted.key" = "日本"
"#;
        let vocabulary = Vocabulary::from_file("edge.vocab.toml", TEXT).unwrap();
        assert!(vocabulary.skipped.is_empty(), "{:?}", vocabulary.skipped);
        assert!(!vocabulary.search_hints());
        let extra = &vocabulary.metadata.extra;
        assert_eq!(extra["released"], Json::str("2024-05-06"));
        assert_eq!(
            extra["reference"].to_compact(),
            r#"{"nested":{"deep":{"x":9223372036854775807,"y":-9223372036854775808}},"pages":[1,2],"title":"日本語 é 😀"}"#
        );
        let entry = &vocabulary.entries["ünï"];
        assert_eq!(entry.extra["ratio"], Json::Float(1.0));
        assert_eq!(entry.extra["alias"].to_compact(), r#"["Ä",2,true]"#);
        assert_eq!(entry.extra["seen"], Json::str("2023-01-02T03:04:05Z"));
        assert_eq!(entry.extra["more"].to_compact(), r#"{"dotted.key":"日本"}"#);
        // Everything read goes out of `extra`; what is left is only the rest.
        assert!(!entry.extra.contains_key("name"));
    }

    /// The top-level keys of specifications RFC 0009, a boolean and a table before `[[stages]]`,
    /// are read whole and item by item, as a user's file and a bundled one are.
    #[test]
    fn a_scoped_and_a_deprecated_vocabulary_read_the_same_either_way() {
        const TEXT: &str = "name = \"V\"\nfield = \"v\"\nscoped = true\n\n[deprecated]\n\
                            since = \"2026-10-13\"\nsunset = \"2027-04-13\"\nreason = \"r\"\n\n\
                            [[stages]]\nid = \"a\"\n\n[[keys]]\nname = \"k\"\nversion = \"1.0\"\n\
                            \"tide.vocab.stages\" = \"a\"\n";
        static NO_DESCRIPTIONS: Descriptions = Descriptions::new(|| "\n");
        let whole = Vocabulary::from_file("v.vocab.toml", TEXT).unwrap();
        assert_eq!(whole.metadata.extra["scoped"], Json::Bool(true));
        assert_eq!(
            whole.metadata.extra["deprecated"].to_compact(),
            r#"{"reason":"r","since":"2026-10-13","sunset":"2027-04-13"}"#
        );
        assert_eq!(whole.stage_ids().collect::<Vec<_>>(), ["a"]);
        assert_eq!(whole.entries["k"].stages, ["a"]);
        let bundled =
            Vocabulary::from_bundled_file("v.vocab.toml", TEXT, &NO_DESCRIPTIONS).unwrap();
        assert_eq!(bundled, whole);
    }

    /// A vocabulary a workspace builds in memory holds a `null` and an integer
    /// past `i64` as they are: a `toml::Table` could hold neither.
    #[test]
    fn an_object_vocabulary_keeps_a_null_and_an_integer_past_i64() {
        let document = Object::from([
            ("name".to_owned(), Json::str("Built")),
            ("field".to_owned(), Json::str("built")),
            ("key".to_owned(), Json::str("id")),
            ("nothing".to_owned(), Json::Null),
            ("big".to_owned(), Json::UInt(u64::MAX)),
            (
                "keys".to_owned(),
                Json::Array(vec![Json::object([
                    ("id", Json::str("1")),
                    ("name", Json::str("one")),
                    ("past", Json::Int(9_007_199_254_740_993)),
                    ("none", Json::Null),
                    ("tree", Json::object([("k", Json::Array(vec![Json::Null]))])),
                ])]),
            ),
        ]);
        let vocabulary = Vocabulary::from_object(document, "built").unwrap();
        assert_eq!(vocabulary.metadata.extra["nothing"], Json::Null);
        assert_eq!(vocabulary.metadata.extra["big"], Json::UInt(u64::MAX));
        let extra = &vocabulary.entries["1"].extra;
        assert_eq!(extra["past"], Json::Int(9_007_199_254_740_993));
        assert_eq!(extra["none"], Json::Null);
        assert_eq!(extra["tree"].to_compact(), r#"{"k":[null]}"#);
        // The id is the key and also an extra key, as it was.
        assert_eq!(extra["id"], Json::str("1"));
    }

    #[test]
    fn scalar_text() {
        assert_eq!(text_of(&Json::Float(1.0)).as_deref(), Some("1.0"));
        assert_eq!(text_of(&Json::Float(1.5)).as_deref(), Some("1.5"));
        assert_eq!(text_of(&Json::Int(7)).as_deref(), Some("7"));
        assert_eq!(text_of(&Json::Bool(true)).as_deref(), Some("true"));
        assert_eq!(text_of(&Json::Array(Vec::new())), None);
        // #1614: a float with a fraction keeps every digit; only a whole
        // one is written with `.0`.
        assert_eq!(text_of(&Json::Float(1.25)).as_deref(), Some("1.25"));
        assert_eq!(text_of(&Json::Float(-0.125)).as_deref(), Some("-0.125"));
        assert_eq!(text_of(&Json::Float(f64::INFINITY)).as_deref(), Some("inf"));
    }

    #[test]
    fn description_and_icon_are_the_documents_text_or_empty() {
        // #1614
        let text = "name = \"N\"\nfield = \"f\"\nkey = \"name\"\n";
        let set = Vocabulary::from_file(
            "f.vocab.toml",
            &format!("{text}description = \"About f\"\nicon = \"flag\"\n"),
        )
        .unwrap();
        assert_eq!(set.metadata.description, "About f");
        assert_eq!(set.metadata.icon, "flag");
        let unset = Vocabulary::from_file("f.vocab.toml", text).unwrap();
        assert_eq!(unset.metadata.description, "");
        assert_eq!(unset.metadata.icon, "");
    }
}

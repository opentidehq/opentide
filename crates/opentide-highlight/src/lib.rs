//! Frozen HighlightSpec and semantic-token encoding.
//!
//! Capture rename in `highlights/spec.toml` is a **major** (breaking) change.
//! Adding captures is a minor.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]

mod engine;
mod function_names;
mod keywords;
mod markdown;
mod tide_grammar;
mod tide_model;
pub use tide_grammar::{
    BLOCK_TEXT_SCOPE, ENUM_MEMBER_SCOPE, ENUM_VALUE_SCOPE, KEY_SCOPE, KEY_VALUE_SCOPE,
    LIST_DASH_SCOPE, LSP_TYPE_SCOPES, VALUE_SCOPE, block_text_scope, capture_base_scope,
    construct_captures, construct_scope, plain_value_scope, quoted_value_scope,
};
mod tm_extras;

use opentide_core::text::cut;
use opentide_core::{ByteSpan, LanguageId, LineIndex, Range};
use vstd::prelude::*;

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock, RwLock, Weak};
use thiserror::Error;

pub use engine::{AnalyzeResult, Profile, QueryEngine, Setting};
pub use keywords::{Capture, Keywords, keywords};
pub use markdown::highlight_markdown_line;
use tide_model::Repr;
pub use tide_model::{Choices, TideField, TideSchemaRoot};
use tide_model::{StoredCatalog, TideFieldsFile};
pub use tm_extras::builtins as function_names;

pub fn spec_toml() -> &'static str {
    opentide_dataset::text!("highlights/spec.toml")
}
/// Tide field catalog generated from the Rust models (`cargo xtask codegen`).
pub fn tide_fields_json() -> &'static str {
    opentide_dataset::text!("data/catalogs/tide/generated/fields.json")
}
#[derive(Debug, Error)]
pub enum HighlightError {
    #[error("highlight spec: {0}")]
    Spec(String),
    #[error("unknown capture '{0}' (not in highlights/spec.toml)")]
    UnknownCapture(String),
    #[error("tide field catalog: {0}")]
    Catalog(serde_json::Error),
    #[error("tide field catalog: fields.json lists no fields")]
    EmptyCatalog,
}

#[derive(Debug, Clone, Deserialize)]
struct SpecFile {
    meta: SpecMeta,
    captures: BTreeMap<String, CaptureMaps>,
}

#[derive(Debug, Clone, Deserialize)]
struct SpecMeta {
    id: String,
    version: String,
    legend: Vec<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct CaptureMaps {
    pub tm: String,
    pub monaco: String,
    pub helix: String,
}

#[derive(Debug, Clone)]
pub struct HighlightSpec {
    pub id: String,
    pub version: String,
    pub legend: Vec<String>,
    pub captures: BTreeMap<String, CaptureMaps>,
}

impl HighlightSpec {
    /// A copy of the compiled-in spec ([`HighlightSpec::shared`]).
    pub fn load() -> Result<Self, HighlightError> {
        Self::shared().cloned()
    }

    /// The compiled-in spec (`highlights/spec.toml`), parsed once per
    /// process and borrowed: a copy per analysis, its maps of every capture
    /// cloned, was a few percent of a short query's analysis in every
    /// language.
    pub fn shared() -> Result<&'static Self, HighlightError> {
        static SPEC: OnceLock<HighlightSpec> = OnceLock::new();
        if let Some(spec) = SPEC.get() {
            return Ok(spec);
        }
        let file: SpecFile =
            toml::from_str(spec_toml()).map_err(|e| HighlightError::Spec(e.to_string()))?;
        if file.meta.legend.is_empty() {
            return Err(HighlightError::Spec("empty legend".into()));
        }
        for name in &file.meta.legend {
            if !file.captures.contains_key(name) {
                return Err(HighlightError::Spec(format!(
                    "legend entry '{name}' has no [captures] maps"
                )));
            }
        }
        let spec = Self {
            id: file.meta.id,
            version: file.meta.version,
            legend: file.meta.legend,
            captures: file.captures,
        };
        Ok(SPEC.get_or_init(|| spec))
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "an index into the spec's token types, a few dozen"
    )]
    pub fn token_index(&self, capture: &str) -> Result<u32, HighlightError> {
        self.legend
            .iter()
            .position(|n| n == capture)
            .map(|i| i as u32)
            .ok_or_else(|| HighlightError::UnknownCapture(capture.to_string()))
    }

    pub fn contains_capture(&self, capture: &str) -> bool {
        self.captures.contains_key(capture)
    }
}

/// A catalog lives as long as the process (the bundled one is a `static`, a
/// workspace's is leaked), so its indexes borrow their keys from its rows: an
/// owned key was four allocations for each of some two thousand rows, on the
/// first Tide answer of a process.
struct TideCatalog {
    opentide: String,
    fields: &'static [TideField],
    schemas: BTreeMap<String, TideSchemaRoot>,
    by_path: BTreeMap<&'static str, BTreeMap<&'static str, usize>>,
    children: BTreeMap<&'static str, BTreeMap<&'static str, Vec<usize>>>,
    /// Family → its newest schema id in the catalog.
    newest: BTreeMap<&'static str, &'static str>,
}

impl TideCatalog {
    /// The catalog key for `schema`: the schema id itself when the catalog
    /// has it; a family key (older catalogs); else the family's newest
    /// revision, so an unknown revision or a bare family still resolves.
    fn resolve<'a>(&'a self, schema: &'a str) -> Option<&'a str> {
        if self.by_path.contains_key(schema) {
            return Some(schema);
        }
        let family = schema.split("::").next().unwrap_or(schema);
        if self.by_path.contains_key(family) {
            return Some(family);
        }
        self.newest.get(family).copied()
    }
}

/// A field of a Tide catalog, read as a [`TideField`]. It shares the
/// ownership of its catalog: a workspace's catalog lives as long as
/// something reads it, and no longer (#4795).
#[derive(Clone)]
pub struct TideFieldRef {
    catalog: Arc<TideCatalog>,
    /// The field's place in the catalog's list, which every ref is made with.
    index: usize,
}

impl std::ops::Deref for TideFieldRef {
    type Target = TideField;

    #[expect(
        clippy::indexing_slicing,
        reason = "`TideCatalog::field` checks the index, and a catalog never changes"
    )]
    fn deref(&self) -> &TideField {
        &self.catalog.fields[self.index]
    }
}

impl TideCatalog {
    /// The place of the field at `schema` and `path` ([`tide_field_at`]).
    fn index_of(&self, schema: &str, path: &str) -> Option<usize> {
        let key = self.resolve(schema)?;
        self.by_path.get(key)?.get(path).copied()
    }

    /// The field at `index` of `catalog`'s list.
    fn field(catalog: &Arc<Self>, index: usize) -> Option<TideFieldRef> {
        (index < catalog.fields.len()).then(|| TideFieldRef {
            catalog: Arc::clone(catalog),
            index,
        })
    }
}

fn revision_key(schema_id: &str) -> Vec<u32> {
    schema_id
        .split_once("::")
        .map(|(_, revision)| {
            revision
                .split('.')
                .map(|part| part.parse().unwrap_or(0))
                .collect()
        })
        .unwrap_or_default()
}

fn build_tide_catalog(json: &str) -> Result<TideCatalog, serde_json::Error> {
    let file: TideFieldsFile = serde_json::from_str(json)?;
    Ok(catalog_of(file))
}

impl StoredCatalog {
    /// The catalog this stores, as `fields.json` holds it.
    pub fn expand(self) -> TideFieldsFile {
        let text = |at: u32| self.strings[at as usize].clone();
        let fields = self
            .fields
            .iter()
            .map(|f| TideField {
                schema: text(f.schema),
                path: text(f.path),
                name: text(f.name),
                title: text(f.title),
                description: text(f.description),
                type_name: text(f.type_name),
                required: f.required,
                markdown: f.markdown,
                hidden: f.hidden,
                capture: text(f.capture),
                enum_values: f
                    .choices
                    .checked_sub(1)
                    .map_or_else(Choices::default, |at| Choices(Repr::Bundled(at))),
                enum_docs: f.enum_docs.iter().map(|&i| text(i)).collect(),
                // Stored apart ([`tide_field_vocab`]).
                vocab: Vec::new(),
                vocab_scoped: false,
                ref_kind: f.ref_kind.map(text),
                const_value: f.const_value.map(text),
                array: f.array,
                default_value: f.default_value.map(text),
                min_items: f.min_items,
                recommended: f.recommended,
                closed: f.closed,
                legacy: f
                    .legacy
                    .iter()
                    .map(|&(key, value)| (text(key), value.map(text)))
                    .collect(),
            })
            .collect();
        TideFieldsFile {
            opentide: self.opentide,
            schemas: self.schemas,
            fields,
        }
    }
}

/// The bundled catalog's lists of enum values, decoded when one is first read.
fn bundled_choices() -> &'static [Arc<[String]>] {
    static CHOICES: OnceLock<Vec<Arc<[String]>>> = OnceLock::new();
    CHOICES.get_or_init(|| {
        opentide_dataset::compiled_value::<Vec<Vec<String>>>(
            "tide-choices",
            opentide_dataset::blob!("tide-choices"),
        )
        .into_iter()
        .map(Arc::from)
        .collect()
    })
}

impl std::ops::Deref for Choices {
    type Target = [String];

    fn deref(&self) -> &[String] {
        match &self.0 {
            Repr::Own(list) => list,
            // The crate makes every place from the table's own ids; a place past it is no list.
            Repr::Bundled(at) => bundled_choices()
                .get(*at as usize)
                .map_or(&[][..], |list| &list[..]),
        }
    }
}

/// The bundled catalog, pre-parsed by `build.rs` (#1743): each string stored once, given back to
/// each field that has it here.
fn bundled_file() -> TideFieldsFile {
    opentide_dataset::compiled_value::<StoredCatalog>(
        "tide-fields",
        opentide_dataset::blob!("tide-fields"),
    )
    .expand()
}

fn catalog_of(file: TideFieldsFile) -> TideCatalog {
    let fields: &'static [TideField] = file.fields.leak();
    let mut by_path: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    let mut children: BTreeMap<&str, BTreeMap<&str, Vec<usize>>> = BTreeMap::new();
    for (i, field) in fields.iter().enumerate() {
        by_path
            .entry(&field.schema)
            .or_default()
            .insert(&field.path, i);
        let parent = field.path.rsplit_once('.').map_or("", |(parent, _)| parent);
        children
            .entry(&field.schema)
            .or_default()
            .entry(parent)
            .or_default()
            .push(i);
    }
    let mut newest: BTreeMap<&str, &str> = BTreeMap::new();
    for &schema in by_path.keys() {
        let Some((family, _)) = schema.split_once("::") else {
            continue;
        };
        let replace = newest
            .get(family)
            .is_none_or(|current| revision_key(schema) > revision_key(current));
        if replace {
            newest.insert(family, schema);
        }
    }
    TideCatalog {
        opentide: file.opentide,
        fields,
        schemas: file.schemas,
        by_path,
        children,
        newest,
    }
}

fn bundled_tide_catalog() -> &'static Arc<TideCatalog> {
    static CATALOG: OnceLock<Arc<TideCatalog>> = OnceLock::new();
    CATALOG.get_or_init(|| Arc::new(catalog_of(bundled_file())))
}

/// The workspace catalog a host installed ([`install_tide_fields`]).
static INSTALLED: RwLock<Option<Arc<TideCatalog>>> = RwLock::new(None);

/// The catalog a host set in place of the bundled one ([`set_default_tide_fields`]).
static DEFAULT: RwLock<Option<Arc<TideCatalog>>> = RwLock::new(None);

/// The catalog in `place`.
fn catalog_in(place: &RwLock<Option<Arc<TideCatalog>>>) -> Option<Arc<TideCatalog>> {
    place
        .read()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .clone()
}

/// Put `catalog` in `place`.
fn put_catalog(place: &RwLock<Option<Arc<TideCatalog>>>, catalog: Option<Arc<TideCatalog>>) {
    *place
        .write()
        .unwrap_or_else(|poisoned| poisoned.into_inner()) = catalog;
}

/// A workspace's catalog, kept built while this lives ([`installed_tide_fields`]).
#[derive(Clone)]
pub struct TideFieldsHold {
    catalog: Arc<TideCatalog>,
}

/// Two holds are equal when they hold one built catalog.
impl PartialEq for TideFieldsHold {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.catalog, &other.catalog)
    }
}

impl Eq for TideFieldsHold {}

/// The workspace catalog installed ([`install_tide_fields`]), kept built
/// until the hold drops: a host that installs one workspace's catalog and
/// then another's in turn holds both, and builds each once.
pub fn installed_tide_fields() -> Option<TideFieldsHold> {
    catalog_in(&INSTALLED).map(|catalog| TideFieldsHold { catalog })
}

thread_local! {
    /// The catalog this thread uses instead of the installed one
    /// ([`scope_tide_fields`]).
    static SCOPED_TIDE_CATALOG: std::cell::RefCell<Scoped> =
        const { std::cell::RefCell::new(Scoped::None) };
}

/// A thread's own field catalog ([`scope_tide_fields`]).
enum Scoped {
    /// None: the installed one, else the host's, else the bundled one.
    None,
    /// The host's or the bundled one, whatever is installed.
    Default,
    /// The workspace's own catalog, which wins over the thread's installed one, the host's
    /// and the bundled one.
    Workspace(Arc<TideCatalog>),
}

/// While it lives, the Tide field catalog of [`scope_tide_fields`] is the one
/// its thread uses; dropping it gives back what the thread used before.
#[must_use = "dropping it at once ends the scope at once"]
pub struct TideFieldsScope {
    previous: Scoped,
    /// Not `Send`: the scope belongs to its thread.
    _thread: std::marker::PhantomData<*const ()>,
}

impl Drop for TideFieldsScope {
    fn drop(&mut self) {
        let previous = std::mem::replace(&mut self.previous, Scoped::None);
        SCOPED_TIDE_CATALOG.with(|scoped| scoped.replace(previous));
    }
}

/// Use the catalog `json` describes (a workspace's `fields.json`, as for
/// [`install_tide_fields`]) on this thread only, whatever is installed,
/// until the returned scope drops (#1142): a run that reads a workspace's
/// catalog leaves the process's as it is. `None` uses the host's
/// ([`set_default_tide_fields`]) or the bundled one, as
/// `install_tide_fields(None)` makes them current.
///
/// # Errors
///
/// `json` is not a field catalog; nothing changes.
pub fn scope_tide_fields(json: Option<&str>) -> Result<TideFieldsScope, HighlightError> {
    let catalog = match json.map(built_tide_catalog).transpose()? {
        Some(catalog) => Scoped::Workspace(catalog),
        None => Scoped::Default,
    };
    let previous = SCOPED_TIDE_CATALOG.with(|scoped| scoped.replace(catalog));
    Ok(TideFieldsScope {
        previous,
        _thread: std::marker::PhantomData,
    })
}

/// `read` of the catalog in use, borrowed where it is kept: a lookup runs for
/// each key of a document, and sharing the ownership costs more than it does.
/// `read` looks nothing up itself (the lock is held).
fn with_tide_catalog<R>(read: impl FnOnce(&Arc<TideCatalog>) -> R) -> R {
    SCOPED_TIDE_CATALOG.with(|scoped| {
        let place = match &*scoped.borrow() {
            Scoped::Workspace(catalog) => return read(catalog),
            Scoped::Default => None,
            Scoped::None => Some(&INSTALLED),
        };
        for place in place.into_iter().chain([&DEFAULT]) {
            let catalog = place
                .read()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            if let Some(catalog) = &*catalog {
                return read(catalog);
            }
        }
        read(bundled_tide_catalog())
    })
}

/// The catalog in use.
fn tide_catalog() -> Arc<TideCatalog> {
    with_tide_catalog(Arc::clone)
}

fn text_hash(text: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    text.hash(&mut hasher);
    hasher.finish()
}

/// Replace the bundled Tide field catalog with a workspace one: a
/// `fields.json` in the shape of `data/catalogs/tide/generated/fields.json`, as
/// `opentide generate schemas` writes it to `.opentide/lsp/catalogs/generated/`.
/// `None` goes back to the bundled catalog. Process-wide: every thread sees it.
///
/// A catalog is built once per distinct text for as long as something uses it,
/// and is freed after ([`installed_tide_fields`] holds one).
pub fn install_tide_fields(json: Option<&str>) -> Result<(), HighlightError> {
    put_catalog(&INSTALLED, json.map(built_tide_catalog).transpose()?);
    Ok(())
}

/// The catalogs built from a text and still in use.
struct Built {
    /// Each by the hash of its text.
    alive: Vec<(u64, Weak<TideCatalog>)>,
    /// The one last asked for, kept: a host that enters the same catalog for
    /// one check after another ([`scope_tide_fields`]) does not build it for
    /// each.
    last: Option<Arc<TideCatalog>>,
}

/// The catalog built from `json`, built once per distinct text while it is in
/// use.
fn built_tide_catalog(json: &str) -> Result<Arc<TideCatalog>, HighlightError> {
    static BUILT: Mutex<Built> = Mutex::new(Built {
        alive: Vec::new(),
        last: None,
    });
    let hash = text_hash(json);
    let mut built = BUILT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let known = built
        .alive
        .iter()
        .find(|(seen, _)| *seen == hash)
        .and_then(|(_, catalog)| catalog.upgrade());
    let catalog = match known {
        Some(catalog) => catalog,
        None => {
            let catalog = build_tide_catalog(json).map_err(HighlightError::Catalog)?;
            if catalog.fields.is_empty() {
                return Err(HighlightError::EmptyCatalog);
            }
            let catalog = Arc::new(catalog);
            built.alive.retain(|(_, known)| known.strong_count() > 0);
            built.alive.push((hash, Arc::downgrade(&catalog)));
            catalog
        }
    };
    built.last = Some(Arc::clone(&catalog));
    Ok(catalog)
}

/// Use `json` instead of the bundled catalog whenever no workspace catalog is
/// installed ([`install_tide_fields`]): a host that generates the catalog
/// from its own models (opentide) is never behind the snapshot compiled in.
/// `None` goes back to the bundled catalog. Process-wide.
pub fn set_default_tide_fields(json: Option<&str>) -> Result<(), HighlightError> {
    put_catalog(&DEFAULT, json.map(built_tide_catalog).transpose()?);
    Ok(())
}

/// Whether the Tide field catalog in use is a workspace one
/// ([`install_tide_fields`], or this thread's [`scope_tide_fields`]) rather
/// than the bundled snapshot.
pub fn tide_catalog_is_workspace() -> bool {
    SCOPED_TIDE_CATALOG.with(|scoped| match &*scoped.borrow() {
        Scoped::Workspace(_) => true,
        Scoped::Default => false,
        Scoped::None => catalog_in(&INSTALLED).is_some(),
    })
}

pub fn tide_catalog_version() -> String {
    tide_catalog().opentide.clone()
}

pub fn load_tide_fields() -> Vec<TideFieldRef> {
    let catalog = tide_catalog();
    (0..catalog.fields.len())
        .filter_map(|index| TideCatalog::field(&catalog, index))
        .collect()
}

/// Field at `schema` and dotted YAML path. `schema` is the object's schema
/// id (`rule::1.0`), or a family (`rule`) for its newest revision.
pub fn tide_field_at(schema: &str, path: &str) -> Option<TideFieldRef> {
    with_tide_catalog(|catalog| TideCatalog::field(catalog, catalog.index_of(schema, path)?))
}

/// The bundled fields' vocabularies by schema and path: the references, and whether the values
/// carry their stage.
type BundledVocabs = BTreeMap<String, BTreeMap<String, (Vec<String>, bool)>>;

/// The vocabularies `field`'s values come from (the references it names, `att&ck::1.2`) and
/// whether its values carry their first stage: its own, as a catalog file gave them, or for a field
/// of the bundled catalog, which stores them apart, those of the bundled field at its schema and
/// path. Empty for a field that names none.
pub fn tide_field_vocab(field: &TideField) -> (&[String], bool) {
    if !field.vocab.is_empty() {
        return (&field.vocab, field.vocab_scoped);
    }
    static BUNDLED: OnceLock<BundledVocabs> = OnceLock::new();
    let bundled = BUNDLED.get_or_init(|| {
        let mut map = BundledVocabs::new();
        for vocab in opentide_dataset::compiled_value::<Vec<tide_model::StoredVocab>>(
            "tide-vocabs",
            opentide_dataset::blob!("tide-vocabs"),
        ) {
            map.entry(vocab.schema)
                .or_default()
                .insert(vocab.path, (vocab.references, vocab.scoped));
        }
        map
    });
    bundled
        .get(&field.schema)
        .and_then(|paths| paths.get(&field.path))
        .map_or((&[], false), |(references, scoped)| {
            (references.as_slice(), *scoped)
        })
}

/// Every field of `schema`'s revision (see [`tide_field_at`]), in catalog order.
pub fn tide_fields_of(schema: &str) -> Vec<TideFieldRef> {
    let catalog = tide_catalog();
    let Some(key) = catalog.resolve(schema) else {
        return Vec::new();
    };
    let mut indexes: Vec<usize> = catalog
        .by_path
        .get(key)
        .map(|paths| paths.values().copied().collect())
        .unwrap_or_default();
    indexes.sort_unstable();
    indexes
        .into_iter()
        .filter_map(|index| TideCatalog::field(&catalog, index))
        .collect()
}

/// The catalog revision `schema` resolves to (`rule::1.1` for `rule`), and
/// its document root: whether it forbids keys it does not define, and the
/// legacy keys it accepts. A catalog without a `schemas` map (an older
/// `opentide generate schemas`) gives an open root. `None` when no revision
/// of the family is in the catalog.
pub fn tide_schema_root(schema: &str) -> Option<(String, TideSchemaRoot)> {
    let catalog = tide_catalog();
    let (key, _) = catalog.by_path.get_key_value(catalog.resolve(schema)?)?;
    let root = catalog.schemas.get(key).cloned().unwrap_or_default();
    Some((key.clone(), root))
}

/// Direct children of `parent_path` (empty string = document root).
pub fn tide_children(schema: &str, parent_path: &str) -> Vec<TideFieldRef> {
    with_tide_catalog(|catalog| {
        catalog
            .resolve(schema)
            .and_then(|key| catalog.children.get(key)?.get(parent_path))
            .into_iter()
            .flatten()
            .filter_map(|index| TideCatalog::field(catalog, *index))
            .collect()
    })
}

fn static_capture(capture: Option<&str>) -> &'static str {
    match capture {
        Some("tide.keyword") => "tide.keyword",
        Some("tide.property") => "tide.property",
        Some("tide.schema") => "tide.schema",
        Some("property") => "property",
        _ => "property",
    }
}

/// HighlightSpec capture for a path inside a known object family.
pub fn tide_key_capture_at(schema: &str, path: &str) -> &'static str {
    static_capture(
        tide_field_at(schema, path)
            .as_ref()
            .map(|field| field.capture.as_str()),
    )
}

/// Name-only capture. Root keys win when the same name is also a nested property.
pub fn tide_key_capture(key: &str) -> &'static str {
    let catalog = tide_catalog();
    if catalog.fields.iter().any(|field| {
        field.name == key && !field.path.contains('.') && field.capture == "tide.keyword"
    }) {
        return "tide.keyword";
    }
    if catalog
        .fields
        .iter()
        .any(|field| field.name == key && field.capture == "tide.property")
    {
        return "tide.property";
    }
    if catalog
        .fields
        .iter()
        .any(|field| field.name == key && field.capture == "tide.keyword")
    {
        return "tide.keyword";
    }
    "property"
}

pub fn tide_field_is_markdown_at(schema: &str, path: &str) -> bool {
    tide_field_at(schema, path).is_some_and(|field| field.markdown)
}

pub fn tide_keys_for_capture(capture: &str) -> Vec<String> {
    let mut names = BTreeSet::new();
    for field in tide_catalog().fields {
        if field.capture == capture {
            names.insert(field.name.clone());
        }
    }
    names.into_iter().collect()
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HighlightToken {
    pub span: ByteSpan,
    pub range: Range,
    pub capture: String,
    pub token_type: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HighlightResult {
    pub language_id: String,
    pub tokens: Vec<HighlightToken>,
    pub legend: Vec<String>,
}

/// LSP semantic tokens (delta-encoded).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SemanticTokens {
    pub data: Vec<u32>,
    pub legend: Vec<String>,
}

/// Standard LSP / VS Code semantic token types. Capture names such as
/// `operator.pipe` are **not** styled by default themes, so encoding uses
/// this legend instead of `HighlightSpec.legend`.
pub const LSP_TOKEN_TYPES: &[&str] = &[
    "namespace",
    "type",
    "class",
    "enum",
    "interface",
    "struct",
    "typeParameter",
    "parameter",
    "variable",
    "property",
    "enumMember",
    "event",
    "function",
    "method",
    "macro",
    "keyword",
    "modifier",
    "comment",
    "string",
    "number",
    "regexp",
    "operator",
    "decorator",
];

#[expect(
    clippy::cast_possible_truncation,
    reason = "an index into LSP_TOKEN_TYPES, a few dozen"
)]
pub fn lsp_token_type_index(capture: &str) -> u32 {
    let name = match capture {
        "comment" => "comment",
        "keyword" | "tide.keyword" => "keyword",
        "operator" | "operator.pipe" => "operator",
        "function" | "function.builtin" => "function",
        "type" | "tide.schema" => "type",
        "variable" => "variable",
        "property" | "tide.property" => "property",
        "string" => "string",
        "number" | "tide.uuid" => "number",
        "boolean" | "constant" => "enumMember",
        "markdown.heading" => "type",
        "markdown.strong" => "keyword",
        "markdown.emphasis" => "variable",
        "markdown.code" => "regexp",
        "markdown.link" => "decorator",
        "markdown.quote" => "comment",
        "macro" => "macro",
        _ => "variable",
    };
    LSP_TOKEN_TYPES.iter().position(|n| *n == name).unwrap_or(8) as u32
}

/// Whether a capture gets a semantic token in the LSP encoding.
///
/// Punctuation (`punctuation*`, a Markdown list marker, the Tide YAML key
/// colon and list dash) and parse errors get none: the TextMate scope already
/// colours punctuation, and diagnostics mark errors. A semantic token of a
/// borrowed type (`operator`, `macro`) would repaint them in the keyword or
/// macro colour in many themes. LSP allows gaps between tokens.
pub fn lsp_capture_has_semantic_token(capture: &str) -> bool {
    !matches!(
        capture,
        "punctuation" | "punctuation.bracket" | "punctuation.delimiter" | "markdown.list" | "error"
    )
}

pub fn encode_semantic_tokens(tokens: &[HighlightToken]) -> Vec<u32> {
    encode_semantic_tokens_with(tokens, |_| true, |t| t.token_type)
}

/// Encode using the standard LSP legend so VS Code / Monaco actually color
/// pipes, builtins, Tide keys, and punctuation.
pub fn encode_lsp_semantic_tokens(tokens: &[HighlightToken]) -> Vec<u32> {
    encode_semantic_tokens_with(
        tokens,
        |t| lsp_capture_has_semantic_token(&t.capture),
        |t| lsp_token_type_index(&t.capture),
    )
}

/// The type the order proofs read, declared to Verus: a plain struct with public
/// fields (`ByteSpan`, `Position` and `Range` are declared by opentide-core).
/// Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExHighlightToken(HighlightToken);

#[verus_verify]
impl Encoder {
    /// Adds the token that starts at `line`, `character` and ends at
    /// `end_character`, of `token_type`. A token at or after the last one
    /// gets its exact deltas (no subtraction saturates), and every token a
    /// length of at least 1.
    #[verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).starts() == old(self).starts().push((line as int, character as int)),
            final(self).data().len() == old(self).data().len() + 5,
            final(self).data().take(old(self).data().len() as int) == old(self).data(),
            final(self).data()[old(self).data().len() as int + 2] >= 1,
            final(self).data()[old(self).data().len() as int + 3] == token_type,
            final(self).data()[old(self).data().len() as int + 4] == 0,
            ({
                let prev = (old(self).prev_line as int, old(self).prev_char as int);
                let n = old(self).data().len() as int;
                at_or_after((line as int, character as int), prev) ==> {
                    &&& final(self).data()[n] == line - prev.0
                    &&& final(self).data()[n + 1] == if line == prev.0 {
                        character - prev.1
                    } else {
                        character as int
                    }
                }
            }),
    )]
    pub(crate) fn push(&mut self, line: u32, character: u32, end_character: u32, token_type: u32) {
        proof_decl! { let ghost old_data = self.data@; }
        let delta_line = line.saturating_sub(self.prev_line);
        let delta_char = if delta_line == 0 {
            character.saturating_sub(self.prev_char)
        } else {
            character
        };
        let span = end_character.saturating_sub(character);
        let length = if span == 0 { 1 } else { span };
        self.data.push(delta_line);
        self.data.push(delta_char);
        self.data.push(length);
        self.data.push(token_type);
        self.data.push(0);
        proof! {
            let n = old_data.len() as int;
            let old_starts = self.starts@;
            let x = (line as int, character as int);
            self.starts@ = old_starts.push(x);
            assert(self.data@.take(n) =~= old_data);
            assert forall|i: int| 0 <= i < self.starts@.len() implies #[trigger] self.data@[5 * i
                + 2] >= 1 by {
                if i < old_starts.len() {
                    assert(self.data@[5 * i + 2] == old_data[5 * i + 2]);
                }
            }
            if sorted_starts(self.starts@) {
                assert(sorted_starts(old_starts)) by {
                    assert forall|i: int| 0 < i < old_starts.len() implies at_or_after(
                        #[trigger] old_starts[i],
                        old_starts[i - 1],
                    ) by {
                        assert(self.starts@[i] == old_starts[i]);
                        assert(self.starts@[i - 1] == old_starts[i - 1]);
                    }
                }
                if old_starts.len() > 0 {
                    assert(self.starts@[old_starts.len() as int] == x);
                    assert(at_or_after(x, old_starts.last()));
                }
                assert(self.data@.len() - 5 == n);
                assert(decode_starts(self.data@) =~= self.starts@);
            }
        }
        self.prev_line = line;
        self.prev_char = character;
    }

    /// The encoding.
    #[verus_spec(r =>
        requires
            self.inv(),
        ensures
            r@ == self.data(),
            r@.len() == 5 * self.starts().len(),
            sorted_starts(self.starts()) ==> decode_starts(r@) == self.starts(),
    )]
    pub(crate) fn finish(self) -> Vec<u32> {
        self.data
    }
}

/// Encodes the kept tokens, five `u32` each ([`Encoder::push`], proved). The
/// tokens must be sorted by position, as `tokens_at` leaves them
/// (`order_tokens`): the result decodes to the starts of the kept tokens
/// (`decode_starts`), a subsequence of the tokens' in their order.
#[verus_spec(r =>
    requires
        sorted_starts(tok_starts(tokens@)),
        forall|t: &HighlightToken| #[trigger] keep.requires((t,)),
        forall|t: &HighlightToken| #[trigger] token_type.requires((t,)),
    ensures
        exists|kept: Seq<int>|
            #[trigger] increasing_below(kept, tokens@.len() as int) && decode_starts(r@)
                == kept.map_values(|j: int| tok_start(tokens@[j])),
)]
fn encode_semantic_tokens_with<K, T>(tokens: &[HighlightToken], keep: K, token_type: T) -> Vec<u32>
where
    K: Fn(&HighlightToken) -> bool,
    T: Fn(&HighlightToken) -> u32,
{
    let capacity = if tokens.len() <= usize::MAX / 5 {
        tokens.len() * 5
    } else {
        usize::MAX
    };
    let mut encoder = Encoder::new(capacity);
    proof_decl! { let ghost mut kept: Seq<int> = Seq::empty(); }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= tokens@.len(),
            sorted_starts(tok_starts(tokens@)),
            forall|t: &HighlightToken| #[trigger] keep.requires((t,)),
            forall|t: &HighlightToken| #[trigger] token_type.requires((t,)),
            encoder.inv(),
            forall|a: int| 0 <= a < kept.len() ==> 0 <= #[trigger] kept[a] < i,
            forall|a: int, b: int| 0 <= a < b < kept.len() ==> kept[a] < kept[b],
            encoder.starts() == kept.map_values(|j: int| tok_start(tokens@[j])),
        decreases tokens.len() - i,
    ))]
    while i < tokens.len() {
        let token = &tokens[i];
        if keep(token) {
            let kind = token_type(token);
            encoder.push(
                token.range.start.line,
                token.range.start.character,
                token.range.end.character,
                kind,
            );
            proof! {
                kept = kept.push(i as int);
                assert(encoder.starts() =~= kept.map_values(|j: int| tok_start(tokens@[j])));
            }
        }
        i += 1;
    }
    proof! {
        let starts = encoder.starts();
        assert(increasing_below(kept, tokens@.len() as int));
        assert(sorted_starts(starts)) by {
            assert forall|a: int| 0 < a < starts.len() implies at_or_after(
                #[trigger] starts[a],
                starts[a - 1],
            ) by {
                lemma_sorted_pairwise(tok_starts(tokens@), kept[a - 1], kept[a]);
                assert(tok_starts(tokens@)[kept[a]] == tok_start(tokens@[kept[a]]));
                assert(tok_starts(tokens@)[kept[a - 1]] == tok_start(tokens@[kept[a - 1]]));
            }
        }
    }
    encoder.finish()
}

/// High-contrast HTML for `opentide-lsp highlight --html` and tests.
pub fn tokens_to_html(source: &str, tokens: &[HighlightToken]) -> String {
    let mut html = String::from(
        r#"<!doctype html><meta charset=utf-8>
<title>opentide highlight</title>
<style>
body{font:14px/1.5 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;background:#1e1e1e;color:#d4d4d4;padding:24px;margin:0}
pre{margin:0;white-space:pre-wrap}
.keyword{color:#c586c0;font-weight:700}
.function,.function-builtin{color:#dcdcaa;font-weight:600}
.string{color:#ce9178}
.number{color:#b5cea8}
.comment{color:#6a9955;font-style:italic}
.type{color:#4ec9b0;font-weight:700}
.property{color:#9cdcfe}
.operator{color:#d7ba7d;font-weight:600}
.operator-pipe{color:#ff79c6;font-weight:800}
.error{color:#f44747;text-decoration:underline}
.boolean,.constant{color:#569cd6;font-weight:600}
.punctuation,.punctuation-bracket,.punctuation-delimiter{color:#c8c8c8}
.tide-keyword{color:#c586c0;font-weight:700}
.tide-property{color:#9cdcfe}
.tide-uuid{color:#b5cea8}
.tide-schema{color:#4ec9b0}
.variable{color:#9cdcfe}
.markdown-heading{color:#4fc1ff;font-weight:800}
.markdown-emphasis{color:#d4d4d4;font-style:italic}
.markdown-strong{color:#dcdcaa;font-weight:800}
.markdown-code{color:#e6c07b;background:#2d2d2d}
.markdown-link{color:#4ec9b0;text-decoration:underline}
.markdown-list{color:#c586c0;font-weight:800}
.markdown-quote{color:#6a9955;font-style:italic}
.macro{color:#56b6c2;font-weight:700;font-style:italic}
</style><pre>"#,
    );
    let mut last = 0usize;
    let mut ordered = tokens.to_vec();
    ordered.sort_by_key(|t| (t.span.start, t.span.end));
    for t in &ordered {
        if t.span.start < last {
            continue;
        }
        let start = t.span.start.min(source.len());
        let end = t.span.end.min(source.len());
        // The engines' tokens start and end on char boundaries.
        html.push_str(&html_escape(cut(source, last, start)));
        let class = t.capture.replace('.', "-");
        html.push_str(&format!("<span class=\"{class}\">"));
        html.push_str(&html_escape(cut(source, start, end)));
        html.push_str("</span>");
        last = end;
    }
    html.push_str(&html_escape(cut(source, last, source.len())));
    html.push_str("</pre>");
    html
}

fn html_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

/// The highlight tokens of `spans` in `source`, sorted. Their ranges come
/// from the line table [`opentide_core::with_line_index`] installed for
/// `source`, when one is; otherwise from a [`LineIndex`] built here. An
/// engine that holds a [`LineIndex`] of `source` passes it to
/// [`tokens_in`] instead (ADR 0014 §1: one table per analysis).
///
/// # Errors
///
/// A span names a capture the spec does not know.
pub fn tokens_from_spans(
    spec: &HighlightSpec,
    source: &str,
    spans: &[(ByteSpan, &str)],
) -> Result<Vec<HighlightToken>, HighlightError> {
    let mut tokens = draft_tokens(spec, spans)?;
    if opentide_core::line_index_installed(source) {
        order_in_scope(source, &mut tokens);
    } else {
        order_at(&LineIndex::new(source), &mut tokens);
    }
    Ok(tokens)
}

/// [`tokens_from_spans`], with the ranges from `lines`, the caller's line
/// table of the text.
///
/// # Errors
///
/// A span names a capture the spec does not know.
pub fn tokens_in(
    spec: &HighlightSpec,
    lines: &LineIndex<'_>,
    spans: &[(ByteSpan, &str)],
) -> Result<Vec<HighlightToken>, HighlightError> {
    let mut tokens = draft_tokens(spec, spans)?;
    order_at(lines, &mut tokens);
    Ok(tokens)
}

/// The tokens of `spans`, in order, each with its capture and type and a
/// range yet to be placed ([`order_at`], [`order_in_scope`]).
fn draft_tokens(
    spec: &HighlightSpec,
    spans: &[(ByteSpan, &str)],
) -> Result<Vec<HighlightToken>, HighlightError> {
    let unplaced = Range::new(
        opentide_core::Position::new(0, 0),
        opentide_core::Position::new(0, 0),
    );
    let mut tokens = Vec::with_capacity(spans.len());
    for (span, capture) in spans {
        tokens.push(HighlightToken {
            span: *span,
            range: unplaced,
            capture: (*capture).to_string(),
            token_type: spec.token_index(capture)?,
        });
    }
    Ok(tokens)
}

/// Puts each token's range at its span's start and end in the text of
/// `lines` ([`LineIndex::range`]), leaving every span: for a text within the
/// 4 GiB bound each start is then `placed`.
#[verus_spec(
    ensures
        final(tokens)@.len() == old(tokens)@.len(),
        forall|i: int|
            0 <= i < old(tokens)@.len() ==> (#[trigger] final(tokens)@[i]).span == old(tokens)@[i].span,
        opentide_spec::text_within_bound(opentide_spec::utf8_len(lines.text())) ==> all_placed(
            lines.text(),
            final(tokens)@,
        ),
)]
fn place_at(lines: &LineIndex<'_>, tokens: &mut [HighlightToken]) {
    let n = tokens.len();
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == tokens@.len(),
            n == old(tokens)@.len(),
            i <= n,
            forall|k: int| 0 <= k < n ==> (#[trigger] tokens@[k]).span == old(tokens)@[k].span,
            opentide_spec::text_within_bound(opentide_spec::utf8_len(lines.text())) ==> forall|k: int|
                0 <= k < i ==> placed(lines.text(), #[trigger] tokens@[k]),
        decreases n - i,
    ))]
    while i < n {
        let span = tokens[i].span;
        let range = lines.range(span);
        proof_decl! { let ghost before = tokens@; }
        tokens[i].range = range;
        proof! {
            assert(tokens@[i as int].span == before[i as int].span);
            assert forall|k: int| 0 <= k < n implies (#[trigger] tokens@[k]).span == old(tokens)@[k].span by {
                if k != i as int {
                    assert(tokens@[k] == before[k]);
                }
            }
        }
        i += 1;
    }
}

/// [`place_at`] with the ranges [`opentide_core::span_to_range`] gives
/// `source`.
#[verus_spec(
    ensures
        final(tokens)@.len() == old(tokens)@.len(),
        forall|i: int|
            0 <= i < old(tokens)@.len() ==> (#[trigger] final(tokens)@[i]).span == old(tokens)@[i].span,
        opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) ==> all_placed(
            source@,
            final(tokens)@,
        ),
)]
fn place_in_scope(source: &str, tokens: &mut [HighlightToken]) {
    let n = tokens.len();
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == tokens@.len(),
            n == old(tokens)@.len(),
            i <= n,
            forall|k: int| 0 <= k < n ==> (#[trigger] tokens@[k]).span == old(tokens)@[k].span,
            opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) ==> forall|k: int|
                0 <= k < i ==> placed(source@, #[trigger] tokens@[k]),
        decreases n - i,
    ))]
    while i < n {
        let span = tokens[i].span;
        let range = opentide_core::span_to_range(source, span);
        proof_decl! { let ghost before = tokens@; }
        tokens[i].range = range;
        proof! {
            assert(tokens@[i as int].span == before[i as int].span);
            assert forall|k: int| 0 <= k < n implies (#[trigger] tokens@[k]).span == old(tokens)@[k].span by {
                if k != i as int {
                    assert(tokens@[k] == before[k]);
                }
            }
        }
        i += 1;
    }
}

/// Places the tokens' ranges from `lines` and orders them by [`order_tokens`]:
/// for a text within the 4 GiB bound, sorted by position as
/// `encode_semantic_tokens_with` requires. `placed` is derived here, from
/// `LineIndex::range`'s contract, not held by a test.
#[verus_spec(
    ensures
        opentide_spec::text_within_bound(opentide_spec::utf8_len(lines.text())) ==> sorted_starts(
            tok_starts(final(tokens)@),
        ),
)]
fn order_at(lines: &LineIndex<'_>, tokens: &mut Vec<HighlightToken>) {
    place_at(lines, tokens.as_mut_slice());
    proof_decl! { let ghost before = tokens@; }
    order_tokens(tokens);
    proof! {
        if opentide_spec::text_within_bound(opentide_spec::utf8_len(lines.text())) {
            assert(all_placed(lines.text(), before));
        }
    }
}

/// [`order_at`] with the ranges [`opentide_core::span_to_range`] gives `source`.
#[verus_spec(
    ensures
        opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) ==> sorted_starts(
            tok_starts(final(tokens)@),
        ),
)]
fn order_in_scope(source: &str, tokens: &mut Vec<HighlightToken>) {
    place_in_scope(source, tokens.as_mut_slice());
    proof_decl! { let ghost before = tokens@; }
    order_tokens(tokens);
    proof! {
        if opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) {
            assert(all_placed(source@, before));
        }
    }
}

/// The LSP encoding of semantic tokens, one token at a time, in the order
/// a client reads them.
#[verus_verify]
pub(crate) struct Encoder {
    data: Vec<u32>,
    prev_line: u32,
    prev_char: u32,
    /// The start of each token pushed.
    #[cfg(verus_keep_ghost_body)]
    starts: Ghost<Seq<(int, int)>>,
}

#[verus_verify]
impl Encoder {
    /// No token yet, with room for `capacity` `u32`.
    #[verus_spec(r => ensures r.inv(), r.starts() == Seq::<(int, int)>::empty())]
    pub(crate) fn new(capacity: usize) -> Self {
        proof_with! { starts: Ghost(Seq::empty()) }
        Self {
            data: Vec::with_capacity(capacity),
            prev_line: 0,
            prev_char: 0,
        }
    }
}

/// [`order_tokens`]' sort key: byte start, then token type.
#[verus_spec(k => ensures k == sort_key(t.span.start, t.token_type))]
fn token_key(t: &HighlightToken) -> u128 {
    (t.span.start as u128) * 4_294_967_296 + u128::from(t.token_type)
}

/// Sorts `tokens` by byte start, then token type (std's stable `sort_by_key`,
/// as `tokens_with` always did). The result is sorted by byte start and, in
/// any text the tokens are `placed` in, by position (`sorted_starts`): what
/// [`encode_semantic_tokens_with`] requires for a client to read every start
/// back.
#[verus_spec(
    ensures
        final(tokens)@.to_multiset() == old(tokens)@.to_multiset(),
        forall|i: int, j: int|
            0 <= i < j < final(tokens)@.len() ==> (#[trigger] final(tokens)@[i]).span.start <= (
            #[trigger] final(tokens)@[j]).span.start,
        forall|text: Seq<char>| #[trigger]
            all_placed(text, old(tokens)@) ==> sorted_starts(tok_starts(final(tokens)@)),
)]
fn order_tokens(tokens: &mut Vec<HighlightToken>) {
    proof! {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        broadcast use vstd::seq_lib::to_multiset_contains;
    }
    proof_decl! { let ghost before = tokens@; }
    tokens.as_mut_slice().sort_by_key(token_key);
    proof! {
        assert forall|i: int, j: int| 0 <= i < j < tokens@.len() implies (
        #[trigger] tokens@[i]).span.start <= (#[trigger] tokens@[j]).span.start by {
            let (x, y) = (tokens@[i], tokens@[j]);
            assert(token_key.ensures((&x,), sort_key(x.span.start, x.token_type)));
            assert(token_key.ensures((&y,), sort_key(y.span.start, y.token_type)));
            assert(vstd::std_specs::slice::key_le(token_key, x, y));
            lemma_key_order(x.span.start, x.token_type, y.span.start, y.token_type);
        }
        assert forall|text: Seq<char>| #[trigger] all_placed(text, before) implies sorted_starts(
            tok_starts(tokens@),
        ) by {
            assert forall|i: int| 0 < i < tokens@.len() implies at_or_after(
                #[trigger] tok_starts(tokens@)[i],
                tok_starts(tokens@)[i - 1],
            ) by {
                lemma_still_there(before, tokens@, i);
                lemma_still_there(before, tokens@, i - 1);
                lemma_offset_order_is_position_order(text, tokens@[i - 1], tokens@[i]);
            }
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The starts a client reads back from LSP semantic-token `data`, five `u32`
/// per token (delta line, delta start, length, type, modifiers): a token on
/// the line of the token before it starts `delta start` columns after it;
/// on a later line, at column `delta start`. The first is relative to
/// line 0, column 0.
pub open spec fn decode_starts(data: Seq<u32>) -> Seq<(int, int)>
    decreases data.len(),
{
    if data.len() < 5 {
        Seq::empty()
    } else {
        let n = data.len() - 5;
        let before = decode_starts(data.take(n));
        let prev = if before.len() == 0 {
            (0int, 0int)
        } else {
            before.last()
        };
        let delta_line = data[n] as int;
        let delta_char = data[n + 1] as int;
        before.push(
            (
                prev.0 + delta_line,
                if delta_line == 0 {
                    prev.1 + delta_char
                } else {
                    delta_char
                },
            ),
        )
    }
}

/// Whether `a` is at or after `b`: a later line, or the same line and a
/// column at or after.
pub open spec fn at_or_after(a: (int, int), b: (int, int)) -> bool {
    a.0 > b.0 || (a.0 == b.0 && a.1 >= b.1)
}

/// Whether `starts` are sorted: each at or after the one before.
pub open spec fn sorted_starts(starts: Seq<(int, int)>) -> bool {
    forall|i: int| 0 < i < starts.len() ==> at_or_after(#[trigger] starts[i], starts[i - 1])
}

impl Encoder {
    /// The starts of the tokens pushed, in order.
    pub closed spec fn starts(&self) -> Seq<(int, int)> {
        self.starts@
    }

    /// The encoding so far.
    pub closed spec fn data(&self) -> Seq<u32> {
        self.data@
    }

    /// Five `u32` per token, each length at least 1, and the starts read
    /// back whenever they were pushed in order.
    pub closed spec fn inv(&self) -> bool {
        let starts = self.starts@;
        &&& self.data@.len() == 5 * starts.len()
        &&& forall|i: int| 0 <= i < starts.len() ==> #[trigger] self.data@[5 * i + 2] >= 1
        &&& (self.prev_line as int, self.prev_char as int) == if starts.len() == 0 {
            (0int, 0int)
        } else {
            starts.last()
        }
        &&& sorted_starts(starts) ==> decode_starts(self.data@) == starts
    }
}

/// The starts of `tokens`, in order.
pub open spec fn tok_starts(tokens: Seq<HighlightToken>) -> Seq<(int, int)> {
    tokens.map_values(|t: HighlightToken| tok_start(t))
}

/// The position of a token's start, as the encoder reads it.
pub open spec fn tok_start(t: HighlightToken) -> (int, int) {
    (t.range.start.line as int, t.range.start.character as int)
}

/// Whether `t`'s start is the position of its byte offset in the text `text`:
/// [`opentide_spec::pos_after`] the chars that end at or before the offset
/// ([`opentide_spec::chars_within`]), which is what `opentide_core`'s proved
/// converter computes (`scan_position`, `LineTable::position_of`): UTF-16
/// columns, `\r\n` one break.
pub open spec fn placed(text: Seq<char>, t: HighlightToken) -> bool {
    (t.range.start.line as nat, t.range.start.character as nat) == opentide_spec::pos_after(
        text,
        opentide_spec::chars_within(text, t.span.start as nat) as int,
    )
}

/// A permutation's element was in the sequence it permutes.
proof fn lemma_still_there(before: Seq<HighlightToken>, after: Seq<HighlightToken>, i: int)
    requires
        before.to_multiset() == after.to_multiset(),
        0 <= i < after.len(),
    ensures
        before.contains(after[i]),
{
    assert(after.contains(after[i]));
    vstd::seq_lib::to_multiset_contains(after, after[i]);
    vstd::seq_lib::to_multiset_contains(before, after[i]);
    assert(before.to_multiset().count(after[i]) == after.to_multiset().count(after[i]));
}

/// The sort key: the byte start, then the token type, as the one integer
/// `start * 2^32 + token_type` (the pair's order, `token_type` being a `u32`).
pub open spec fn sort_key(start: usize, token_type: u32) -> u128 {
    (start as u128 * 4294967296 + token_type as u128) as u128
}

/// The key's order is the pair's: a key at most another's has a start at most
/// the other's.
proof fn lemma_key_order(a: usize, ta: u32, b: usize, tb: u32)
    requires
        sort_key(a, ta) <= sort_key(b, tb),
    ensures
        a <= b,
{
    assert(a <= b) by (nonlinear_arith)
        requires
            a as u128 * 4294967296 + ta as u128 <= b as u128 * 4294967296 + tb as u128,
            ta as u128 <= 4294967295,
            tb as u128 <= 4294967295,
    ;
}

/// Whether every token of `tokens` is `placed` in `text`.
pub open spec fn all_placed(text: Seq<char>, tokens: Seq<HighlightToken>) -> bool {
    forall|i: int| 0 <= i < tokens.len() ==> placed(text, #[trigger] tokens[i])
}

/// Byte offset order is position order: a token that starts no later (in
/// bytes) than another starts at or before it (in line and UTF-16 column),
/// because `chars_within` and `pos_after` never move back
/// (`opentide_spec::lemma_position_monotone`).
proof fn lemma_offset_order_is_position_order(text: Seq<char>, a: HighlightToken, b: HighlightToken)
    requires
        placed(text, a),
        placed(text, b),
        a.span.start <= b.span.start,
    ensures
        at_or_after(tok_start(b), tok_start(a)),
{
    opentide_spec::lemma_position_monotone(text, a.span.start as nat, b.span.start as nat);
}

/// `kept` are indices below `n`, strictly increasing: a subsequence's picks.
pub open spec fn increasing_below(kept: Seq<int>, n: int) -> bool {
    &&& forall|a: int| 0 <= a < kept.len() ==> 0 <= #[trigger] kept[a] < n
    &&& forall|a: int, b: int| 0 <= a < b < kept.len() ==> #[trigger] kept[a] < #[trigger] kept[b]
}

/// Sorted starts are pairwise in order.
proof fn lemma_sorted_pairwise(starts: Seq<(int, int)>, i: int, j: int)
    requires
        sorted_starts(starts),
        0 <= i <= j < starts.len(),
    ensures
        at_or_after(starts[j], starts[i]),
    decreases j - i,
{
    if i < j {
        lemma_sorted_pairwise(starts, i, j - 1);
    }
}

} // verus!

/// The TextMate `scopeName` of `language`'s generated grammar (#195).
///
/// ES|QL is `source.opentide.esql`: `source.esql` is the scope of Elastic's own
/// ES|QL extension, which registers the same `esql` language id, and two
/// grammars with one scope replace each other. The other grammars keep
/// `source.<id>`: no known extension owns those scopes (`docs/engine/EDITORS.md`).
/// CQL is `source.opentide.cql` for the same reason: Cassandra's CQL
/// extensions own `source.cql`.
/// YARA is `source.opentide.yara`: the YARA extensions own `source.yara`.
/// YARA-L is `source.yaral` (yara-l-1.0): Google's own grammar is
/// `source.yara-l`, so both can be installed.
/// This is not a HighlightSpec capture, so the rename does not bump
/// `highlights/spec.toml`.
pub fn tm_scope_name(language: LanguageId) -> String {
    match language {
        LanguageId::Esql => "source.opentide.esql".to_string(),
        LanguageId::Cql => "source.opentide.cql".to_string(),
        LanguageId::Yara => "source.opentide.yara".to_string(),
        other => format!("source.{}", other.as_str()),
    }
}

/// Where a token may start in a TextMate pattern: at the line start or after
/// a blank or an opening or separating character.
macro_rules! token_start {
    () => {
        r"(?:^|(?<=[\s|(\[{,;]))"
    };
}

/// A KQL string on one line in the TextMate grammar: `"..."`, `'...'`,
/// `@"..."` and `@'...'`, each with an optional obfuscating `h` or `H` that
/// starts a name, as the lexer reads it (`ah"b"` and `$h"b"` are a name
/// and a string).
const KQL_STRING_MATCH: &str = r#"(?:(?<![A-Za-z0-9_$])[hH])?(?:@"(?:[^"]|"")*"|@'(?:[^']|'')*'|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*')"#;

/// A KQL number in the TextMate grammar: hexadecimal (`0x1F`, `0X1f`, `0x`)
/// or decimal, with an exponent (`1.5e3`). Timespans (`5m`) stay plain.
const KQL_NUMBER_MATCH: &str = r"\b(?:0[xX][0-9A-Fa-f]*|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)\b";

/// Generate TextMate / Monaco / Helix maps from the frozen spec.
///
/// The keywords and punctuation come from the language's `KEYWORDS` table
/// ([`keywords`]); Tide YAML and the configuration have none.
pub fn generate_tm_language(language: LanguageId, spec: &HighlightSpec) -> serde_json::Value {
    generate_tm_language_from(language, spec, keywords::language_pairs(language))
}

/// [`generate_tm_language`] over explicit `(token, capture name)` pairs.
fn generate_tm_language_from(
    language: LanguageId,
    spec: &HighlightSpec,
    pairs: Vec<(String, String)>,
) -> serde_json::Value {
    let mut patterns: Vec<serde_json::Value> = Vec::new();
    patterns.extend(tm_comment_patterns(language, spec));
    if language == LanguageId::Spl
        && let Some(maps) = spec.captures.get("macro")
    {
        patterns.push(serde_json::json!({
            "name": maps.tm,
            "match": "`[A-Za-z_][A-Za-z0-9_]*(?:\\([^)`]*\\))?`",
            "comment": "capture:macro",
        }));
    }
    // Tide YAML's rules come before the string and number rules (the leftmost
    // match wins, then the first), and its scopes are each construct's,
    // generated from the semantic-token mapping (`tide_grammar`).
    if language == LanguageId::TideYaml {
        patterns.extend(tide_grammar::structure_rules(spec));
        for (capture, regex) in [
            ("tide.uuid", opentide_core::ids::PATTERN),
            ("tide.schema", "\\b[A-Za-z][A-Za-z0-9_]*::[0-9.]+"),
            ("boolean", "(?<![A-Za-z0-9_])(?:true|false)(?![A-Za-z0-9_])"),
        ] {
            if let Some(scope) = tide_grammar::construct_scope(capture) {
                patterns.push(serde_json::json!({
                    "name": scope,
                    "match": regex,
                    "comment": format!("capture:{capture}"),
                }));
            }
        }
    }
    patterns.extend(tm_literal_patterns(language, spec));
    patterns.extend(tm_extras::before_keywords(language, spec));
    let extras_pairs = pairs.clone();
    patterns.extend(tm_keyword_patterns(pairs, spec));
    patterns.extend(tm_extras::after_keywords(language, spec, &extras_pairs));
    if language == LanguageId::TideYaml {
        // First, so a query block is the embedded language, not YAML.
        patterns.insert(0, tide_embedded_queries(spec));
    }
    serde_json::json!({
        "scopeName": tm_scope_name(language),
        "name": format!("opentide {}", language),
        "patterns": patterns,
        "opentideHighlightSpec": spec.version,
    })
}

/// The comment rules of a language's TextMate grammar.
fn tm_comment_patterns(language: LanguageId, spec: &HighlightSpec) -> Vec<serde_json::Value> {
    let mut patterns: Vec<serde_json::Value> = Vec::new();
    let comment_tm = spec
        .captures
        .get("comment")
        .map(|m| m.tm.as_str())
        .unwrap_or("comment");
    let comment_match = match language {
        LanguageId::TideYaml => Some("(?m)^\\s*#.*$"),
        LanguageId::Kql => Some("//.*$|/\\*[\\s\\S]*?\\*/"),
        // A block comment starts only where a token may: `\/*` in a regular
        // expression literal is no comment.
        LanguageId::Esql | LanguageId::Eql | LanguageId::Yara | LanguageId::Yaral => {
            Some(concat!("//.*$|", token_start!(), "/\\*[\\s\\S]*?\\*/"))
        }
        LanguageId::Spl => Some("```[^`]*```"),
        // A CQL comment starts only where a token may: `https://x` is one
        // pattern and `docker/* foo=1` is a value and a pair (the engine's
        // lexer reads `/*` as a comment only when it is terminated).
        LanguageId::Cql => Some(concat!(token_start!(), "(?://.*$|/\\*[\\s\\S]*?\\*/)")),
        // S1QL's comment is `//` to the end of the line; it has no block comment.
        LanguageId::S1ql => Some("//.*$"),
        // Kibana KQL, Lucene, Falco conditions, the Exabeam Query Language
        // and the Datadog search syntax have no comment syntax.
        LanguageId::Kuery
        | LanguageId::Lucene
        | LanguageId::Falco
        | LanguageId::Exabeam
        | LanguageId::Datadog => None,
        LanguageId::Config => Some("(?m)^\\s*#.*$"),
        // YAML's comment: a `#` that starts a line or follows a space (`a#b` is a plain scalar).
        LanguageId::Sigma => Some("(?<![^\\s])#.*$"),
        // `LanguageId` is non-exhaustive: a language added later gets no
        // comment pattern until it is given one here.
        _ => None,
    };
    if let Some(comment_match) = comment_match {
        patterns.push(serde_json::json!({
            "name": comment_tm,
            "match": comment_match,
            "comment": "capture:comment",
        }));
    }
    // A block comment that goes on past its line: the match rule above takes
    // only one that ends on the line it starts. Not KQL (no block comments)
    // and not CQL (`docker/* foo=1` opens none, and a grammar cannot tell a
    // terminated comment from the rest), and only where a token may start.
    if matches!(
        language,
        LanguageId::Esql | LanguageId::Eql | LanguageId::Yara | LanguageId::Yaral
    ) {
        patterns.push(serde_json::json!({
            "name": comment_tm,
            "begin": concat!(token_start!(), "/\\*"),
            "end": "\\*/",
            "comment": "capture:comment",
        }));
    }
    patterns
}

/// The string and number rules of a language's TextMate grammar.
fn tm_literal_patterns(language: LanguageId, spec: &HighlightSpec) -> Vec<serde_json::Value> {
    let mut patterns: Vec<serde_json::Value> = Vec::new();
    let string_tm = spec
        .captures
        .get("string")
        .map(|m| m.tm.as_str())
        .unwrap_or("string");
    let number_tm = spec
        .captures
        .get("number")
        .map(|m| m.tm.as_str())
        .unwrap_or("constant.numeric");
    // A quoted value of a rule also has the value scope, innermost.
    let string_scope;
    let string_tm = if language == LanguageId::TideYaml {
        string_scope = tide_grammar::quoted_value_scope(string_tm);
        string_scope.as_str()
    } else {
        string_tm
    };
    if language == LanguageId::Kql {
        // KQL's literals as its lexer reads them: any string may be
        // obfuscated (`h` or `H` right before it), the multi-line ```` ``` ````
        // and `~~~` strings span lines, `@"..."` doubles its quote, and an
        // integer may be hexadecimal (`0x1F`, a bare `0x`).
        for fence in ["```", "~~~"] {
            patterns.push(serde_json::json!({
                "name": string_tm,
                "begin": format!("(?:(?<![A-Za-z0-9_$])[hH])?{fence}"),
                "end": fence,
                "comment": "capture:string",
            }));
        }
        patterns.push(serde_json::json!({
            "name": string_tm,
            "match": KQL_STRING_MATCH,
            "comment": "capture:string",
        }));
        patterns.push(serde_json::json!({
            "name": number_tm,
            "match": KQL_NUMBER_MATCH,
            "comment": "capture:number",
        }));
    } else {
        // Datadog's search syntax quotes with `"` only: `'` is a term's character.
        let string_match = if language == LanguageId::Datadog {
            "\"(\\\\.|[^\"\\\\])*\"?"
        } else {
            "\"(\\\\.|[^\"\\\\])*\"|'(\\\\.|[^'\\\\])*'"
        };
        patterns.push(serde_json::json!({
            "name": string_tm,
            "match": string_match,
            "comment": "capture:string",
        }));
        patterns.push(serde_json::json!({
            "name": number_tm,
            "match": "\\b[0-9]+(\\.[0-9]+)?\\b",
            "comment": "capture:number",
        }));
    }
    patterns
}

/// The keyword and punctuation rules, one set per capture.
fn tm_keyword_patterns(
    pairs: Vec<(String, String)>,
    spec: &HighlightSpec,
) -> Vec<serde_json::Value> {
    let mut patterns: Vec<serde_json::Value> = Vec::new();
    for (capture, tokens) in &keywords::by_capture(pairs) {
        let Some(maps) = spec.captures.get(capture) else {
            continue;
        };
        let mut words = Vec::new();
        let mut punct = Vec::new();
        for token in tokens {
            if token
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
            {
                words.push(regex::escape(token));
            } else {
                punct.push(regex::escape(token));
            }
        }
        if !words.is_empty() {
            patterns.push(serde_json::json!({
                "name": maps.tm,
                "match": format!("(?i)(?<![A-Za-z0-9_])(?:{})(?![A-Za-z0-9_])", words.join("|")),
                "comment": format!("capture:{capture}"),
            }));
        }
        for p in punct {
            patterns.push(serde_json::json!({
                "name": maps.tm,
                "match": p,
                "comment": format!("capture:{capture}"),
            }));
        }
    }
    patterns
}

/// The query fields whose path alone fixes their language, as
/// `docs/engine/ARCHITECTURE.md`'s injection table lists them: each platform block
/// under `configurations`, its query keys, and the language. Elastic is not
/// here: its language follows the block's `type` and `language` keys, which
/// [`ELASTIC_QUERY_LANGUAGES`] reads in order (#1809). The queries inside list items
/// are [`EMBEDDED_LIST_QUERIES`].
pub const EMBEDDED_QUERIES: &[(&[&str], &[&str], LanguageId)] = &[
    (
        &["sentinel", "microsoft_defender"],
        &["query"],
        LanguageId::Kql,
    ),
    (&["splunk"], &["query", "search"], LanguageId::Spl),
    (
        &["carbon_black_cloud", "graylog"],
        &["query"],
        LanguageId::Lucene,
    ),
    // The rule's condition; a macro's (`macros[].condition`) is a level
    // deeper and is left to semantic tokens.
    (&["sysdig"], &["condition"], LanguageId::Falco),
    (&["crowdstrike"], &["query"], LanguageId::Cql),
    // The section texts of a Google SecOps block; `match` and `options` are
    // YAML.
    (
        &["google_secops"],
        &["setup", "events", "outcome", "condition", "export"],
        LanguageId::Yaral,
    ),
];

/// The queries inside the items of a list under a platform block, as
/// `(platforms, list key, query key, language)`: Exabeam's `sequences[].query` and
/// Datadog's `queries[].query` (#1919). A list item has no fixed key path, so the
/// grammar reads the list's key and the items' dashes instead; one mechanism serves
/// every row. Datadog's `queries[]` hold one query each; an item's other keys
/// (`name`, `group_by`) stay YAML.
pub const EMBEDDED_LIST_QUERIES: &[(&[&str], &str, &str, LanguageId)] = &[
    (&["exabeam"], "sequences", "query", LanguageId::Exabeam),
    (&["datadog"], "queries", "query", LanguageId::Datadog),
    // A STAR rule's two S1QL bodies: `condition.single_event.query` (a mapping's key)
    // and `condition.correlation.sub_queries[].query`. The "list" is read as a regular
    // expression, so one row holds both; a hunt's PowerQuery is not under `configurations`
    // and stays YAML in this grammar (#1562), as every hunt's query does.
    (
        &["sentinel_one"],
        "single_event|sub_queries",
        "query",
        LanguageId::S1ql,
    ),
];

/// The embedded region a query of `language` gets: `meta.embedded.block.<id>`.
pub fn embedded_scope(language: LanguageId) -> String {
    format!("meta.embedded.block.{}", language.as_str())
}

/// The top-level `configurations` block, with each fixed-language query in
/// it as an embedded region of its language's grammar (#171): a block scalar
/// (`query: |`) until the indentation returns, or a value on the key's line.
fn tide_embedded_queries(spec: &HighlightSpec) -> serde_json::Value {
    let key = spec
        .captures
        .get("tide.property")
        .map(|m| m.tm.clone())
        .unwrap_or_else(|| "entity.name.tag.yaml".to_string());
    let comment = spec
        .captures
        .get("comment")
        .map_or("comment", |m| m.tm.as_str())
        .to_string();
    // A line that is neither more indented than the key nor blank ends it.
    let until_dedent = "^(?!\\1\\s+\\S|\\s*$)";
    let platforms: Vec<serde_json::Value> = EMBEDDED_QUERIES
        .iter()
        .map(|(platforms, keys, language)| {
            let keys = keys.join("|");
            serde_json::json!({
                "comment": format!("configurations.{{{}}}: {} queries (#171)", platforms.join(","), language.as_str()),
                "begin": format!("^(\\s+)({})(\\s*)(:)\\s*(?:#.*)?$", platforms.join("|")),
                "beginCaptures": { "2": { "name": key }, "4": { "name": tide_grammar::KEY_VALUE_SCOPE } },
                "end": until_dedent,
                "patterns": query_patterns(&key, &comment, &keys, *language, until_dedent),
            })
        })
        .collect();
    let mut patterns = platforms;
    patterns.push(tide_elastic_queries(spec));
    patterns.extend(
        EMBEDDED_LIST_QUERIES
            .iter()
            .map(|(platforms, list, query, language)| {
                tide_list_item_queries(platforms, list, query, *language, &key, &comment)
            }),
    );
    patterns.push(serde_json::json!({ "include": "$self" }));
    serde_json::json!({
        "comment": "configurations: the queries whose path fixes their language are embedded regions (#171); Elastic's follows its type and language (#1809)",
        "begin": "^(configurations)(\\s*)(:)\\s*(?:#.*)?$",
        "beginCaptures": { "1": { "name": key }, "3": { "name": tide_grammar::KEY_VALUE_SCOPE } },
        "end": "^(?=\\S)",
        "patterns": patterns,
    })
}

/// The rules that read the query under `keys` as `language`: a block scalar
/// until the indentation returns, an inline value (its quotes YAML's, its
/// text the language's, a trailing ` # comment` YAML's), then the rest of the
/// Tide grammar.
fn query_patterns(
    key: &str,
    comment: &str,
    keys: &str,
    language: LanguageId,
    until_dedent: &str,
) -> Vec<serde_json::Value> {
    let scope = embedded_scope(language);
    let include = tm_scope_name(language);
    vec![
        serde_json::json!({
            "begin": format!("^(\\s+)({keys})(\\s*)(:)\\s*[|>][-+0-9]*\\s*(?:#.*)?$"),
            "beginCaptures": { "2": { "name": key }, "4": { "name": tide_grammar::KEY_VALUE_SCOPE } },
            "end": until_dedent,
            "contentName": scope,
            "patterns": [{ "include": include }],
        }),
        serde_json::json!({
            "match": format!(
                "^(\\s+)({keys})(\\s*)(:)\\s+(?![|>])(?:(['\"])(.*)(\\5)|(.+?))(?=[ \\t]+#|[ \\t]*$)"
            ),
            "captures": {
                "2": { "name": key },
                "4": { "name": tide_grammar::KEY_VALUE_SCOPE },
                "5": { "name": "string.quoted.yaml punctuation.definition.string.begin.yaml" },
                "6": { "name": scope, "patterns": [{ "include": include }] },
                "7": { "name": "string.quoted.yaml punctuation.definition.string.end.yaml" },
                "8": { "name": scope, "patterns": [{ "include": include }] },
            },
        }),
        // The ` # note` after an inline query (the line-start comment rule
        // of the Tide grammar does not see it).
        serde_json::json!({
            "name": comment,
            "match": "(?<=[ \\t])#.*$",
            "comment": "capture:comment",
        }),
        serde_json::json!({ "include": "$self" }),
    ]
}

/// The Elastic block keys that select the language of its `query`, with the
/// values that select it (`elastic_query_language` in opentide-analysis): a
/// `type` of `esql` or `eql`, and `language: kuery|lucene`. The event query
/// types (`query`, `threshold`, `new_terms`, `threat_match`) read Kibana KQL
/// until a `language` says otherwise (any other `language` there selects
/// none, as in the server). Invalid input the grammar cannot see: a `language`
/// written above an `esql`/`eql` `type` wins over it, and a `language` with
/// no `type` embeds, where the server analyses nothing. The selectors are
/// matched at any indentation (a child rule cannot refer to its parent's), so
/// a nested `type: esql` under another key of the block opens a region too.
pub const ELASTIC_QUERY_LANGUAGES: &[(&str, &str, LanguageId)] = &[
    ("type", "esql", LanguageId::Esql),
    ("type", "eql", LanguageId::Eql),
    (
        "type",
        "query|threshold|new_terms|threat_match",
        LanguageId::Kuery,
    ),
    ("language", "kuery", LanguageId::Kuery),
    ("language", "lucene", LanguageId::Lucene),
];

/// `configurations.elastic`: the language of a `query` follows the block's
/// `type` and `language`, which a TextMate grammar reads in the order they
/// are written. Each such line opens a region that holds the `query` under
/// it until the block's indentation returns. `language:` after an event
/// query's `type:` opens a narrower region, so the later key wins. A query
/// above its `type`, or a type that selects no language (`machine_learning`),
/// is left to the server's semantic tokens.
fn tide_elastic_queries(spec: &HighlightSpec) -> serde_json::Value {
    let key = spec
        .captures
        .get("tide.property")
        .map(|m| m.tm.clone())
        .unwrap_or_else(|| "entity.name.tag.yaml".to_string());
    let comment = spec
        .captures
        .get("comment")
        .map_or("comment", |m| m.tm.as_str())
        .to_string();
    let plain = tide_grammar::plain_value_scope();
    let enum_member = tide_grammar::ENUM_MEMBER_SCOPE;
    // A line less indented than the `type` key ends its region; the `query`
    // block scalar ends at a line no more indented than the `query` key.
    let until_dedent = "^(?!\\1|\\s*$)";
    let until_block = "^(?!\\1\\s+\\S|\\s*$)";
    // The selector's value is an enumeration member to the server, unless it
    // is none of the field's values (`language: other`): a plain string.
    let region = |selector: &str,
                  values: &str,
                  value_scope: &str,
                  language: Option<LanguageId>,
                  inner: Vec<serde_json::Value>| {
        let mut patterns = inner;
        match language {
            Some(language) => {
                patterns.extend(query_patterns(
                    &key,
                    &comment,
                    "query",
                    language,
                    until_block,
                ));
            }
            None => patterns.push(serde_json::json!({ "include": "$self" })),
        }
        let language_name = language.map_or("none", LanguageId::as_str);
        serde_json::json!({
            "comment": format!("configurations.elastic.{selector}: {values}: the query is {language_name} (#1809)"),
            "begin": format!("^(\\s+)({selector})(\\s*)(:)(\\s+)(['\"]?)({values})(\\6)\\s*(?:#.*)?$"),
            "beginCaptures": {
                "2": { "name": key },
                "4": { "name": tide_grammar::KEY_VALUE_SCOPE },
                "6": { "name": "string.quoted.yaml punctuation.definition.string.begin.yaml" },
                "7": { "name": value_scope },
                "8": { "name": "string.quoted.yaml punctuation.definition.string.end.yaml" },
            },
            "end": until_dedent,
            "patterns": patterns,
        })
    };
    let languages: Vec<serde_json::Value> = ELASTIC_QUERY_LANGUAGES
        .iter()
        .filter(|(selector, _, _)| *selector == "language")
        .map(|(selector, values, language)| {
            region(selector, values, enum_member, Some(*language), Vec::new())
        })
        .collect();
    // `language: <anything else>` after an event `type`: no language, as the server.
    let other_language = region(
        "language",
        r##"(?!(?:kuery|lucene)['"]?\s*(?:#.*)?$)[^\s'"#]+"##,
        &plain,
        None,
        Vec::new(),
    );
    let mut patterns: Vec<serde_json::Value> = ELASTIC_QUERY_LANGUAGES
        .iter()
        .filter(|(selector, _, _)| *selector == "type")
        .map(|(selector, values, language)| {
            let inner = if *language == LanguageId::Kuery {
                let mut inner = languages.clone();
                inner.insert(0, other_language.clone());
                inner
            } else {
                Vec::new()
            };
            region(selector, values, enum_member, Some(*language), inner)
        })
        .collect();
    patterns.extend(languages);
    patterns.push(serde_json::json!({ "include": "$self" }));
    serde_json::json!({
        "comment": "configurations.elastic: its query's language follows the block's type and language (#1809)",
        "begin": "^(\\s+)(elastic)(\\s*)(:)\\s*(?:#.*)?$",
        "beginCaptures": { "2": { "name": key }, "4": { "name": tide_grammar::KEY_VALUE_SCOPE } },
        "end": "^(?!\\1\\s+\\S|\\s*$)",
        "patterns": patterns,
    })
}

/// A platform block whose list holds one query per item (`sequences:` then
/// `- query: |`), each query an embedded region of `language` (#1919): the item's
/// query key, with or without the list dash in front of it, as a block scalar or an
/// inline value. The list ends where the indentation returns to its key's, unless the
/// next line is another dash (YAML lets a list sit at its key's indentation).
fn tide_list_item_queries(
    platforms: &[&str],
    list: &str,
    query: &str,
    language: LanguageId,
    key: &str,
    comment: &str,
) -> serde_json::Value {
    let scope = embedded_scope(language);
    let include = tm_scope_name(language);
    let until_dedent = "^(?!\\1\\s+\\S|\\s*$)";
    let until_list_end = "^(?!\\1(?:\\s+\\S|-\\s)|\\s*$)";
    let dash = tide_grammar::LIST_DASH_SCOPE;
    let colon = tide_grammar::KEY_VALUE_SCOPE;
    // The key's own line is `(indent)(- )?query:`; its block text sits deeper than
    // the key, which with a dash is the dash's indentation plus its two columns.
    let block = |with_dash: bool| {
        let (begin, end, key_at, colon_at) = if with_dash {
            (
                format!("^(\\s*)(-)(\\s+)({query})(\\s*)(:)\\s*[|>][-+0-9]*\\s*(?:#.*)?$"),
                "^(?!\\1\\s\\s\\s+\\S|\\s*$)",
                "4",
                "6",
            )
        } else {
            (
                format!("^(\\s*)({query})(\\s*)(:)\\s*[|>][-+0-9]*\\s*(?:#.*)?$"),
                until_dedent,
                "2",
                "4",
            )
        };
        let mut captures = serde_json::Map::new();
        if with_dash {
            captures.insert("2".into(), serde_json::json!({ "name": dash }));
        }
        captures.insert(key_at.into(), serde_json::json!({ "name": key }));
        captures.insert(colon_at.into(), serde_json::json!({ "name": colon }));
        serde_json::json!({
            "begin": begin,
            "beginCaptures": captures,
            "end": end,
            "contentName": scope,
            "patterns": [{ "include": include }],
        })
    };
    let inline = |with_dash: bool| {
        // As the fixed-path region's inline value: YAML's quotes, the language's
        // text, and a trailing ` # note` is YAML's.
        let lead = if with_dash {
            "^(\\s*)(-)(\\s+)"
        } else {
            "^(\\s*)()()"
        };
        serde_json::json!({
            "match": format!(
                "{lead}({query})(\\s*)(:)\\s+(?![|>])(?:(['\"])(.*)(\\7)|(.+?))(?=[ \\t]+#|[ \\t]*$)"
            ),
            "captures": {
                "2": { "name": dash },
                "4": { "name": key },
                "6": { "name": colon },
                "7": { "name": "string.quoted.yaml punctuation.definition.string.begin.yaml" },
                "8": { "name": scope, "patterns": [{ "include": include }] },
                "9": { "name": "string.quoted.yaml punctuation.definition.string.end.yaml" },
                "10": { "name": scope, "patterns": [{ "include": include }] },
            },
        })
    };
    serde_json::json!({
        "comment": format!(
            "configurations.{{{}}}.{list}[].{query}: {} queries (#1919)",
            platforms.join(","),
            language.as_str()
        ),
        "begin": format!("^(\\s+)({})(\\s*)(:)\\s*(?:#.*)?$", platforms.join("|")),
        "beginCaptures": { "2": { "name": key }, "4": { "name": colon } },
        "end": until_dedent,
        "patterns": [{
            "begin": format!("^(\\s+)({list})(\\s*)(:)\\s*(?:#.*)?$"),
            "beginCaptures": { "2": { "name": key }, "4": { "name": colon } },
            "end": until_list_end,
            "patterns": [
                block(true),
                block(false),
                inline(true),
                inline(false),
                {
                    "name": comment,
                    "match": "(?<=[ \\t])#.*$",
                    "comment": "capture:comment",
                },
                { "include": "$self" },
            ],
        }, { "include": "$self" }],
    })
}

/// The `contributes` fragment an editor extension copies for the Tide
/// grammar: its scope and the language id of each embedded region (#171).
pub fn generate_package_contributions() -> serde_json::Value {
    let languages = EMBEDDED_QUERIES
        .iter()
        .map(|(_, _, language)| language)
        .chain(
            ELASTIC_QUERY_LANGUAGES
                .iter()
                .map(|(_, _, language)| language),
        )
        .chain(
            EMBEDDED_LIST_QUERIES
                .iter()
                .map(|(_, _, _, language)| language),
        );
    let embedded: serde_json::Map<String, serde_json::Value> = languages
        .map(|language| {
            (
                embedded_scope(*language),
                serde_json::Value::String(language.as_str().to_string()),
            )
        })
        .collect();
    serde_json::json!({
        "contributes": {
            "grammars": [{
                "language": LanguageId::TideYaml.as_str(),
                "scopeName": tm_scope_name(LanguageId::TideYaml),
                "path": "./tide.tmLanguage.json",
                "embeddedLanguages": embedded,
            }]
        }
    })
}

pub fn generate_monaco(spec: &HighlightSpec) -> serde_json::Value {
    let token_map: BTreeMap<&String, &String> =
        spec.captures.iter().map(|(k, v)| (k, &v.monaco)).collect();
    serde_json::json!({
        "tokenLegend": spec.legend,
        "tokenMap": token_map,
    })
}

pub fn generate_helix(spec: &HighlightSpec) -> String {
    let mut out = String::from("# Generated from highlights/spec.toml — do not edit.\n");
    for (name, maps) in &spec.captures {
        out.push_str(&format!("\"{name}\" = \"{}\"\n", maps.helix));
    }
    out
}

/// Why the generated highlight artifacts are not what the spec generates
/// ([`generated_artifacts_stale_for`]).
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum StaleArtifacts {
    /// The expected artifact could not be serialised.
    #[error("{0}")]
    Serialize(serde_json::Error),
    /// The language's tmLanguage grammar differs.
    #[error("generated {0} tmLanguage is stale; run opentide-lsp generate-highlights")]
    TmLanguage(LanguageId),
    /// The Monaco map differs.
    #[error("generated monaco map is stale; run opentide-lsp generate-highlights")]
    Monaco,
    /// The Helix map differs.
    #[error("generated helix map is stale; run opentide-lsp generate-highlights")]
    Helix,
}

/// Whether the generated artifacts are what `spec` generates for `language`.
///
/// # Errors
///
/// The [`StaleArtifacts`] naming the first that differs.
pub fn generated_artifacts_stale_for(
    spec: &HighlightSpec,
    language: LanguageId,
    tm: &str,
    monaco: &str,
    helix: &str,
) -> Result<(), StaleArtifacts> {
    let expected_tm = serde_json::to_string_pretty(&generate_tm_language(language, spec))
        .map_err(StaleArtifacts::Serialize)?;
    let expected_monaco =
        serde_json::to_string_pretty(&generate_monaco(spec)).map_err(StaleArtifacts::Serialize)?;
    let expected_helix = generate_helix(spec);
    if tm.trim() != expected_tm.trim() {
        return Err(StaleArtifacts::TmLanguage(language));
    }
    if monaco.trim() != expected_monaco.trim() {
        return Err(StaleArtifacts::Monaco);
    }
    if helix.trim() != expected_helix.trim() {
        return Err(StaleArtifacts::Helix);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    /// S1QL's grammar reads `//` to the end of the line as a comment, and no block comment.
    #[test]
    fn s1ql_has_a_line_comment_and_no_block_comment() {
        let spec = super::HighlightSpec::load().expect("spec");
        let tm = super::generate_tm_language(opentide_core::LanguageId::S1ql, &spec);
        let comments: Vec<&serde_json::Value> = tm["patterns"]
            .as_array()
            .expect("patterns")
            .iter()
            .filter(|p| p["comment"] == "capture:comment")
            .collect();
        assert_eq!(comments.len(), 1, "{tm}");
        assert_eq!(comments[0]["match"], "//.*$");
    }

    /// The encoding reserves its five `u32` per token up front, so pushing never
    /// reallocates: filtered to nothing, the buffer still holds the room.
    #[test]
    fn the_encoding_reserves_five_values_per_token() {
        use opentide_core::{ByteSpan, Position, Range};
        let tokens: Vec<super::HighlightToken> = (0u8..7)
            .map(|i| super::HighlightToken {
                span: ByteSpan::new(usize::from(i), usize::from(i) + 1),
                range: Range::new(
                    Position::new(0, u32::from(i)),
                    Position::new(0, u32::from(i) + 1),
                ),
                capture: String::from("keyword"),
                token_type: 3,
            })
            .collect();
        let none = super::encode_semantic_tokens_with(&tokens, |_| false, |t| t.token_type);
        assert!(none.is_empty());
        assert!(none.capacity() >= 7 * 5, "capacity {}", none.capacity());
        let all = super::encode_semantic_tokens_with(&tokens, |_| true, |t| t.token_type);
        assert_eq!(all.len(), 7 * 5);
        assert_eq!(&all[..10], [0, 0, 1, 3, 0, 0, 1, 1, 3, 0]);
    }

    /// #2949: tokens sorted by byte start are sorted by position
    /// (`opentide_spec::lemma_position_monotone`, proved for `offset_to_position`'s
    /// scan), so the proved encoder's input is in the order it requires and a
    /// client reads back every start. Held here for the producer's own sort
    /// and its line table: every span of every short text over one-, two-,
    /// three- and four-byte characters and each line break, given in reverse.
    #[test]
    fn tokens_are_encoded_in_position_order() {
        use opentide_core::ByteSpan;
        let spec = super::HighlightSpec::load().unwrap();
        let pieces = [
            "a",
            "\u{e9}",
            "\u{20ac}",
            "\u{1F600}",
            "\n",
            "\r\n",
            "\r",
            " ",
        ];
        let mut texts = vec![String::new()];
        for _ in 0..4 {
            texts = texts
                .iter()
                .flat_map(|prefix| pieces.iter().map(move |piece| format!("{prefix}{piece}")))
                .collect();
        }
        for text in texts {
            let bounds: Vec<usize> = (0..=text.len())
                .filter(|at| text.is_char_boundary(*at))
                .collect();
            let mut spans = Vec::new();
            for &start in &bounds {
                for &end in bounds.iter().filter(|end| **end > start) {
                    spans.push((ByteSpan::new(start, end), "keyword"));
                }
            }
            spans.reverse();
            let tokens = super::tokens_from_spans(&spec, &text, &spans).unwrap();
            let starts: Vec<(u32, u32)> = tokens
                .iter()
                .map(|t| (t.range.start.line, t.range.start.character))
                .collect();
            assert!(starts.is_sorted(), "{text:?}: {starts:?}");
            // The client's reading of the deltas.
            let data = super::encode_semantic_tokens(&tokens);
            let (mut line, mut character) = (0, 0);
            let read: Vec<(u32, u32)> = data
                .chunks(5)
                .map(|t| {
                    line += t[0];
                    character = if t[0] == 0 { character + t[1] } else { t[1] };
                    (line, character)
                })
                .collect();
            assert_eq!(read, starts, "{text:?}");
        }
    }

    /// A place past the bundled table is no list, not a panic.
    #[test]
    fn a_place_past_the_bundled_table_reads_as_no_choices() {
        let past = Choices(Repr::Bundled(u32::MAX));
        assert!(past.is_empty());
        assert!(Choices::default().is_empty());
    }

    /// What the build stored (#1743, its strings and enum lists shared) is `fields.json` read whole: the same fields
    /// and schema roots, and the same lookup tables.
    #[test]
    fn the_stored_catalog_is_the_whole_file() {
        let stored = super::catalog_of(super::bundled_file());
        let whole = super::build_tide_catalog(super::tide_fields_json()).expect("fields.json");
        assert_eq!(stored.opentide, whole.opentide);
        assert_eq!(stored.fields.len(), whole.fields.len());
        for (a, b) in stored.fields.iter().zip(whole.fields) {
            assert_eq!(&*a.enum_values, &*b.enum_values, "{}: {}", a.schema, a.path);
            // The vocabularies, which the build stores apart from the fields.
            assert_eq!(
                super::tide_field_vocab(a),
                super::tide_field_vocab(b),
                "{}: {}",
                a.schema,
                a.path
            );
            let (mut a, mut b) = (a.clone(), b.clone());
            a.enum_values = Choices::default();
            b.enum_values = Choices::default();
            b.vocab.clear();
            b.vocab_scoped = false;
            assert_eq!(format!("{a:?}"), format!("{b:?}"));
        }
        assert!(
            stored
                .fields
                .iter()
                .any(|field| !super::tide_field_vocab(field).0.is_empty())
        );
        assert_eq!(
            format!("{:?}", stored.schemas),
            format!("{:?}", whole.schemas)
        );
        assert_eq!(stored.by_path, whole.by_path);
        assert_eq!(stored.children, whole.children);
        assert_eq!(stored.newest, whole.newest);
        assert!(
            stored
                .fields
                .iter()
                .any(|field| !field.enum_values.is_empty())
        );
    }

    use super::*;

    #[test]
    fn spec_loads_and_legend_matches_captures() {
        let spec = HighlightSpec::load().expect("spec");
        assert!(spec.legend.contains(&"keyword".to_string()));
        assert!(spec.contains_capture("tide.keyword"));
        assert!(spec.contains_capture("tide.property"));
        assert!(spec.contains_capture("comment"));
        assert!(spec.contains_capture("markdown.heading"));
        assert!(spec.contains_capture("macro"));
        assert!(spec.token_index("keyword").is_ok());
        assert!(!load_tide_fields().is_empty());
        let bundled: serde_json::Value =
            serde_json::from_str(tide_fields_json()).expect("fields.json");
        assert_eq!(
            Some(tide_catalog_version().as_str()),
            bundled["opentide"].as_str()
        );
        assert_eq!(tide_key_capture("description"), "tide.property");
        assert_eq!(tide_key_capture("alert"), "tide.property");
        assert_eq!(tide_key_capture("response"), "tide.property");
        assert_eq!(tide_key_capture_at("rule", "description"), "tide.property");
        assert_eq!(
            tide_key_capture_at("rule", "response.alert_severity"),
            "tide.property"
        );
        assert_eq!(
            tide_key_capture_at("rule", "configurations.sentinel.alert"),
            "tide.property"
        );
        assert!(
            load_tide_fields()
                .iter()
                .all(|field| field.capture == "tide.property"),
            "YAML keys share one capture; nesting must not recolor them"
        );
        assert!(tide_field_is_markdown_at("rule", "description"));
        assert!(tide_field_is_markdown_at(
            "rule",
            "configurations.sentinel.query"
        ));
        assert!(!tide_field_is_markdown_at(
            "rule",
            "configurations.sentinel.alert.description"
        ));
        let detection = tide_field_at("rule", "detection_model").expect("detection_model");
        assert!(!detection.required);
        assert_eq!(detection.ref_kind.as_deref(), Some("objective"));
        assert!(detection.enum_values.is_empty());
        let impact = tide_field_at("threat", "threat.impact").expect("impact");
        assert!(impact.array);
        assert!(impact.required);
        assert!(impact.enum_values.len() > 1);
    }

    /// The tokens read the caller's line table, or the one
    /// `with_line_index` installed, and build none of their own when they can
    /// (ADR 0014 §1), with the same ranges either way.
    #[test]
    fn the_tokens_build_a_line_table_only_when_none_is_given() {
        let spec = HighlightSpec::load().unwrap();
        let source = "a | b\n\"é\u{1F600}\" | c";
        let spans = [
            (ByteSpan::new(0, 1), "keyword"),
            (ByteSpan::new(6, 14), "string"),
            (ByteSpan::new(17, 18), "keyword"),
        ];
        let built = || opentide_core::line_tables_built();
        let before = built();
        let own = tokens_from_spans(&spec, source, &spans).unwrap();
        assert_eq!(built() - before, 1);
        let lines = LineIndex::new(source);
        let before = built();
        assert_eq!(tokens_in(&spec, &lines, &spans).unwrap(), own);
        assert_eq!(built() - before, 0);
        opentide_core::with_line_index(source, || {
            let before = built();
            assert_eq!(tokens_from_spans(&spec, source, &spans).unwrap(), own);
            assert_eq!(built() - before, 0);
        });
    }

    /// #1950: the generated-artifact check and the catalog build fail with
    /// typed errors, each with the words it always had.
    #[test]
    fn stale_artifacts_and_a_bad_catalog_are_typed() {
        let spec = HighlightSpec::load().unwrap();
        let language = LanguageId::Kql;
        let tm = serde_json::to_string_pretty(&generate_tm_language(language, &spec)).unwrap();
        let monaco = serde_json::to_string_pretty(&generate_monaco(&spec)).unwrap();
        let helix = generate_helix(&spec);
        assert!(generated_artifacts_stale_for(&spec, language, &tm, &monaco, &helix).is_ok());
        let stale =
            generated_artifacts_stale_for(&spec, language, "", &monaco, &helix).unwrap_err();
        assert!(matches!(stale, StaleArtifacts::TmLanguage(LanguageId::Kql)));
        assert_eq!(
            stale.to_string(),
            "generated kql tmLanguage is stale; run opentide-lsp generate-highlights"
        );
        let stale = generated_artifacts_stale_for(&spec, language, &tm, "", &helix).unwrap_err();
        assert!(matches!(stale, StaleArtifacts::Monaco));
        assert_eq!(
            stale.to_string(),
            "generated monaco map is stale; run opentide-lsp generate-highlights"
        );
        let stale = generated_artifacts_stale_for(&spec, language, &tm, &monaco, "").unwrap_err();
        assert!(matches!(stale, StaleArtifacts::Helix));
        assert_eq!(
            stale.to_string(),
            "generated helix map is stale; run opentide-lsp generate-highlights"
        );
        let Err(bad) = built_tide_catalog("{") else {
            panic!("a broken catalog builds");
        };
        assert!(matches!(bad, HighlightError::Catalog(_)));
        assert!(bad.to_string().starts_with("tide field catalog: "), "{bad}");
        assert_eq!(
            HighlightError::EmptyCatalog.to_string(),
            "tide field catalog: fields.json lists no fields"
        );
    }

    #[test]
    fn an_unknown_capture_fails() {
        let spec = HighlightSpec::load().unwrap();
        let err = spec.token_index("not_a_real_capture").unwrap_err();
        match err {
            HighlightError::UnknownCapture(name) => assert_eq!(name, "not_a_real_capture"),
            other => panic!("{other}"),
        }
    }

    #[test]
    fn semantic_token_encoding_is_delta() {
        let spec = HighlightSpec::load().unwrap();
        let src = "where x";
        let tokens = tokens_from_spans(
            &spec,
            src,
            &[
                (ByteSpan::new(0, 5), "keyword"),
                (ByteSpan::new(6, 7), "variable"),
            ],
        )
        .unwrap();
        let data = encode_semantic_tokens(&tokens);
        assert_eq!(data.len(), 10);
        assert_eq!(data[0], 0);
        assert_eq!(data[5], 0); // same line
    }

    #[test]
    fn lsp_semantic_token_length_is_utf16_units() {
        let spec = HighlightSpec::load().unwrap();
        let src = "é\n😀";
        let emoji_start = src.len() - "😀".len();
        let tokens = tokens_from_spans(
            &spec,
            src,
            &[
                (ByteSpan::new(0, "é".len()), "keyword"),
                (ByteSpan::new(emoji_start, src.len()), "string"),
            ],
        )
        .unwrap();
        assert_eq!(tokens[0].range.end.character, 1);
        assert_eq!(tokens[1].range.start, opentide_core::Position::new(1, 0));
        assert_eq!(tokens[1].range.end.character, 2);
        let data = encode_lsp_semantic_tokens(&tokens);
        assert_eq!(&data[0..5], &[0, 0, 1, lsp_token_type_index("keyword"), 0]);
        assert_eq!(&data[5..10], &[1, 0, 2, lsp_token_type_index("string"), 0]);
    }

    #[test]
    fn lsp_encoding_sends_no_token_for_punctuation_or_errors() {
        let spec = HighlightSpec::load().unwrap();
        let src = "a|b:c- d,e";
        let captures = [
            (0, 1, "keyword"),
            (1, 2, "operator.pipe"),
            (2, 3, "punctuation.bracket"),
            (3, 4, "punctuation.delimiter"),
            (4, 5, "punctuation"),
            (5, 6, "operator"),
            (6, 7, "error"),
            (7, 8, "markdown.list"),
            (8, 9, "string"),
        ];
        let spans: Vec<(ByteSpan, &str)> = captures
            .iter()
            .map(|(a, b, c)| (ByteSpan::new(*a, *b), *c))
            .collect();
        let tokens = tokens_from_spans(&spec, src, &spans).unwrap();
        let data = encode_lsp_semantic_tokens(&tokens);
        let operator = lsp_token_type_index("operator");
        // keyword, pipe, operator, string: five u32s each, deltas skip the gaps.
        assert_eq!(
            data,
            vec![
                0,
                0,
                1,
                lsp_token_type_index("keyword"),
                0,
                0,
                1,
                1,
                operator,
                0,
                0,
                4,
                1,
                operator,
                0,
                0,
                3,
                1,
                lsp_token_type_index("string"),
                0,
            ]
        );
        for capture in [
            "punctuation",
            "punctuation.bracket",
            "punctuation.delimiter",
            "markdown.list",
            "error",
        ] {
            assert!(!lsp_capture_has_semantic_token(capture), "{capture}");
        }
        for capture in ["operator", "operator.pipe", "keyword", "macro"] {
            assert!(lsp_capture_has_semantic_token(capture), "{capture}");
        }
    }

    #[test]
    fn lsp_legend_maps_dotted_captures_to_standard_types() {
        assert_eq!(
            LSP_TOKEN_TYPES[lsp_token_type_index("keyword") as usize],
            "keyword"
        );
        assert_eq!(
            LSP_TOKEN_TYPES[lsp_token_type_index("operator.pipe") as usize],
            "operator"
        );
        assert_eq!(
            LSP_TOKEN_TYPES[lsp_token_type_index("function.builtin") as usize],
            "function"
        );
        assert_eq!(
            LSP_TOKEN_TYPES[lsp_token_type_index("tide.keyword") as usize],
            "keyword"
        );
    }

    #[test]
    fn html_stylesheet_colors_keywords_and_pipes() {
        let spec = HighlightSpec::load().unwrap();
        let src = "SecurityEvent | where x == 1";
        let tokens = tokens_from_spans(
            &spec,
            src,
            &[
                (ByteSpan::new(0, 13), "type"),
                (ByteSpan::new(14, 15), "operator.pipe"),
                (ByteSpan::new(16, 21), "keyword"),
            ],
        )
        .unwrap();
        let html = tokens_to_html(src, &tokens);
        assert!(html.contains("class=\"keyword\""));
        assert!(html.contains("class=\"operator-pipe\""));
        assert!(html.contains("#c586c0"));
        assert!(html.contains("#ff79c6"));
        assert!(html.contains("#4fc1ff"));
        assert!(html.contains(".markdown-heading"));
        assert!(html.contains(".macro"));
    }

    #[test]
    fn html_keeps_multi_byte_text_around_its_tokens() {
        let spec = HighlightSpec::load().unwrap();
        let src = "é😀 | é <😀>";
        let tokens = tokens_from_spans(
            &spec,
            src,
            &[
                (ByteSpan::new(0, 6), "type"),
                (ByteSpan::new(7, 8), "operator.pipe"),
                (ByteSpan::new(9, 11), "keyword"),
            ],
        )
        .unwrap();
        let html = tokens_to_html(src, &tokens);
        assert!(html.contains("<span class=\"type\">é😀</span>"), "{html}");
        assert!(
            html.contains("<span class=\"keyword\">é</span> &lt;😀&gt;"),
            "{html}"
        );
        assert_eq!(cut("é😀x", 2, 7), "😀x");
    }

    /// #4795: a catalog lives while something uses it, and is built once in
    /// that time; one that nothing uses any more is freed, so a workspace
    /// whose configuration keeps changing does not keep each of its catalogs.
    #[test]
    fn a_catalog_nothing_uses_is_freed() {
        let text = |version: u32| {
            format!(
                r#"{{"opentide": "{version}", "fields": [{{"schema": "rule", "path": "é😀", "name": "é😀"}}]}}"#
            )
        };
        let built = |version| super::built_tide_catalog(&text(version)).expect("a catalog");
        let held = built(0);
        let field = super::TideCatalog::field(&built(1), 0).expect("its field");
        let gone: Vec<_> = (2..10)
            .map(|version| std::sync::Arc::downgrade(&built(version)))
            .collect();
        assert!(std::sync::Arc::ptr_eq(&built(0), &held), "held, so kept");
        assert!(gone.iter().all(|catalog| catalog.upgrade().is_none()));
        // A field keeps the catalog it is of.
        assert_eq!(field.path, "é😀");
        assert!(std::sync::Arc::ptr_eq(&built(1), &field.catalog));
        assert!(super::TideCatalog::field(&held, 1).is_none());
    }

    #[test]
    fn each_revision_has_its_own_fields() {
        // metadata.reviewed is a rule::1.1 field.
        assert!(tide_field_at("rule::1.1", "metadata.reviewed").is_some());
        assert!(tide_field_at("rule::1.0", "metadata.reviewed").is_none());
        // A bare family, and a revision the catalog does not know, take the newest.
        assert!(tide_field_at("rule", "metadata.reviewed").is_some());
        assert!(tide_field_at("rule::9.9", "metadata.reviewed").is_some());
        let root = |schema| tide_schema_root(schema).map(|(key, root)| (key, root.closed));
        assert_eq!(root("rule"), Some(("rule::1.1".to_owned(), true)));
        assert_eq!(root("rule::1.0"), Some(("rule::1.0".to_owned(), true)));
        assert_eq!(root("unknown::1.0"), None);
        // opentide#745 retired the objective's root `composition` and the
        // splunk::2.x `search`: no legacy table accepts them any more.
        let (_, objective) = tide_schema_root("objective::1.0").expect("objective");
        assert_eq!(objective.legacy.get("composition"), None);
        let splunk = tide_field_at("rule::1.1", "configurations.splunk").expect("splunk");
        assert_eq!(splunk.legacy.get("search"), None);
        assert!(tide_field_at("rule::1.0", "metadata").is_some_and(|f| f.closed));
        assert!(tide_field_at("rule::1.0", "references.internal").is_some_and(|f| !f.closed));
        let fields = tide_fields_of("rule::1.0");
        assert!(fields.iter().all(|field| field.schema == "rule::1.0"));
        assert!(
            fields
                .iter()
                .any(|field| field.path == "description" && field.required)
        );
    }
}

#[cfg(test)]
mod kql_tm_literals {
    use opentide_core::LanguageId;

    /// The KQL grammar's one-line rules of `capture`, compiled.
    fn rules(capture: &str) -> Vec<regex::Regex> {
        let spec = crate::HighlightSpec::load().expect("spec");
        let tm = crate::generate_tm_language(LanguageId::Kql, &spec);
        tm["patterns"]
            .as_array()
            .expect("patterns")
            .iter()
            .filter(|p| p["comment"] == format!("capture:{capture}"))
            .filter_map(|p| p["match"].as_str())
            .map(|m| regex::Regex::new(m).expect("a regex"))
            .collect()
    }

    fn found<'t>(capture: &str, text: &'t str) -> Vec<&'t str> {
        rules(capture)
            .iter()
            .flat_map(|rule| rule.find_iter(text).map(|m| m.as_str()))
            .collect()
    }

    #[test]
    fn hexadecimal_integers_are_numbers() {
        assert_eq!(
            found(
                "number",
                "x == 0x1F or y == 0X1f or z == 0x or w == 12.5 or v == 0xFFFFFFFFFFFFFFFF or u == 1.5e3"
            ),
            ["0x1F", "0X1f", "0x", "12.5", "0xFFFFFFFFFFFFFFFF", "1.5e3"]
        );
    }

    // The string and fence rules use a lookbehind, which the `regex` crate
    // lacks: `highlights/test/embedded.test.mjs` runs them in vscode-textmate,
    // as an editor does.

    #[test]
    fn kql_literal_rules_snapshot() {
        let spec = crate::HighlightSpec::load().expect("spec");
        let tm = crate::generate_tm_language(LanguageId::Kql, &spec);
        let literals: Vec<&serde_json::Value> = tm["patterns"]
            .as_array()
            .expect("patterns")
            .iter()
            .filter(|p| p["comment"] == "capture:string" || p["comment"] == "capture:number")
            .collect();
        insta::assert_snapshot!(serde_json::to_string_pretty(&literals).expect("json"));
    }
}

#[cfg(test)]
mod tm_language_stub_bug {
    #[test]
    fn generated_kql_tm_language_has_executable_match_rules() {
        let tm = include_str!(concat!(
            env!("OPENTIDE_ASSETS"),
            "/highlights/generated/kql.tmLanguage.json"
        ));
        let v: serde_json::Value = serde_json::from_str(tm).expect("json");
        let patterns = v["patterns"].as_array().expect("patterns");
        let has_match = patterns
            .iter()
            .any(|p| p.get("match").is_some() || p.get("begin").is_some());
        assert!(
            has_match,
            "kql.tmLanguage.json patterns are name-only stubs with no match/begin — TextMate-only editors render uncolored source"
        );
    }

    #[test]
    fn generated_tide_tm_language_does_not_over_escape_whitespace() {
        let spec = crate::HighlightSpec::load().unwrap();
        let tm = crate::generate_tm_language(opentide_core::LanguageId::TideYaml, &spec);
        let patterns = tm["patterns"].as_array().unwrap();
        let key = patterns
            .iter()
            .find(|p| p["comment"] == "capture:tide.property")
            .unwrap();
        let m = key["match"].as_str().unwrap();
        assert!(
            m.contains(r"^(\s*)"),
            "expected real whitespace class, got {m}"
        );
        assert!(
            !m.contains(r"\\s"),
            "over-escaped whitespace in Tide TextMate match: {m}"
        );
        assert!(
            patterns.iter().any(|p| p["comment"] == "capture:tide.uuid"
                && p["match"].as_str().unwrap().contains("8}-")),
            "{tm}"
        );
        let comment = patterns
            .iter()
            .find(|p| p["comment"] == "capture:comment")
            .unwrap();
        assert_eq!(comment["match"], "(?m)^\\s*#.*$");
        // The embedded query regions come first (#171).
        assert_eq!(
            tm["patterns"][0]["begin"],
            "^(configurations)(\\s*)(:)\\s*(?:#.*)?$"
        );
    }

    /// #171: the regions cover the paths with a fixed language, never Elastic.
    #[test]
    fn an_inline_query_splits_its_quotes_and_stops_before_a_comment() {
        let spec = super::HighlightSpec::load().expect("spec");
        let tm = super::generate_tm_language(opentide_core::LanguageId::TideYaml, &spec);
        let text = tm.to_string();
        // The quotes are YAML's string punctuation, the text the embedded
        // language's, and the match stops before ` # note` or the line end.
        assert!(text.contains("punctuation.definition.string.begin.yaml"));
        assert!(text.contains("punctuation.definition.string.end.yaml"));
        assert!(text.contains(r"(?=[ \\t]+#|[ \\t]*$)"), "{text}");
        assert!(
            !text.contains(r"(?![|>])(.+)$"),
            "the whole-line capture is gone"
        );
        // The ` # note` is a comment of the region.
        assert!(text.contains(r"(?<=[ \\t])#.*$"));
    }

    #[test]
    fn embedded_regions_name_their_languages_and_elastic_follows_its_type() {
        let platforms: Vec<&str> = super::EMBEDDED_QUERIES
            .iter()
            .flat_map(|(p, _, _)| p.iter().copied())
            .collect();
        // Elastic's language follows its `type` and `language`, not its path.
        assert!(!platforms.contains(&"elastic"));
        let contributions = super::generate_package_contributions();
        let embedded = &contributions["contributes"]["grammars"][0]["embeddedLanguages"];
        assert_eq!(embedded["meta.embedded.block.kql"], "kql");
        assert_eq!(embedded["meta.embedded.block.spl"], "spl");
        assert_eq!(embedded["meta.embedded.block.lucene"], "lucene");
        assert_eq!(embedded["meta.embedded.block.falco"], "falco");
        assert_eq!(embedded["meta.embedded.block.cql"], "cql");
        assert_eq!(embedded["meta.embedded.block.esql"], "esql");
        assert_eq!(embedded["meta.embedded.block.eql"], "eql");
        assert_eq!(embedded["meta.embedded.block.kuery"], "kuery");
    }

    /// The Elastic query's language follows `type` and `language` (#1809):
    /// one region per selector inside `configurations.elastic`, each embedding
    /// its language's grammar (the server's agreement is checked in
    /// opentide-analysis's `tide_alignment`).
    #[test]
    fn elastic_queries_are_embedded_by_type_and_language() {
        let spec = crate::HighlightSpec::load().unwrap();
        let tm = crate::generate_tm_language(opentide_core::LanguageId::TideYaml, &spec);
        let text = serde_json::to_string(&tm).unwrap();
        for (_, _, language) in super::ELASTIC_QUERY_LANGUAGES {
            let include = super::tm_scope_name(*language);
            assert!(
                text.contains(&format!(r#"{{"include":"{include}"}}"#)),
                "{language}"
            );
            assert!(
                text.contains(&super::embedded_scope(*language)),
                "{language}"
            );
        }
        let elastic = &tm["patterns"][0]["patterns"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| p["begin"].as_str().is_some_and(|b| b.contains("(elastic)")))
            .expect("the elastic block region")["patterns"];
        // Five selector regions and the fall-through.
        assert_eq!(elastic.as_array().unwrap().len(), 6);
    }

    /// #1919: a list item's query is an embedded region too, from one table for every platform.
    #[test]
    fn list_item_queries_are_embedded_regions_of_their_language() {
        let spec = super::HighlightSpec::load().expect("spec");
        let tm = super::generate_tm_language(opentide_core::LanguageId::TideYaml, &spec);
        let configurations = &tm["patterns"][0]["patterns"];
        let comments: Vec<&str> = configurations
            .as_array()
            .expect("patterns")
            .iter()
            .filter_map(|p| p["comment"].as_str())
            .collect();
        for (platforms, list, query, language) in super::EMBEDDED_LIST_QUERIES {
            let comment = format!(
                "configurations.{{{}}}.{list}[].{query}: {} queries (#1919)",
                platforms.join(","),
                language.as_str()
            );
            assert!(
                comments.contains(&comment.as_str()),
                "{comment}: {comments:?}"
            );
        }
        assert_eq!(
            super::EMBEDDED_LIST_QUERIES
                .iter()
                .map(|(p, list, query, language)| (p[0], *list, *query, language.as_str()))
                .collect::<Vec<_>>(),
            [
                ("exabeam", "sequences", "query", "exabeam"),
                ("datadog", "queries", "query", "datadog"),
                ("sentinel_one", "single_event|sub_queries", "query", "s1ql"),
            ]
        );
        // The language's grammar is included, once for a block scalar and once inline.
        let text = tm.to_string();
        assert!(text.contains(r#""include":"source.exabeam""#));
        assert!(text.contains(r#""include":"source.datadog""#));
        assert!(text.contains(r#""include":"source.s1ql""#));
        let contributions = super::generate_package_contributions();
        let embedded = &contributions["contributes"]["grammars"][0]["embeddedLanguages"];
        assert_eq!(embedded["meta.embedded.block.exabeam"], "exabeam");
        assert_eq!(embedded["meta.embedded.block.datadog"], "datadog");
        assert_eq!(embedded["meta.embedded.block.s1ql"], "s1ql");
    }

    /// CQL's grammar must not take Cassandra's `source.cql` scope, and its
    /// comment pattern must not start inside `https://...`.
    #[test]
    fn cql_grammar_scope_and_comments() {
        let spec = crate::HighlightSpec::load().unwrap();
        let tm = crate::generate_tm_language(opentide_core::LanguageId::Cql, &spec);
        assert_eq!(tm["scopeName"], "source.opentide.cql");
        let comment = tm["patterns"][0]["match"].as_str().unwrap();
        assert!(comment.starts_with("(?:^|(?<=[\\s|"), "{comment}");
    }

    /// #195: ES|QL's grammar must not take Elastic's `source.esql` scope.
    #[test]
    fn esql_grammar_scope_is_opentide_not_elastic() {
        let spec = crate::HighlightSpec::load().unwrap();
        let tm = crate::generate_tm_language(opentide_core::LanguageId::Esql, &spec);
        assert_eq!(tm["scopeName"], "source.opentide.esql");
        let esql = include_str!(concat!(
            env!("OPENTIDE_ASSETS"),
            "/highlights/generated/esql.tmLanguage.json"
        ));
        let v: serde_json::Value = serde_json::from_str(esql).expect("json");
        assert_eq!(v["scopeName"], "source.opentide.esql");
        let generated = [
            ("esql.tmLanguage.json", esql),
            (
                "tide.tmLanguage.json",
                include_str!(concat!(
                    env!("OPENTIDE_ASSETS"),
                    "/highlights/generated/tide.tmLanguage.json"
                )),
            ),
            (
                "package-contributions.json",
                include_str!(concat!(
                    env!("OPENTIDE_ASSETS"),
                    "/highlights/generated/package-contributions.json"
                )),
            ),
            (
                "monaco.json",
                include_str!(concat!(
                    env!("OPENTIDE_ASSETS"),
                    "/highlights/generated/monaco.json"
                )),
            ),
        ];
        for (name, text) in generated {
            assert!(
                !text.contains("\"source.esql\""),
                "{name} still names Elastic's source.esql scope"
            );
        }
        assert_eq!(
            crate::tm_scope_name(opentide_core::LanguageId::Kql),
            "source.kql"
        );
        assert_eq!(
            crate::tm_scope_name(opentide_core::LanguageId::TideYaml),
            "source.opentide-yaml"
        );
    }
}

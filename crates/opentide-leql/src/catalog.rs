//! The synced catalogue of Rapid7's event types: loading it, and looking a key up.
//!
//! Rapid7's schemas carry no licence, so no catalogue ships with opentide: a sync
//! ([`crate::sync`]) writes one to the user's cache, the host reads it, and [`install`] hands it
//! to the engine. The crate does no I/O: the host passes the reader.
//!
//! Verus: out of scope (rule 1): lookups over the catalogue's keys, held by unit tests

pub use crate::catalog_model::{
    CACHE_DIR, CATALOG_FILE, CatalogData, EventType, FORMAT, Key, KeyType,
};
use std::sync::{Arc, PoisonError, RwLock};

/// Why a catalogue cannot be read.
#[derive(Debug, thiserror::Error)]
pub enum CatalogError {
    /// The host could not read the file.
    #[error("cannot read the Rapid7 catalogue: {0}")]
    Read(#[from] std::io::Error),
    /// The file is not a catalogue.
    #[error("the Rapid7 catalogue does not parse: {0}")]
    Parse(#[from] toml::de::Error),
    /// The catalogue cannot be written.
    #[error("the Rapid7 catalogue cannot be written: {0}")]
    Write(#[from] toml::ser::Error),
    /// The catalogue has another form.
    #[error("the Rapid7 catalogue has format {0}, not {FORMAT}: sync it again")]
    Format(u32),
}

/// A loaded catalogue.
#[derive(Debug, Clone)]
pub struct Catalog {
    data: CatalogData,
}

/// What a catalogue says of a key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Lookup<'a> {
    /// Below an open subtree: nothing is known of it.
    Open,
    /// The keys it names; more than one for an alias two keys share, or a `*`.
    Known(Vec<&'a Key>),
    /// The event type has no such key.
    Unknown,
}

impl Catalog {
    /// A catalogue from its parts.
    #[must_use]
    pub fn new(data: CatalogData) -> Self {
        Self { data }
    }

    /// Reads a catalogue from the text of its file.
    ///
    /// # Errors
    ///
    /// When `text` is not a catalogue of this [`FORMAT`].
    pub fn parse(text: &str) -> Result<Self, CatalogError> {
        let data: CatalogData = toml::from_str(text)?;
        if data.format != FORMAT {
            return Err(CatalogError::Format(data.format));
        }
        Ok(Self { data })
    }

    /// Loads the synced catalogue through `read`, which is given [`CATALOG_FILE`] and reads it
    /// from [`CACHE_DIR`] of the user's cache. `None` when no catalogue is synced.
    ///
    /// # Errors
    ///
    /// When the file is there but cannot be read, or is not a catalogue.
    pub fn load(
        read: impl FnOnce(&str) -> std::io::Result<String>,
    ) -> Result<Option<Self>, CatalogError> {
        match read(CATALOG_FILE) {
            Ok(text) => Self::parse(&text).map(Some),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    /// The text of the catalogue's file.
    ///
    /// # Errors
    ///
    /// When it cannot be written as TOML.
    pub fn to_toml(&self) -> Result<String, CatalogError> {
        Ok(toml::to_string(&self.data)?)
    }

    /// The catalogue's parts.
    #[must_use]
    pub fn data(&self) -> &CatalogData {
        &self.data
    }

    /// The event types' names.
    pub fn event_type_names(&self) -> impl Iterator<Item = &str> {
        self.data.event_types.iter().map(|e| e.name.as_str())
    }

    /// The event type called `name`.
    #[must_use]
    pub fn event_type(&self, name: &str) -> Option<&EventType> {
        self.data.event_types.iter().find(|e| e.name == name)
    }
}

/// Whether `segment` is an index of a list.
fn is_index(segment: &str) -> bool {
    !segment.is_empty() && segment.bytes().all(|b| b.is_ascii_digit())
}

impl EventType {
    /// What this event type says of `key`, a dotted path where `*` stands for one level.
    #[must_use]
    pub fn lookup(&self, key: &str) -> Lookup<'_> {
        let wanted: Vec<&str> = key.split('.').collect();
        let mut found = Vec::new();
        let mut open = false;
        for entry in &self.keys {
            match matches(self, entry, &wanted) {
                Match::Exact => found.push(entry),
                Match::Below => open = true,
                Match::None => {}
            }
        }
        if !found.is_empty() {
            Lookup::Known(found)
        } else if open {
            Lookup::Open
        } else {
            Lookup::Unknown
        }
    }

    /// Whether the key path `path` holds a list.
    fn is_array(&self, path: &[&str]) -> bool {
        self.keys
            .iter()
            .any(|k| k.array && k.path.split('.').eq(path.iter().copied()))
    }
}

enum Match {
    /// The key is this entry.
    Exact,
    /// The key is below this entry, which is open.
    Below,
    None,
}

/// How the segments of a written key match `entry`.
fn matches(event: &EventType, entry: &Key, wanted: &[&str]) -> Match {
    let path: Vec<&str> = entry.path.split('.').collect();
    let mut at = 0;
    for (i, segment) in path.iter().enumerate() {
        // An index after a list is not a key of its own.
        if i > 0
            && path.get(..i).is_some_and(|p| event.is_array(p))
            && wanted.get(at).is_some_and(|w| is_index(w))
        {
            at += 1;
        }
        let Some(&written) = wanted.get(at) else {
            return Match::None;
        };
        let leaf = i + 1 == path.len();
        if written != *segment
            && written != "*"
            && !(leaf && entry.aliases.iter().any(|a| a == written))
        {
            return Match::None;
        }
        at += 1;
    }
    let rest = wanted.get(at..).unwrap_or_default();
    if rest.is_empty()
        || (entry.array
            && rest.len() == 1
            && rest.first().is_some_and(|r| is_index(r) || *r == "*"))
    {
        Match::Exact
    } else if entry.open {
        Match::Below
    } else {
        Match::None
    }
}

static INSTALLED: RwLock<Option<Arc<Catalog>>> = RwLock::new(None);

/// Hands the engine the catalogue its [`Engine`](crate::Engine) checks against; `None` takes it
/// away, and the catalogue checks say they did not run.
pub fn install(catalog: Option<Arc<Catalog>>) {
    *INSTALLED.write().unwrap_or_else(PoisonError::into_inner) = catalog;
}

/// The installed catalogue.
#[must_use]
pub fn installed() -> Option<Arc<Catalog>> {
    INSTALLED
        .read()
        .unwrap_or_else(PoisonError::into_inner)
        .clone()
}

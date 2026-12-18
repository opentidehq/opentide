//! The Tide vocabulary model the editor reads, and the parse of a vocabulary file
//! into it. Shared by the crate and by its build script (`#[path]`), which parses
//! every bundled vocabulary once (#1743): this file depends on `serde` and `toml`
//! and on nothing else of the crate.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Vocab {
    pub field: String,
    pub title: Option<String>,
    /// Whether a value is written `<stage>::<key>` (`Host::Process`): the keys are then
    /// the scoped values. A vocabulary can have stages and stay unscoped, when its file says
    /// `scoped = false`.
    pub scoped: bool,
    /// Whether the bare key (`precedes`) is also read as the scoped value (`sequence::precedes`):
    /// a shorthand, never offered, for a scoped vocabulary whose keys are unique across its
    /// stages ([`BARE_SHORTHAND`]).
    pub shorthand: bool,
    /// The keys the newest contract of the vocabulary has: what completion offers.
    pub keys: Vec<VocabKey>,
    /// The keys the newest contract removed (`preceeds`, replaced by `precedes` at
    /// `chaining_relations::2.0`): not offered, but still known to hover and to a diagnostic,
    /// because a document pinned to an older contract still writes them.
    pub removed: Vec<VocabKey>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VocabKey {
    /// Token written in YAML (`clear`, `T1059`, `G0006`, …).
    pub name: String,
    pub title: Option<String>,
    pub description: Option<String>,
}

/// The scoped vocabularies whose relations may also be written bare, as a shorthand
/// (specifications RFC 0009): their keys are unique across the stages, so the stage tells nothing
/// apart. The scoped value (`sequence::precedes`) is canonical, the one completion offers.
const BARE_SHORTHAND: [&str; 1] = ["chaining_relations"];

/// `M.m` of a contract version (`"2.0"`), for comparing two.
fn contract(value: Option<&toml::Value>) -> Option<(u64, u64)> {
    let (major, minor) = value?.as_str()?.split_once('.')?;
    Some((major.parse().ok()?, minor.parse().ok()?))
}

/// Stage ids a key belongs to: `"tide.vocab.stages"` is a string or an array of them.
pub(crate) fn key_stages(key: &toml::Value) -> Vec<String> {
    match key.get("tide.vocab.stages") {
        Some(toml::Value::String(stage)) => vec![stage.clone()],
        Some(toml::Value::Array(stages)) => stages
            .iter()
            .filter_map(|stage| stage.as_str().map(str::to_string))
            .collect(),
        _ => Vec::new(),
    }
}

pub fn parse_vocab(toml_src: &str) -> Result<Vocab, toml::de::Error> {
    let v: toml::Value = toml::from_str(toml_src)?;
    let field = v
        .get("field")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string();
    let title = v.get("name").and_then(|v| v.as_str()).map(str::to_string);
    let token_field = v.get("key").and_then(|v| v.as_str()).unwrap_or("name");
    // The top-level `scoped` key (RFC 0009) decides when the file has it. Without it, a
    // vocabulary with `[[stages]]` tables scopes its keys: the value written in YAML is
    // `<stage>::<key>` (`Host::Process`, `sequence::precedes`).
    let scoped = v
        .get("scoped")
        .and_then(toml::Value::as_bool)
        .unwrap_or_else(|| {
            v.get("stages")
                .and_then(|v| v.as_array())
                .is_some_and(|stages| stages.iter().any(|stage| stage.is_table()))
        });
    // The newest contract the vocabulary has a key for: a key removed at or before it is gone
    // from that contract (RFC 0003).
    let newest = v
        .get("keys")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|k| contract(k.get("version")))
        .max();
    let is_removed = |key: &toml::Value| {
        contract(key.get("removed")).is_some_and(|removed| newest.is_some_and(|n| removed <= n))
    };
    let expand = |k: &toml::Value| -> Vec<VocabKey> {
        let token = k
            .get(token_field)
            .and_then(|x| x.as_str())
            .or_else(|| k.get("name").and_then(|x| x.as_str()))
            .or_else(|| k.get("id").and_then(|x| x.as_str()));
        let Some(token) = token else {
            return Vec::new();
        };
        let pretty = k.get("name").and_then(|x| x.as_str()).map(str::to_string);
        let description = k
            .get("description")
            .and_then(|d| d.as_str())
            .map(str::to_string);
        let stages = if scoped { key_stages(k) } else { Vec::new() };
        let tokens: Vec<String> = if stages.is_empty() {
            vec![token.to_string()]
        } else {
            stages
                .iter()
                .map(|stage| format!("{stage}::{token}"))
                .collect()
        };
        tokens
            .into_iter()
            .map(|name| VocabKey {
                title: pretty.clone().filter(|p| *p != name),
                name,
                description: description.clone(),
            })
            .collect()
    };
    let all_keys: Vec<&toml::Value> = v
        .get("keys")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .collect();
    let keys = all_keys
        .iter()
        .filter(|k| !is_removed(k))
        .flat_map(|k| expand(k))
        .collect();
    let removed = all_keys
        .iter()
        .filter(|k| is_removed(k))
        .flat_map(|k| expand(k))
        .collect();
    let shorthand = scoped && BARE_SHORTHAND.contains(&field.as_str());
    Ok(Vocab {
        field,
        title,
        scoped,
        shorthand,
        keys,
        removed,
    })
}

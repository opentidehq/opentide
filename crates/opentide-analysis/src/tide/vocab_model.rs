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
    /// the scoped values. A vocabulary can have stages and stay unscoped
    /// (`chaining_relations` groups its relations in stages; they are written bare).
    pub scoped: bool,
    pub keys: Vec<VocabKey>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VocabKey {
    /// Token written in YAML (`clear`, `T1059`, `G0006`, …).
    pub name: String,
    pub title: Option<String>,
    pub description: Option<String>,
}

/// Vocabularies whose `[[stages]]` tables group the keys for display and do not prefix the values,
/// without a top-level `scoped` key to say so (specifications RFC 0009 adds that key; until the
/// bundled files carry it, this list is the exception to the shape rule, #4073). `validate` and
/// the model's pins write `threat.chaining` as a bare relation (`preceeds`): its keys are unique
/// across its stages, so a prefix would tell nothing apart.
const STAGES_THAT_GROUP: [&str; 1] = ["chaining_relations"];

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
    // `<stage>::<key>` (`Host::Process`), because two stages may define the same key; but not
    // one of `STAGES_THAT_GROUP`, whose stages only group.
    let scoped = v
        .get("scoped")
        .and_then(toml::Value::as_bool)
        .unwrap_or_else(|| {
            !STAGES_THAT_GROUP.contains(&field.as_str())
                && v.get("stages")
                    .and_then(|v| v.as_array())
                    .is_some_and(|stages| stages.iter().any(|stage| stage.is_table()))
        });
    let keys = v
        .get("keys")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .flat_map(|k| {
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
        })
        .collect();
    Ok(Vocab {
        field,
        title,
        scoped,
        keys,
    })
}

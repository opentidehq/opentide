//! The rules of a tenant as opentide rule documents: what `opentide generate
//! extract` writes under `Imported/` (UC-4.4b, #834, #1954).
//!
//! The command line lists a tenant's rules through the platform's connector,
//! and these modules turn each listed rule into the opentide rule document,
//! its YAML and its file name. They read no tenant, write no file and print
//! nothing: [`defender`], [`elastic`] and [`sentinel`] hold a platform's conversion, and this module
//! what the platforms share: the file name, the field errors that keep a rule from
//! being imported, and the check that the YAML written loads as a rule.
//! [`plan`] is what an import does with the rules a tenant listed: the files,
//! the skips and the warnings, in order, for the command line to log and write.

pub mod defender;
pub mod elastic;
pub mod plan;
pub mod sentinel;
pub(crate) mod stem;

use opentide_compile::json::{Json, Object};

/// The longest stem [`sanitize_filename`] returns, in bytes: callers add a
/// de-duplicating suffix and `.yaml`, and file systems cap a name at 255.
pub const STEM_LIMIT: usize = 200;

/// `name` as a file name on every system: each character Windows refuses
/// in a file name (`< > : " / \ | ? *`) and each control character is a
/// space, the stem is cut to [`STEM_LIMIT`] bytes at a character boundary,
/// and a reserved Windows device name (`CON`, `NUL`, `COM1`, ..., with any
/// extension) gets a `_` before it.
pub fn sanitize_filename(name: &str) -> String {
    let mut stem: String = name
        .chars()
        .map(|c| {
            if "<>:\"/\\|?*".contains(c) || c.is_control() {
                ' '
            } else {
                c
            }
        })
        .collect();
    stem.truncate(stem.floor_char_boundary(STEM_LIMIT));
    opentide_workspace::lint::device_safe(&stem)
}

/// The first character upper-cased, the rest kept.
pub fn capitalised(text: &str) -> String {
    let mut chars = text.chars();
    chars.next().map_or_else(String::new, |first| {
        first.to_uppercase().chain(chars).collect()
    })
}

/// A field of a listed rule that an import needs, missing (or `null`), or
/// of another type than it reads: the rule is skipped and reported.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldError {
    /// The field, as a dotted path in the listing (`schedule.frequency`).
    pub field: String,
    /// What the field should be (`a string`), none when it is missing.
    pub expected: Option<&'static str>,
}

impl FieldError {
    /// A field that is missing (or `null`).
    #[must_use]
    pub fn missing(field: &str) -> Self {
        Self {
            field: field.to_owned(),
            expected: None,
        }
    }

    /// A field of another type than `expected`.
    #[must_use]
    pub fn not(field: &str, expected: &'static str) -> Self {
        Self {
            field: field.to_owned(),
            expected: Some(expected),
        }
    }

    /// The error of a field read inside `parent` (`parent.field`).
    #[must_use]
    pub fn under(mut self, parent: &str) -> Self {
        self.field = format!("{parent}.{}", self.field);
        self
    }
}

impl std::fmt::Display for FieldError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.expected {
            None => write!(f, "field `{}` is missing", self.field),
            Some(expected) => write!(f, "field `{}` is not {expected}", self.field),
        }
    }
}

impl std::error::Error for FieldError {}

/// The value of `key` in `value`, which `shown` names in an error; `null`
/// counts as missing.
pub fn need<'j>(value: &'j Json, key: &str, shown: &str) -> Result<&'j Json, FieldError> {
    value
        .get(key)
        .filter(|value| !value.is_null())
        .ok_or_else(|| FieldError::missing(shown))
}

/// The string at `key` in `value`.
pub fn need_text<'j>(value: &'j Json, key: &str, shown: &str) -> Result<&'j str, FieldError> {
    need(value, key, shown)?
        .as_str()
        .ok_or_else(|| FieldError::not(shown, "a string"))
}

/// The string at `key` in `value`, when set and not empty.
pub fn optional_text<'j>(
    value: &'j Json,
    key: &str,
    shown: &str,
) -> Result<Option<&'j str>, FieldError> {
    match value.get(key) {
        None | Some(Json::Null) => Ok(None),
        Some(Json::Str(text)) if text.is_empty() => Ok(None),
        Some(Json::Str(text)) => Ok(Some(text)),
        Some(_) => Err(FieldError::not(shown, "a string")),
    }
}

/// The date of an ISO 8601 timestamp (`2026-01-02` of `2026-01-02T03:04:05Z`).
pub fn date(timestamp: &str) -> &str {
    timestamp.split('T').next().unwrap_or_default()
}

/// Whether `text` is a UUID: hyphenated, simple, braced or a `urn:uuid:`
/// ([`opentide_core::ids::parse`]).
pub fn is_uuid(text: &str) -> bool {
    opentide_core::ids::parse(text).is_some()
}

/// Why `document` must not be written: every file written must load as
/// `rule::1.0`. The reason names the first error and counts the others.
pub fn unwritable_reason(
    document: &Object,
    text: &str,
    platform: &str,
    model: &str,
) -> Option<String> {
    let id = document
        .get("metadata")
        .and_then(|metadata| metadata.get("uuid"))
        .map(Json::to_text)
        .unwrap_or_default();
    if !is_uuid(&id) {
        return Some(format!("Kibana rule_id {id:?} is not a UUID"));
    }
    let loaded = opentide_schema::node::load(text).ok()?;
    let root = loaded.root_node()?;
    let mut cx = opentide_schema::from_node::Context::new();
    let _ =
        <opentide_schema::objects::RuleV1_0 as opentide_schema::FromNode>::from_node(root, &mut cx);
    let errors = cx.into_errors();
    // The platform block's errors come first: the block is what the import
    // converted, and what a deploy of the file would refuse.
    let in_block = |error: &&opentide_schema::SchemaError| {
        matches!(
            error.path.as_slice(),
            [
                opentide_schema::PathSegment::Key(first),
                opentide_schema::PathSegment::Key(second),
                ..
            ] if first == "configurations" && second == platform
        )
    };
    let (model, found): (&str, Vec<&opentide_schema::SchemaError>) =
        if errors.iter().any(|error| in_block(&error)) {
            (model, errors.iter().filter(in_block).collect())
        } else {
            ("rule::1.0", errors.iter().collect())
        };
    let first = found.first()?;
    let more = match found.len() {
        1 => String::new(),
        count => format!(" (and {} more)", count - 1),
    };
    Some(format!("does not validate as {model}: {first}{more}"))
}

/// An extracted rule as YAML (#834), written by serde-saphyr's emitter: keys
/// in the importer's order, two-space indents with a list indented under its
/// key, a multi-line string
/// as a `|` block, and every other scalar on one line, never folded.
///
/// # Errors
///
/// The [`YamlError`] of a document the emitter refuses.
pub fn rule_yaml(document: &Object) -> Result<String, YamlError> {
    let options = serde_saphyr::ser_options! {
        indent_step: 2,
        compact_list_indent: false,
        folded_wrap_chars: usize::MAX,
        min_fold_chars: usize::MAX,
    };
    serde_saphyr::to_string_with_options(&Json::Object(document.clone()), options)
        .map_err(YamlError)
}

/// A rule the YAML emitter cannot write.
#[derive(Debug)]
pub struct YamlError(
    /// The emitter's refusal.
    pub serde_saphyr::SerializeError,
);

impl std::fmt::Display for YamlError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "cannot write the rule as YAML: {}", self.0)
    }
}

impl std::error::Error for YamlError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.0)
    }
}

/// `text` as the content of a YAML block scalar (`|`): every line break
/// YAML knows (CR, CRLF, NEL, U+2028, U+2029) an LF, so a lone `\r` cannot
/// end the block and start a key of its own. A character YAML does not
/// allow in a file (a control character, U+FFFE) cannot be written in a
/// block: the rule is not imported, and `field` names why.
///
/// # Errors
/// The [`FieldError`] naming `field` when `text` holds such a character.
pub fn block_text(text: &str, field: &str) -> Result<String, FieldError> {
    // Every YAML line break: wider than `opentide_core::text::universal_newlines`.
    let text = text
        .replace("\r\n", "\n")
        .replace(['\r', '\u{85}', '\u{2028}', '\u{2029}'], "\n");
    let printable = |c: char| {
        matches!(c, '\t' | '\n' | '\u{20}'..='\u{7e}' | '\u{a0}'..='\u{d7ff}' | '\u{e000}'..='\u{fffd}')
            || c >= '\u{10000}'
    };
    if text.chars().all(printable) {
        Ok(text)
    } else {
        Err(FieldError::not(field, "text without control characters"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_names_are_safe_on_every_system() {
        assert_eq!(sanitize_filename("a:b/c?"), "a b c ");
        assert_eq!(sanitize_filename("a\tb\nc\u{7f}d"), "a b c d");
        assert_eq!(
            sanitize_filename("Encoded PowerShell"),
            "Encoded PowerShell"
        );
        assert_eq!(capitalised("deviceId"), "DeviceId");
        let long = "é".repeat(150);
        let cut = sanitize_filename(&long);
        assert!(cut.len() <= STEM_LIMIT && cut.chars().all(|c| c == 'é'));
        assert_eq!(sanitize_filename("CON"), "_CON");
    }
}

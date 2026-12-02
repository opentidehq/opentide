//! Typed schema errors and the stable codes they map to (ADR 0001, "Errors").
//!
//! Every error the model reports is a [`SchemaError`]: a [`ErrorKind`], the
//! path of the value it is about and a message. The kind names the error
//! ([`ErrorKind::name`]: the engine's own codes, [`ExpectedType`] and
//! [`ValueRule`]) and maps to the diagnostic code the CLI prints
//! ([`SchemaError::code`]). A host that reports another vocabulary maps from
//! these codes itself; the engine knows none. The codes are the ones in [`codes`] and the
//! platform constraints' own ([`ErrorKind::Constraint`]); this module adds no
//! other.

use std::collections::BTreeMap;
use std::fmt;

use crate::node::Span;

/// The CLI's codes for schema errors. `schema_validation` is the engine's
/// already ([`opentide_core::codes::SCHEMA_VALIDATION`]). The others are
/// created by the CLI; the language server only relays three of them
/// from the host's configuration checker. `opentide_core::codes::ALL` lists
/// the codes the engine itself emits, each with a description
/// (`codes::describe`), so each of the others moves there with the Rust port
/// that emits it (UC-2.2, #817; UC-1.5, #811).
pub mod codes {
    pub use opentide_core::codes::SCHEMA_VALIDATION;
    /// An object file that is not YAML (`loading/`).
    pub const YAML_PARSE: &str = "yaml_parse";
    /// A configuration file that is not TOML.
    pub const CONFIG_PARSE: &str = "config_parse";
    /// A required configuration key is missing.
    pub const MISSING_FIELD: &str = "missing_field";
    /// A configuration key the model does not declare.
    pub const UNKNOWN_KEY: &str = "unknown_key";
    /// An object with no `metadata.schema`.
    pub const SCHEMA_MISSING: &str = "schema_missing";
}

/// Where a model is read from. The same error maps to a different
/// diagnostic code for an object file than for a configuration file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Surface {
    /// A Tide object (`objects/**/*.yaml`): a syntax error is `yaml_parse`,
    /// a platform constraint its own code, and every other error
    /// `schema_validation`.
    Object,
    /// A configuration file (`configurations/*.toml`): a syntax error is
    /// `config_parse`, a missing key is `missing_field`, an unknown key
    /// `unknown_key`, a platform constraint its own code, and every other
    /// error `schema_validation`.
    Configuration,
}

/// What a value was expected to be, when it is not: the closed set
/// [`ErrorKind::InvalidType`] reports. [`ExpectedType::code`] is the
/// engine's own code for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ExpectedType {
    /// A boolean (`expected_bool`).
    Bool,
    /// A mapping (`expected_mapping`).
    Mapping,
    /// A number (`expected_number`).
    Number,
    /// An integer (`expected_integer`).
    Integer,
    /// A string that does not read as an integer (`unparsable_integer`).
    IntegerText,
    /// A mapping key that cannot be one (`invalid_mapping_key`).
    MappingKey,
    /// An instance of a named class (`expected_instance`).
    Instance,
    /// A list (`expected_list`).
    List,
    /// A model: a mapping, or an instance of it (`expected_model`).
    Model,
    /// A string (`expected_string`).
    String,
    /// A string of valid Unicode text (`invalid_unicode_string`).
    UnicodeString,
    /// A value that fits none of the variants of a union
    /// (`no_matching_variant`).
    Variant,
    /// A list of vocabulary names (`vocab_list_type`).
    VocabList,
}

impl ExpectedType {
    /// Every type, in code order.
    pub const ALL: &'static [Self] = &[
        Self::Bool,
        Self::Mapping,
        Self::Number,
        Self::Integer,
        Self::IntegerText,
        Self::MappingKey,
        Self::Instance,
        Self::List,
        Self::Model,
        Self::String,
        Self::UnicodeString,
        Self::Variant,
        Self::VocabList,
    ];

    /// The engine's code for the type.
    pub const fn code(self) -> &'static str {
        match self {
            Self::Bool => "expected_bool",
            Self::Mapping => "expected_mapping",
            Self::Number => "expected_number",
            Self::Integer => "expected_integer",
            Self::IntegerText => "unparsable_integer",
            Self::MappingKey => "invalid_mapping_key",
            Self::Instance => "expected_instance",
            Self::List => "expected_list",
            Self::Model => "expected_model",
            Self::String => "expected_string",
            Self::UnicodeString => "invalid_unicode_string",
            Self::Variant => "no_matching_variant",
            Self::VocabList => "vocab_list_type",
        }
    }
}

impl fmt::Display for ExpectedType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

/// The rule a value of the right type breaks: the closed set
/// [`ErrorKind::InvalidValue`] reports. [`ValueRule::code`] is the engine's
/// own code for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ValueRule {
    /// A validator's refusal in free text (`invalid_value`).
    Invalid,
    /// A value that is not one of the literals a field allows
    /// (`not_a_literal`).
    NotLiteral,
    /// A value that is not a member of an enumeration (`not_a_member`).
    NotMember,
    /// A list shorter than its minimum (`too_few_items`).
    TooFewItems,
    /// A string shorter than its minimum (`text_too_short`).
    TextTooShort,
    /// A number that is not greater than its bound (`not_greater`).
    NotGreater,
    /// A number below its minimum (`below_minimum`).
    BelowMinimum,
    /// A string that does not match its pattern (`pattern_mismatch`).
    PatternMismatch,
    /// Several vocabulary names packed into one string
    /// (`vocab_packed_names`).
    PackedNames,
    /// A vocabulary's names laid out wrongly (`vocab_list_type`).
    VocabList,
    /// An input nested deeper than the conversion reads (`input_too_deep`).
    TooDeep,
    /// An integer outside 64 bits (`integer_out_of_range`).
    IntegerOutOfRange,
    /// An ATT&CK id Sentinel does not accept (`sentinel_attack_technique`).
    SentinelTechnique,
}

impl ValueRule {
    /// Every rule, in code order.
    pub const ALL: &'static [Self] = &[
        Self::Invalid,
        Self::NotLiteral,
        Self::NotMember,
        Self::TooFewItems,
        Self::TextTooShort,
        Self::NotGreater,
        Self::BelowMinimum,
        Self::PatternMismatch,
        Self::PackedNames,
        Self::VocabList,
        Self::TooDeep,
        Self::IntegerOutOfRange,
        Self::SentinelTechnique,
    ];

    /// The engine's code for the rule.
    pub const fn code(self) -> &'static str {
        match self {
            Self::Invalid => "invalid_value",
            Self::NotLiteral => "not_a_literal",
            Self::NotMember => "not_a_member",
            Self::TooFewItems => "too_few_items",
            Self::TextTooShort => "text_too_short",
            Self::NotGreater => "not_greater",
            Self::BelowMinimum => "below_minimum",
            Self::PatternMismatch => "pattern_mismatch",
            Self::PackedNames => "vocab_packed_names",
            Self::VocabList => "vocab_list_type",
            Self::TooDeep => "input_too_deep",
            Self::IntegerOutOfRange => "integer_out_of_range",
            Self::SentinelTechnique => "sentinel_attack_technique",
        }
    }
}

impl fmt::Display for ValueRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

/// The kind of a schema error, one per code the model raises.
///
/// The structural conversion (UC-1.2, #808, [`crate::from_node`]) reports
/// `Missing`, `UnknownKey`, and `InvalidType` / `InvalidValue` with their
/// type or rule, and `Limit` when it stops. [`ErrorKind::name`] is the
/// engine's own code for each.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ErrorKind {
    /// The document does not parse: `yaml_parse` for an object file,
    /// `config_parse` for a configuration file.
    Syntax,
    /// A required key is absent: `missing_field`.
    Missing,
    /// A key the model does not declare, on a closed model: `unknown_key`.
    UnknownKey,
    /// A value of the wrong type: which one was expected.
    InvalidType(ExpectedType),
    /// A value of the right type that a constraint or a custom validator
    /// rejects: the rule it breaks.
    InvalidValue(ValueRule),
    /// A platform block's constraint, reported by its own code at the path
    /// the platform's specification fixes for it (exabeam-1.0, graylog-1.0,
    /// bitdefender-1.0). Its name is the code itself, and
    /// [`SchemaError::code`] reports it as the finding's code on every
    /// surface.
    Constraint(&'static str),
    /// The conversion stopped: the document produced more work than
    /// [`crate::from_node::BUDGET`] allows (a tree of aliases nested to
    /// billions of nodes). Not a validation error: it has no
    /// [`name`](ErrorKind::name).
    Limit,
}

impl ErrorKind {
    /// Whether the value is of the right type but outside a closed set: a
    /// literal or an enumeration that does not hold it, as opposed to a
    /// value a constraint or a check refuses.
    pub fn refuses_a_closed_set(self) -> bool {
        matches!(
            self,
            Self::InvalidValue(ValueRule::NotLiteral | ValueRule::NotMember)
        )
    }

    /// Whether the error is about how a vocabulary's names are laid out
    /// (not a list, or several names packed into one): a suggestion would
    /// recommend dropping the other names.
    pub fn is_vocabulary_layout(self) -> bool {
        matches!(
            self,
            Self::InvalidType(ExpectedType::VocabList)
                | Self::InvalidValue(ValueRule::VocabList | ValueRule::PackedNames)
        )
    }

    /// The engine's code for this kind, or `None` for [`ErrorKind::Syntax`]
    /// and [`ErrorKind::Limit`]: the loader reports those before validation
    /// runs.
    pub const fn name(self) -> Option<&'static str> {
        match self {
            Self::Syntax | Self::Limit => None,
            Self::Missing => Some(codes::MISSING_FIELD),
            Self::UnknownKey => Some(codes::UNKNOWN_KEY),
            Self::InvalidType(expected) => Some(expected.code()),
            Self::InvalidValue(rule) => Some(rule.code()),
            Self::Constraint(code) => Some(code),
        }
    }
}

/// One step of the path to the value an error is about: a key or a list
/// index.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PathSegment {
    /// A mapping key (the serialised name, `schema`, not `schema_id`).
    Key(String),
    /// A position in a sequence, from 0.
    Index(usize),
}

impl fmt::Display for PathSegment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Key(key) => f.write_str(key),
            Self::Index(index) => write!(f, "{index}"),
        }
    }
}

/// A schema error: what is wrong, where, and the message to print.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{}: {message}", display_path(path))]
#[non_exhaustive]
pub struct SchemaError {
    /// What is wrong.
    pub kind: ErrorKind,
    /// The path from the document root to the value, empty for the document.
    pub path: Vec<PathSegment>,
    /// The message.
    pub message: String,
    /// Where the CLI points for it, when the error came
    /// from a document: [`crate::node::Document::span`].
    pub span: Option<Span>,
    /// The finding's `yaml_line` (0-based):
    /// [`crate::node::Document::yaml_line`].
    pub yaml_line: Option<usize>,
    /// The value the error is about, when it is a string.
    /// `opentide validate` reads it for references and vocabulary values, which are strings.
    pub input: Option<String>,
    /// What the message is about, each value as text
    /// (`class_name`, `expected`, `field`, `value`, `error`).
    pub context: BTreeMap<String, String>,
    /// The codes a coded before-validator found (`HarfangLabConfig
    /// validation failed with code(s): yara_include`), sorted and
    /// distinct; empty for every other error. The message names them too,
    /// but a caller reads them here, never out of the message.
    pub codes: Vec<&'static str>,
}

impl SchemaError {
    /// An error of `kind` at `path`.
    pub fn new(kind: ErrorKind, path: Vec<PathSegment>, message: impl Into<String>) -> Self {
        Self {
            kind,
            path,
            message: message.into(),
            span: None,
            yaml_line: None,
            input: None,
            context: BTreeMap::new(),
            codes: Vec::new(),
        }
    }

    /// The diagnostic code the CLI prints for this error on `surface`: one of
    /// `yaml_parse`, `config_parse`, `schema_validation`, `missing_field` and
    /// `unknown_key`, or a platform constraint's own code
    /// ([`ErrorKind::Constraint`]). [`Surface`] lists which kind gives which.
    pub const fn code(&self, surface: Surface) -> &'static str {
        match (self.kind, surface) {
            (ErrorKind::Syntax, Surface::Object) => codes::YAML_PARSE,
            (ErrorKind::Syntax, Surface::Configuration) => codes::CONFIG_PARSE,
            (ErrorKind::Missing, Surface::Configuration) => codes::MISSING_FIELD,
            (ErrorKind::UnknownKey, Surface::Configuration) => codes::UNKNOWN_KEY,
            (ErrorKind::Constraint(code), _) => code,
            _ => codes::SCHEMA_VALIDATION,
        }
    }

    /// The path as the findings' `field_path`: keys and indexes as strings.
    pub fn field_path(&self) -> Vec<String> {
        self.path.iter().map(ToString::to_string).collect()
    }
}

fn display_path(path: &[PathSegment]) -> String {
    if path.is_empty() {
        return "<document>".to_owned();
    }
    path.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(kind: ErrorKind) -> SchemaError {
        SchemaError::new(
            kind,
            vec![PathSegment::Key("examples".into()), PathSegment::Index(0)],
            "m",
        )
    }

    /// What a caller asks of a kind instead of reading its name.
    #[test]
    fn a_kind_answers_what_callers_ask_of_it() {
        for rule in [ValueRule::NotLiteral, ValueRule::NotMember] {
            assert!(
                ErrorKind::InvalidValue(rule).refuses_a_closed_set(),
                "{rule}"
            );
        }
        for kind in [
            ErrorKind::InvalidValue(ValueRule::Invalid),
            ErrorKind::InvalidValue(ValueRule::TooFewItems),
            ErrorKind::Constraint("not_a_member"),
            ErrorKind::Missing,
            ErrorKind::UnknownKey,
        ] {
            assert!(!kind.refuses_a_closed_set(), "{kind:?}");
        }
        for kind in [
            ErrorKind::InvalidValue(ValueRule::VocabList),
            ErrorKind::InvalidValue(ValueRule::PackedNames),
            ErrorKind::InvalidType(ExpectedType::VocabList),
        ] {
            assert!(kind.is_vocabulary_layout(), "{kind:?}");
        }
        for kind in [
            ErrorKind::InvalidValue(ValueRule::Invalid),
            ErrorKind::InvalidType(ExpectedType::List),
            ErrorKind::Constraint("vocab_list_type"),
            ErrorKind::Missing,
        ] {
            assert!(!kind.is_vocabulary_layout(), "{kind:?}");
        }
    }

    #[test]
    fn object_errors_are_schema_validation_except_syntax() {
        assert_eq!(at(ErrorKind::Syntax).code(Surface::Object), "yaml_parse");
        for kind in [
            ErrorKind::Missing,
            ErrorKind::UnknownKey,
            ErrorKind::InvalidType(ExpectedType::String),
            ErrorKind::InvalidValue(ValueRule::Invalid),
        ] {
            assert_eq!(at(kind).code(Surface::Object), "schema_validation");
        }
    }

    #[test]
    fn a_constraint_is_reported_under_its_code() {
        let error = at(ErrorKind::Constraint("graylog_schedule"));
        assert_eq!(error.code(Surface::Object), "graylog_schedule");
        assert_eq!(error.code(Surface::Configuration), "graylog_schedule");
        assert_eq!(
            ErrorKind::Constraint("graylog_schedule").name(),
            Some("graylog_schedule")
        );
    }

    #[test]
    fn configuration_errors_follow_the_configuration_surface() {
        let codes = [
            (ErrorKind::Syntax, "config_parse"),
            (ErrorKind::Missing, "missing_field"),
            (ErrorKind::UnknownKey, "unknown_key"),
            (
                ErrorKind::InvalidType(ExpectedType::Integer),
                "schema_validation",
            ),
            (
                ErrorKind::InvalidValue(ValueRule::NotLiteral),
                "schema_validation",
            ),
        ];
        for (kind, code) in codes {
            assert_eq!(at(kind).code(Surface::Configuration), code, "{kind:?}");
        }
    }

    /// The engine's codes are a stable vocabulary: each is one snake_case
    /// word group, none repeats, and a host that maps them finds each once.
    #[test]
    fn the_codes_are_distinct_snake_case_names() {
        let mut names: Vec<&str> = ExpectedType::ALL.iter().map(|t| t.code()).collect();
        names.extend(ValueRule::ALL.iter().map(|rule| rule.code()));
        for name in &names {
            assert!(
                name.bytes().all(|b| b.is_ascii_lowercase() || b == b'_'),
                "{name}"
            );
        }
        for kind in ExpectedType::ALL {
            assert_eq!(kind.to_string(), kind.code());
        }
        for rule in ValueRule::ALL {
            assert_eq!(rule.to_string(), rule.code());
        }
        // `vocab_list_type` names a wrong type and a wrong layout alike.
        let mut distinct = names.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), names.len() - 1, "{names:?}");
    }

    #[test]
    fn each_error_kind_has_its_machine_readable_name() {
        assert_eq!(ErrorKind::Syntax.name(), None);
        assert_eq!(ErrorKind::Limit.name(), None);
        assert_eq!(ErrorKind::Missing.name(), Some("missing_field"));
        assert_eq!(ErrorKind::UnknownKey.name(), Some("unknown_key"));
        assert_eq!(
            ErrorKind::InvalidType(ExpectedType::List).name(),
            Some("expected_list")
        );
        assert_eq!(
            ErrorKind::InvalidValue(ValueRule::Invalid).name(),
            Some("invalid_value")
        );
    }

    #[test]
    fn a_platform_constraint_is_reported_as_its_code() {
        let error = at(ErrorKind::Constraint("bitdefender_target"));
        assert_eq!(error.code(Surface::Object), "bitdefender_target");
        assert_eq!(error.kind.name(), Some("bitdefender_target"));
    }

    #[test]
    fn field_path_and_display() {
        let error = at(ErrorKind::Missing);
        assert_eq!(error.field_path(), ["examples", "0"]);
        assert_eq!(error.to_string(), "examples.0: m");
        let root = SchemaError::new(ErrorKind::Syntax, vec![], "bad");
        assert_eq!(root.to_string(), "<document>: bad");
    }
}

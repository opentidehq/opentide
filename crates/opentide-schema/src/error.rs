//! Typed schema errors and the stable codes they map to (ADR 0001, "Errors").
//!
//! Every error the model reports is a [`SchemaError`]: a [`ErrorKind`], the
//! path of the value it is about and a message. The kind names the error's
//! `type` ([`ErrorKind::pydantic_type`], pydantic-core's vocabulary), which
//! the SDK's `ValidationError.errors()` reports, and maps to the diagnostic
//! code the CLI prints
//! ([`SchemaError::code`]). The codes are the ones in [`codes`] and the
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
    /// `config_parse`, `missing` is `missing_field`, `extra_forbidden`
    /// `unknown_key`, a platform constraint its own code, and every other
    /// error `schema_validation`.
    Configuration,
}

/// The error `type` of a value of the wrong type, in pydantic-core's
/// vocabulary: the closed set [`ErrorKind::InvalidType`] reports.
/// [`PydanticType::as_str`] is the `type` `ValidationError.errors()` shows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum PydanticType {
    /// `bool_type`.
    BoolType,
    /// `dict_type`.
    DictType,
    /// `enum`.
    Enum,
    /// `float_type`.
    FloatType,
    /// `int_parsing`.
    IntParsing,
    /// `int_type`.
    IntType,
    /// `invalid_key`.
    InvalidKey,
    /// `is_instance_of`.
    IsInstanceOf,
    /// `list_type`.
    ListType,
    /// `model_type`.
    ModelType,
    /// `string_type`.
    StringType,
    /// `string_unicode`.
    StringUnicode,
    /// `union_type`.
    UnionType,
    /// `vocab_list_type`.
    VocabListType,
}

impl PydanticType {
    /// Every type, in name order.
    pub const ALL: &'static [Self] = &[
        Self::BoolType,
        Self::DictType,
        Self::Enum,
        Self::FloatType,
        Self::IntParsing,
        Self::IntType,
        Self::InvalidKey,
        Self::IsInstanceOf,
        Self::ListType,
        Self::ModelType,
        Self::StringType,
        Self::StringUnicode,
        Self::UnionType,
        Self::VocabListType,
    ];

    /// The error `type` as pydantic-core names it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BoolType => "bool_type",
            Self::DictType => "dict_type",
            Self::Enum => "enum",
            Self::FloatType => "float_type",
            Self::IntParsing => "int_parsing",
            Self::IntType => "int_type",
            Self::InvalidKey => "invalid_key",
            Self::IsInstanceOf => "is_instance_of",
            Self::ListType => "list_type",
            Self::ModelType => "model_type",
            Self::StringType => "string_type",
            Self::StringUnicode => "string_unicode",
            Self::UnionType => "union_type",
            Self::VocabListType => "vocab_list_type",
        }
    }
}

impl fmt::Display for PydanticType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The kind of a schema error, one per error `type` the model raises.
///
/// The structural conversion (UC-1.2, #808, [`crate::from_node`]) reports
/// `Missing`, `UnknownKey`, and `InvalidType` / `InvalidValue` with their
/// `type` (`string_type`, `int_parsing`, `model_type`, `invalid_key`,
/// `literal_error`, `enum`, `vocab_list_type`, …), and `Limit` when it stops.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ErrorKind {
    /// The document does not parse: `yaml_parse` for an object file,
    /// `config_parse` for a configuration file.
    Syntax,
    /// A required key is absent: `type` `missing`.
    Missing,
    /// A key the model does not declare, on a closed model
    /// (`extra="forbid"`): `type` `extra_forbidden`.
    UnknownKey,
    /// A value of the wrong type, with its exact `type`: `string_type`,
    /// `int_type`, `list_type`, `model_type`, …
    InvalidType(PydanticType),
    /// A value of the right type that a constraint or a custom validator
    /// rejects, with its exact `type`: `value_error`, `literal_error`,
    /// `greater_than_equal`, …
    InvalidValue(&'static str),
    /// A platform block's constraint, reported by its own code at the path
    /// the platform's specification fixes for it (exabeam-1.0, graylog-1.0,
    /// bitdefender-1.0). Its error `type` is the code itself, and
    /// [`SchemaError::code`] reports it as the finding's code on every
    /// surface.
    Constraint(&'static str),
    /// The conversion stopped: the document produced more work than
    /// [`crate::from_node::BUDGET`] allows (a tree of aliases nested to
    /// billions of nodes). Not a validation error: it has no `type`
    /// ([`ErrorKind::pydantic_type`] is `None`).
    Limit,
}

/// The error `type`s that say a name list is laid out wrongly: not a list of
/// names, or several names packed into one with `;`.
const VOCABULARY_LAYOUT: [&str; 2] = ["vocab_list_type", "vocab_packed_names"];

impl ErrorKind {
    /// Whether the value is of the right type but outside a closed set: a
    /// literal or an enumeration that does not hold it (`literal_error`,
    /// `enum`), as opposed to a value a constraint or a check refuses.
    pub fn refuses_a_closed_set(self) -> bool {
        matches!(self, Self::InvalidValue("literal_error" | "enum"))
    }

    /// Whether the error is about how a vocabulary's names are laid out
    /// (`vocab_list_type`, `vocab_packed_names`): a suggestion would
    /// recommend dropping the other names.
    pub fn is_vocabulary_layout(self) -> bool {
        match self {
            Self::InvalidType(kind) => kind == PydanticType::VocabListType,
            Self::InvalidValue(kind) => VOCABULARY_LAYOUT.contains(&kind),
            _ => false,
        }
    }

    /// The error `type` for this kind, as `ValidationError.errors()` reports
    /// it, or `None` for [`ErrorKind::Syntax`] and [`ErrorKind::Limit`]: the
    /// loader reports those before validation runs.
    pub const fn pydantic_type(self) -> Option<&'static str> {
        match self {
            Self::Syntax | Self::Limit => None,
            Self::Missing => Some("missing"),
            Self::UnknownKey => Some("extra_forbidden"),
            Self::InvalidType(pydantic) => Some(pydantic.as_str()),
            Self::InvalidValue(pydantic) | Self::Constraint(pydantic) => Some(pydantic),
        }
    }
}

/// One step of the path to the value an error is about: a key or a list
/// index, as `ValidationError.errors()` holds them in `loc`.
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
    /// The message, in pydantic-core's wording for the errors it names.
    pub message: String,
    /// Where the CLI points for it, when the error came
    /// from a document: [`crate::node::Document::span`].
    pub span: Option<Span>,
    /// The finding's `yaml_line` (0-based):
    /// [`crate::node::Document::yaml_line`].
    pub yaml_line: Option<usize>,
    /// The `input` of `ValidationError.errors()`, when it is a string.
    /// `opentide validate` reads it for references and vocabulary values, which are strings.
    pub input: Option<String>,
    /// The `ctx` of `ValidationError.errors()`, each value as text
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

    /// What a caller asks of a kind instead of reading its `type` text.
    #[test]
    fn a_kind_answers_what_callers_ask_of_it() {
        for kind in ["literal_error", "enum"] {
            assert!(
                ErrorKind::InvalidValue(kind).refuses_a_closed_set(),
                "{kind}"
            );
        }
        for kind in [
            ErrorKind::InvalidValue("value_error"),
            ErrorKind::InvalidValue("too_short"),
            ErrorKind::InvalidType(PydanticType::Enum),
            ErrorKind::Constraint("enum"),
            ErrorKind::Missing,
            ErrorKind::UnknownKey,
        ] {
            assert!(!kind.refuses_a_closed_set(), "{kind:?}");
        }
        for kind in [
            ErrorKind::InvalidValue("vocab_list_type"),
            ErrorKind::InvalidValue("vocab_packed_names"),
            ErrorKind::InvalidType(PydanticType::VocabListType),
        ] {
            assert!(kind.is_vocabulary_layout(), "{kind:?}");
        }
        for kind in [
            ErrorKind::InvalidValue("value_error"),
            ErrorKind::InvalidType(PydanticType::ListType),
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
            ErrorKind::InvalidType(PydanticType::StringType),
            ErrorKind::InvalidValue("value_error"),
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
            ErrorKind::Constraint("graylog_schedule").pydantic_type(),
            Some("graylog_schedule")
        );
    }

    #[test]
    fn configuration_errors_follow_configuration_py() {
        let codes = [
            (ErrorKind::Syntax, "config_parse"),
            (ErrorKind::Missing, "missing_field"),
            (ErrorKind::UnknownKey, "unknown_key"),
            (
                ErrorKind::InvalidType(PydanticType::IntType),
                "schema_validation",
            ),
            (
                ErrorKind::InvalidValue("literal_error"),
                "schema_validation",
            ),
        ];
        for (kind, code) in codes {
            assert_eq!(at(kind).code(Surface::Configuration), code, "{kind:?}");
        }
    }

    /// #1950: `InvalidType` takes a closed enum; its names are the `type`s
    /// `ValidationError.errors()` has always reported, byte for byte.
    #[test]
    fn a_pydantic_type_maps_back_to_its_exact_name() {
        let names: Vec<&str> = PydanticType::ALL.iter().map(|t| t.as_str()).collect();
        assert_eq!(
            names,
            [
                "bool_type",
                "dict_type",
                "enum",
                "float_type",
                "int_parsing",
                "int_type",
                "invalid_key",
                "is_instance_of",
                "list_type",
                "model_type",
                "string_type",
                "string_unicode",
                "union_type",
                "vocab_list_type",
            ]
        );
        for &kind in PydanticType::ALL {
            assert_eq!(kind.to_string(), kind.as_str());
            assert_eq!(
                ErrorKind::InvalidType(kind).pydantic_type(),
                Some(kind.as_str())
            );
        }
    }

    #[test]
    fn each_error_kind_has_its_machine_readable_type() {
        assert_eq!(ErrorKind::Syntax.pydantic_type(), None);
        assert_eq!(ErrorKind::Limit.pydantic_type(), None);
        assert_eq!(ErrorKind::Missing.pydantic_type(), Some("missing"));
        assert_eq!(
            ErrorKind::UnknownKey.pydantic_type(),
            Some("extra_forbidden")
        );
        assert_eq!(
            ErrorKind::InvalidType(PydanticType::ListType).pydantic_type(),
            Some("list_type")
        );
        assert_eq!(
            ErrorKind::InvalidValue("value_error").pydantic_type(),
            Some("value_error")
        );
    }

    #[test]
    fn a_platform_constraint_is_reported_as_its_code() {
        let error = at(ErrorKind::Constraint("bitdefender_target"));
        assert_eq!(error.code(Surface::Object), "bitdefender_target");
        assert_eq!(error.kind.pydantic_type(), Some("bitdefender_target"));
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

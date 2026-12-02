//! The Python binding layer of the model crate (UC-1.9, #815; ADR 0011).
//!
//! `classes` (feature `python`) is the PyO3 surface: every model as a frozen
//! Python class with the SDK's methods. This file holds the one thing that
//! belongs to the SDK's vocabulary and not the engine's: the table from the
//! engine's error codes ([`ErrorKind::name`], [`ExpectedType`],
//! [`ValueRule`]) to the `type` that the SDK's `ValidationError.errors()`
//! reports, which is pydantic-core's name for the same error. The SDK keeps
//! those names so that code written against Pydantic's `ValidationError`
//! keeps working; the engine, the CLI, the language server and MCP report the
//! engine's codes. [`sdk_error_type`] is the only such table; nothing else in
//! the workspace spells a pydantic-core error type.
//!
//! The table is pure Rust, so the tests that hold the conversion to the
//! recorded results of the earlier models (`tests/oracle/`) read it without
//! the `python` feature.

use crate::error::{ErrorKind, ExpectedType, ValueRule};

#[cfg(feature = "python")]
mod classes;
#[cfg(feature = "python")]
pub use classes::*;

/// The pydantic-core error `type` the SDK reports for `kind`, or `None` for
/// [`ErrorKind::Syntax`] and [`ErrorKind::Limit`] (the loader reports those
/// before validation runs). A platform constraint's code is its own `type`.
pub const fn sdk_error_type(kind: ErrorKind) -> Option<&'static str> {
    Some(match kind {
        ErrorKind::Syntax | ErrorKind::Limit => return None,
        ErrorKind::Missing => "missing",
        ErrorKind::UnknownKey => "extra_forbidden",
        ErrorKind::InvalidType(expected) => match expected {
            ExpectedType::Bool => "bool_type",
            ExpectedType::Mapping => "dict_type",
            ExpectedType::Number => "float_type",
            ExpectedType::Integer => "int_type",
            ExpectedType::IntegerText => "int_parsing",
            ExpectedType::MappingKey => "invalid_key",
            ExpectedType::Instance => "is_instance_of",
            ExpectedType::List => "list_type",
            ExpectedType::Model => "model_type",
            ExpectedType::String => "string_type",
            ExpectedType::UnicodeString => "string_unicode",
            ExpectedType::Variant => "union_type",
            ExpectedType::VocabList => "vocab_list_type",
        },
        ErrorKind::InvalidValue(rule) => match rule {
            ValueRule::Invalid => "value_error",
            ValueRule::NotLiteral => "literal_error",
            ValueRule::NotMember => "enum",
            ValueRule::TooFewItems => "too_short",
            ValueRule::TextTooShort => "string_too_short",
            ValueRule::NotGreater => "greater_than",
            ValueRule::BelowMinimum => "greater_than_equal",
            ValueRule::PatternMismatch => "string_pattern_mismatch",
            ValueRule::PackedNames => "vocab_packed_names",
            ValueRule::VocabList => "vocab_list_type",
            ValueRule::TooDeep => "recursion_loop",
            ValueRule::IntegerOutOfRange => "int_parsing_size",
            ValueRule::SentinelTechnique => "sentinel_attack_technique",
        },
        ErrorKind::Constraint(code) => code,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The names `ValidationError.errors()` has always reported, byte for
    /// byte, one per engine code.
    #[test]
    fn every_engine_code_maps_to_its_exact_pydantic_core_type() {
        let types: Vec<&str> = ExpectedType::ALL
            .iter()
            .filter_map(|&t| sdk_error_type(ErrorKind::InvalidType(t)))
            .collect();
        assert_eq!(
            types,
            [
                "bool_type",
                "dict_type",
                "float_type",
                "int_type",
                "int_parsing",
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
        let rules: Vec<&str> = ValueRule::ALL
            .iter()
            .filter_map(|&r| sdk_error_type(ErrorKind::InvalidValue(r)))
            .collect();
        assert_eq!(
            rules,
            [
                "value_error",
                "literal_error",
                "enum",
                "too_short",
                "string_too_short",
                "greater_than",
                "greater_than_equal",
                "string_pattern_mismatch",
                "vocab_packed_names",
                "vocab_list_type",
                "recursion_loop",
                "int_parsing_size",
                "sentinel_attack_technique",
            ]
        );
    }

    #[test]
    fn a_key_error_and_a_constraint_keep_their_names() {
        assert_eq!(sdk_error_type(ErrorKind::Syntax), None);
        assert_eq!(sdk_error_type(ErrorKind::Limit), None);
        assert_eq!(sdk_error_type(ErrorKind::Missing), Some("missing"));
        assert_eq!(
            sdk_error_type(ErrorKind::UnknownKey),
            Some("extra_forbidden")
        );
        assert_eq!(
            sdk_error_type(ErrorKind::Constraint("graylog_schedule")),
            Some("graylog_schedule")
        );
    }
}

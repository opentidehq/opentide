//! The names the retired Pydantic models' recordings (`tests/oracle/`) give
//! each error: pydantic-core's `type` for the engine's error codes. A test
//! helper, never the product's: the one table the Python SDK reports is
//! `bindings/python/src/models/error_types.rs`, and that crate's tests hold the
//! two equal.

use opentide_schema::error::{ErrorKind, ExpectedType, ValueRule};

/// The pydantic-core error `type` the SDK reports for `kind`, or `None` for
/// [`ErrorKind::Syntax`] and [`ErrorKind::Limit`] (the loader reports those
/// before validation runs). A platform constraint's code is its own `type`.
#[allow(
    unreachable_patterns,
    reason = "the enums are non_exhaustive: the wildcard arms are needed where this file is a test crate, and unreachable in the lib's own tests"
)]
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
            // A code added after this table: its own name, until it has a row
            // (the test below lists every current code).
            other => other.code(),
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
            other => other.code(),
        },
        ErrorKind::Constraint(code) => code,
        other => return other.name(),
    })
}

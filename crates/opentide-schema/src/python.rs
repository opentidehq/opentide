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
//! The messages are mapped the same way: [`sdk_message`] gives the text
//! pydantic-core writes for the errors whose engine message is one of
//! [`crate::from_node::messages`], and the engine's own message for the rest.
//!
//! The table is pure Rust, so the tests that hold the conversion to the
//! recorded results of the earlier models (`tests/oracle/`) read it without
//! the `python` feature.

use crate::error::{ErrorKind, ExpectedType, SchemaError, ValueRule};
use crate::from_node::messages;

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

/// The values an error expected (`"a", "b" or "c"`, `false, "a" or "b"`), as
/// pydantic-core prints them: single-quoted, with `False` and `True`.
/// `True`.
fn python_literals(expected: &str) -> String {
    let text = expected.replace('"', "'");
    for (word, python) in [("false", "False"), ("true", "True")] {
        if let Some(rest) = text.strip_prefix(word)
            && (rest.is_empty() || rest.starts_with([',', ' ']))
        {
            return format!("{python}{rest}");
        }
    }
    text
}

/// The `msg` the SDK's `ValidationError.errors()` reports for `error`:
/// pydantic-core's wording for an error the engine words with one of its
/// [`messages`] (the variable parts read back from `error.context`), and the
/// engine's message as it is for every other (a validator's own text, a
/// platform constraint, a union's `expected ...`).
pub fn sdk_message(error: &SchemaError) -> String {
    let message = error.message.as_str();
    let context = |key: &str| error.context.get(key).map(String::as_str);
    let fixed = |engine: &str, sdk: &str| (message == engine).then(|| sdk.to_owned());
    let sdk = match error.kind {
        ErrorKind::Missing => fixed(messages::FIELD_REQUIRED, "Field required"),
        ErrorKind::UnknownKey => fixed(messages::EXTRA_FORBIDDEN, "Extra inputs are not permitted"),
        ErrorKind::InvalidType(expected) => match expected {
            ExpectedType::String => fixed(messages::STRING_TYPE, "Input should be a valid string"),
            ExpectedType::Integer => fixed(messages::INT_TYPE, "Input should be a valid integer"),
            ExpectedType::Number => fixed(messages::FLOAT_TYPE, "Input should be a valid number"),
            ExpectedType::Bool => fixed(messages::BOOL_TYPE, "Input should be a valid boolean"),
            ExpectedType::List => fixed(messages::LIST_TYPE, "Input should be a valid list"),
            ExpectedType::Mapping => {
                fixed(messages::DICT_TYPE, "Input should be a valid dictionary")
            }
            ExpectedType::MappingKey => fixed(messages::INVALID_KEY, "Keys should be strings"),
            ExpectedType::IntegerText => fixed(
                messages::INT_TEXT,
                "Input should be a valid integer, unable to parse string as an integer",
            ),
            ExpectedType::Model => context("class_name")
                .filter(|class| message == messages::model_type(class))
                .map(|class| format!("Input should be a valid dictionary or instance of {class}")),
            ExpectedType::Instance => context("class")
                .filter(|class| message == messages::instance_of(class))
                .map(|class| format!("Input should be an instance of {class}")),
            _ => None,
        },
        ErrorKind::InvalidValue(rule) => match rule {
            ValueRule::NotLiteral | ValueRule::NotMember => context("expected")
                .filter(|expected| message == messages::expected_value(expected))
                .map(|expected| format!("Input should be {}", python_literals(expected))),
            ValueRule::TooFewItems => {
                let found = context("actual_length")
                    .and_then(|length| length.parse().ok())
                    .unwrap_or(0);
                (message == messages::at_least_one_item(found)).then(|| {
                    format!("List should have at least 1 item after validation, not {found}")
                })
            }
            ValueRule::TextTooShort => fixed(
                messages::NOT_EMPTY,
                "String should have at least 1 character",
            ),
            ValueRule::NotGreater => fixed(messages::ABOVE_ZERO, "Input should be greater than 0"),
            ValueRule::BelowMinimum => fixed(
                messages::ZERO_OR_MORE,
                "Input should be greater than or equal to 0",
            ),
            ValueRule::PatternMismatch => context("pattern")
                .filter(|pattern| message == messages::pattern(pattern))
                .map(|pattern| format!("String should match pattern {pattern:?}")),
            _ => None,
        },
        _ => None,
    };
    sdk.unwrap_or_else(|| error.message.clone())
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

    /// The SDK's `msg` for an error the engine words with one of its own
    /// messages is pydantic-core's text, byte for byte (the strings the
    /// retired Pydantic models reported).
    #[test]
    fn the_sdk_message_is_the_pydantic_core_text() {
        let error = |kind, message: String, context: &[(&str, &str)]| {
            let mut error = SchemaError::new(kind, Vec::new(), message);
            for (key, value) in context {
                error.context.insert((*key).to_owned(), (*value).to_owned());
            }
            error
        };
        let pattern = "^[a-z]+\\$";
        let cases = [
            (
                error(
                    ErrorKind::InvalidValue(ValueRule::PatternMismatch),
                    messages::pattern(pattern),
                    &[("pattern", pattern)],
                ),
                format!("String should match pattern {pattern:?}"),
            ),
            (
                error(
                    ErrorKind::InvalidValue(ValueRule::NotGreater),
                    messages::ABOVE_ZERO.to_owned(),
                    &[],
                ),
                "Input should be greater than 0".to_owned(),
            ),
            (
                error(
                    ErrorKind::InvalidValue(ValueRule::TextTooShort),
                    messages::NOT_EMPTY.to_owned(),
                    &[],
                ),
                "String should have at least 1 character".to_owned(),
            ),
            (
                error(
                    ErrorKind::InvalidType(ExpectedType::Instance),
                    messages::instance_of("StatusStrategy"),
                    &[("class", "StatusStrategy")],
                ),
                "Input should be an instance of StatusStrategy".to_owned(),
            ),
            (
                error(
                    ErrorKind::InvalidType(ExpectedType::Model),
                    messages::model_type("ObjectMetadata"),
                    &[("class_name", "ObjectMetadata")],
                ),
                "Input should be a valid dictionary or instance of ObjectMetadata".to_owned(),
            ),
            (
                error(
                    ErrorKind::InvalidType(ExpectedType::IntegerText),
                    messages::INT_TEXT.to_owned(),
                    &[],
                ),
                "Input should be a valid integer, unable to parse string as an integer".to_owned(),
            ),
            (
                error(
                    ErrorKind::InvalidValue(ValueRule::NotMember),
                    messages::expected_value(&messages::expected(&["Allow", "Block"])),
                    &[("expected", &messages::expected(&["Allow", "Block"]))],
                ),
                "Input should be 'Allow' or 'Block'".to_owned(),
            ),
            (
                error(
                    ErrorKind::InvalidValue(ValueRule::NotLiteral),
                    messages::expected_value("false, \"Malicious\" or \"Suspicious\""),
                    &[("expected", "false, \"Malicious\" or \"Suspicious\"")],
                ),
                "Input should be False, 'Malicious' or 'Suspicious'".to_owned(),
            ),
        ];
        for (error, old) in cases {
            assert_eq!(sdk_message(&error), old, "{}", error.message);
        }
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

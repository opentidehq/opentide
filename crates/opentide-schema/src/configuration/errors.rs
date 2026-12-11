//! A model's errors as configuration findings (`model_errors` and
//! `describe_error`).

use crate::error::{ErrorKind, SchemaError};

/// One error, placed in the input: the key path (indexes as decimal strings),
/// the error kind and message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelError {
    /// The key path.
    pub path: Vec<String>,
    /// The error kind.
    pub kind: ErrorKind,
    /// The message.
    pub message: String,
}

/// `(key path, error kind, message)` per error of `errors`, in the order the
/// conversion reported them (the document's).
pub fn model_errors(errors: &[SchemaError]) -> Vec<ModelError> {
    errors
        .iter()
        .map(|error| ModelError {
            path: error.field_path(),
            kind: error.kind,
            message: error.message.clone(),
        })
        .collect()
}

/// The message a configuration error shows: plain words for a key,
/// the validator's own message otherwise.
pub fn describe_error(kind: ErrorKind, message: &str) -> String {
    match kind {
        ErrorKind::UnknownKey => "unknown key".to_owned(),
        ErrorKind::Missing => "required key is missing".to_owned(),
        _ if message.is_empty() => "invalid value".to_owned(),
        _ => message.to_owned(),
    }
}

/// The finding code of an error kind: `missing_field`, `unknown_key`, a
/// constraint's own code (Sysdig's `sysdig_tenant_policies`), or
/// `schema_validation`.
pub fn code_of(kind: ErrorKind) -> &'static str {
    match kind {
        ErrorKind::Missing => super::codes::MISSING_FIELD,
        ErrorKind::UnknownKey => super::codes::UNKNOWN_KEY,
        ErrorKind::Constraint(code) => code,
        _ => super::codes::SCHEMA_VALIDATION,
    }
}

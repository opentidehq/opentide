//! Datadog's backtester (`specs/backtest.md`, Platforms). Issue 11i and 11j fills it.
//!
//! Read-only: search, preview and test endpoints only. [`FORBIDDEN`] lists
//! what this file must never name, and `tests/backtest_read_only.rs` holds it
//! to that. Add to the list as the backtester learns what its platform's
//! write endpoints are called; the list is this file's own.

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Datadog `POST /api/v2/siem-historical-detections/jobs`, which only `native_jobs` allows (11j adds its entry to `ALLOWED_WRITES`).
    "siem-historical-detections",
];

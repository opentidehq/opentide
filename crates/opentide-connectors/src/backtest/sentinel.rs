//! Microsoft Sentinel's backtester (`specs/backtest.md`, Platforms). Issue 11a fills it.
//!
//! Read-only: search, preview and test endpoints only. `FORBIDDEN` lists
//! what this file must never name, and `tests/backtest_read_only.rs` holds it
//! to that. Add to the list as the backtester learns what its platform's
//! write endpoints are called; the list is this file's own.

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // ARM `alertRules`: a backtest sends the rule's query text itself and never reads or writes the rule.
    "alertRules",
];

//! `--format json`: the `data` of the spec's Output, built with
//! [`opentide_core::json::Json`] so that its key order shows.
//!
//! `{window, results[], summary}`. Each result is
//! [`BacktestResult::to_json`], every field in the spec's order; `summary`
//! counts every status, zeros included. Results at level `off` are listed
//! here, and only here.

use opentide_compile::backtest::{BacktestResult, Window};

use super::summary;
use crate::json::{Json, Object, document_text};

/// The document: `{"window", "results", "summary"}`.
pub fn document(window: &Window, results: &[BacktestResult]) -> Json {
    let mut counts = Object::new();
    for (status, count) in summary(results) {
        counts.insert(
            status.name().into(),
            Json::Int(i64::try_from(count).unwrap_or(i64::MAX)),
        );
    }
    let mut object = Object::new();
    object.insert("window".into(), window.to_json());
    object.insert(
        "results".into(),
        Json::Array(results.iter().map(BacktestResult::to_json).collect()),
    );
    object.insert("summary".into(), Json::Object(counts));
    Json::Object(object)
}

/// The document as text: indented, one trailing newline.
pub fn render(window: &Window, results: &[BacktestResult]) -> String {
    document_text(&document(window, results), true)
}

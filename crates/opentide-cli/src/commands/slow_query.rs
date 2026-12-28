//! `query_slow_measured` in the commands that ask a tenant: the same findings
//! in `validate query --live` and `backtest`, under `lints`.
//!
//! Verus: out of scope (rule 1): findings put into a document and into words.

use std::path::Path;

pub(crate) use opentide_workspace::lint::slow_query::{Budget, CODE, Measured, SlowQuery};

use crate::json::{Json, Object};
use crate::render::diagnostic::Diagnostic;

/// The budget of `workspace`, with the levels of its rules.
// unproved(pending #5282)
pub(crate) fn budget(workspace: &opentide_workspace::Workspace) -> Option<Budget<'_>> {
    let routes = opentide_compile::lint::Routes::new(&workspace.configuration().resolved);
    Budget::of(workspace, Some(&routes))
}

/// Puts `lints` in a command's `data`, when there is one.
// unproved(pending #5282)
pub(crate) fn insert(data: &mut Object, lints: &[SlowQuery]) {
    if !lints.is_empty() {
        let lints: Vec<Json> = lints.iter().map(super::json).collect();
        data.insert("lints".into(), Json::Array(lints));
    }
}

/// The finding as an annotation of the query's file, under `base`. It names no
/// tenant: a pull request shows it.
// unproved(pending #5282)
pub(crate) fn annotation(lint: &SlowQuery, base: &Path, name: &str) -> Diagnostic {
    let mut found = super::findings::diagnostic(&lint.finding.diagnostic);
    found.message = format!("{name}: {}", found.message);
    found.path = Some(lint.finding.entry.path.clone());
    found.file_path = Some(base.join(&lint.finding.entry.path));
    found
}

//! The query engines behind validate's and lint's queries checks: the
//! engines themselves with the `queries` feature, otherwise a stand-in that
//! reports `engine_unavailable`, as the Python package does when its compiled
//! engine does not load. A queries check never skips.

use std::path::Path;

use opentide_workspace::Workspace;
use opentide_workspace::lint::{LintCheckError, LintFinding, LintQueryCheck};
use opentide_workspace::validate::{QueryCheck, QueryFindings, QueryObject};

/// The code of the finding a queries check reports without its engines.
pub const ENGINE_UNAVAILABLE: &str = "engine_unavailable";

/// The message of that finding. It names the feature, for a program that
/// prints a diagnostic's code and message and nothing else: the `queries`
/// feature is not a default one, and a first program's default build lands here.
pub const ENGINE_UNAVAILABLE_MESSAGE: &str = "The opentide analysis engine does not load: this \
     build of the opentide crate has no query engines (its `queries` feature is off, as it is by \
     default); add `features = [\"queries\"]` to the opentide dependency, or turn the queries \
     check off (QueriesMode::Off)";

/// What to do about it.
pub const ENGINE_UNAVAILABLE_ADVICE: &str = "Enable the opentide crate's `queries` (or `cli`) \
     feature (`cargo add opentide --features queries`), or turn the queries check off \
     (QueriesMode::Off)";

/// Whether this build carries the query engines (the `queries` feature).
pub const AVAILABLE: bool = cfg!(feature = "queries");

/// The queries check of `validate`.
pub(crate) fn validate_check() -> &'static dyn QueryCheck {
    #[cfg(feature = "queries")]
    {
        &opentide_analysis::queries::EngineQueries
    }
    #[cfg(not(feature = "queries"))]
    {
        &Unavailable
    }
}

/// Runs `run` with lint's queries check for the workspace at `root`. The
/// check carries the workspace's datasets to each of its jobs and takes no
/// lock (#1142): lint may run from a thread pool's jobs.
pub(crate) fn with_lint_check<T>(ws: &Workspace, run: impl FnOnce(&dyn LintQueryCheck) -> T) -> T {
    #[cfg(feature = "queries")]
    {
        let check =
            opentide_analysis::queries::EngineLintQueries::install(ws.fs().as_ref(), ws.root());
        run(&check)
    }
    #[cfg(not(feature = "queries"))]
    {
        let _ = ws;
        run(&Unavailable)
    }
}

/// The queries checks of a build without the engines.
#[cfg_attr(
    all(feature = "queries", not(test)),
    expect(dead_code, reason = "the engines replace it; the tests still check it")
)]
pub(crate) struct Unavailable;

impl QueryCheck for Unavailable {
    fn check(&self, _: &Workspace, _: Vec<QueryObject>, _: bool) -> QueryFindings {
        let error =
            opentide_workspace::Diagnostic::error(ENGINE_UNAVAILABLE, ENGINE_UNAVAILABLE_MESSAGE)
                .suggest(Some(ENGINE_UNAVAILABLE_ADVICE.to_owned()))
                .with("source", "engine");
        QueryFindings {
            errors: vec![error],
            warnings: Vec::new(),
            queries: 0,
        }
    }
}

impl LintQueryCheck for Unavailable {
    fn check(
        &self,
        _: &Path,
        _: &str,
        _: Option<&str>,
        _: &str,
    ) -> Result<Vec<LintFinding>, LintCheckError> {
        Err(LintCheckError::EngineUnavailable(format!(
            "{ENGINE_UNAVAILABLE_MESSAGE}."
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn workspace() -> crate::Workspace {
        crate::Workspace::from_files("/ws", [("objects/rules/.keep", "")]).unwrap()
    }

    #[test]
    fn without_the_engines_validate_reports_engine_unavailable_whatever_the_mode() {
        let ws = workspace();
        for as_warnings in [false, true] {
            let found = QueryCheck::check(&Unavailable, ws.inner(), Vec::new(), as_warnings);
            assert!(found.warnings.is_empty());
            assert_eq!(found.queries, 0);
            let [error] = found.errors.as_slice() else {
                panic!("{found:?}");
            };
            assert_eq!(error.code, ENGINE_UNAVAILABLE);
            assert!(error.is_error());
            assert_eq!(error.suggestion.as_deref(), Some(ENGINE_UNAVAILABLE_ADVICE));
            // A program that prints the code and the message alone (the
            // registries' end-to-end test did) learns which feature to enable.
            assert!(
                error.message.contains("features = [\"queries\"]"),
                "{error:?}"
            );
        }
    }

    #[test]
    fn without_the_engines_lint_stops_and_says_why() {
        let refused = LintQueryCheck::check(&Unavailable, Path::new("a.yaml"), "a.yaml", None, "");
        let error = refused.unwrap_err();
        assert_eq!(error.code(), "engine_unavailable");
        let message = error.to_string();
        assert!(message.starts_with(ENGINE_UNAVAILABLE_MESSAGE), "{message}");
        assert!(message.contains("`queries` feature is off"), "{message}");
        assert!(message.contains("features = [\"queries\"]"), "{message}");
    }

    #[test]
    fn the_build_says_whether_it_has_the_engines() {
        assert_eq!(AVAILABLE, cfg!(feature = "queries"));
    }
}

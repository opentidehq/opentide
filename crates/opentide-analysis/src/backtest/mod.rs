//! What `opentide backtest` needs to know about a query's text
//! (`specs/backtest.md`, Execution plans): whether it is row-wise (so one
//! query over the whole span replaces one per run), whether its time functions
//! can be rebased on a run's own "now", and which sources it reads (so the
//! data presence of a result can be counted).
//!
//! I/O-free, like the rest of this crate, and read off the language's parse
//! tree, never its text. One file per language (`kql`, `spl`, `cql`,
//! `exabeam`, `lucene`) holds that language's three functions and [`source`]
//! the shared type; the functions below dispatch on [`LanguageId`]. Issues 06a
//! (KQL, SPL) and 06b (CQL, Exabeam, Lucene; the source filter for all) replace
//! the bodies of their own files and touch no other. Until then every function
//! answers the cautious thing: a query of unknown shape, text that cannot be
//! rebased, no source filter.
//!
//! A language with no file here (the rest of [`LanguageId`]) has no analysis:
//! [`QueryShape::Unknown`], never rebased, no source filter. SentinelOne's
//! PowerQuery is not a language of the engine at all, and a streaming rule
//! needs no classification.

use opentide_core::LanguageId;

mod classify;
pub mod cql;
pub mod exabeam;
pub mod kql;
pub mod lucene;
pub mod source;
pub mod spl;

pub use source::SourceFilter;

/// How a query's result over a whole span relates to what each run sees.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QueryShape {
    /// Filters and projections only: no aggregation, join, `take`, `top` or
    /// `sample`. Its result over the whole span is the union of what each run
    /// sees, so one query over the span replaces one per run.
    RowWise,
    /// An aggregation, join, `take`, `top` or `sample`: it is sent once per
    /// run.
    Aggregating,
    /// Not classified (yet): treated as aggregating, never as row-wise.
    Unknown,
}

/// Why a query's time functions cannot be moved to a run's own "now".
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum NotRebasable {
    /// The language has no rebasing, or it is not filled in yet.
    #[error("rebasing the time functions of this language is not supported")]
    Unsupported,
}

/// How `text`, a query in `language`, relates to the rows each run sees.
pub fn classify(language: LanguageId, text: &str) -> QueryShape {
    match language {
        LanguageId::Kql => kql::classify(text),
        LanguageId::Spl => spl::classify(text),
        LanguageId::Cql => cql::classify(text),
        LanguageId::Exabeam => exabeam::classify(text),
        LanguageId::Lucene => lucene::classify(text),
        _ => QueryShape::Unknown,
    }
}

/// Whether `text` reads the clock (`now()`, `ago()`, Splunk's `now`, relative
/// time modifiers), so that replaying it on another day needs [`rebase`].
pub fn time_relative(language: LanguageId, text: &str) -> bool {
    match language {
        LanguageId::Kql => kql::time_relative(text),
        LanguageId::Spl => spl::time_relative(text),
        LanguageId::Cql => cql::time_relative(text),
        LanguageId::Exabeam => exabeam::time_relative(text),
        LanguageId::Lucene => lucene::time_relative(text),
        _ => false,
    }
}

/// `text` with its time functions moved to `now`, so that a run at `now` reads
/// what the rule read when it ran there.
pub fn rebase(
    language: LanguageId,
    text: &str,
    now: jiff::Timestamp,
) -> Result<String, NotRebasable> {
    match language {
        LanguageId::Kql => kql::rebase(text, now),
        LanguageId::Spl => spl::rebase(text, now),
        LanguageId::Cql => cql::rebase(text, now),
        LanguageId::Exabeam => exabeam::rebase(text, now),
        LanguageId::Lucene => lucene::rebase(text, now),
        _ => Err(NotRebasable::Unsupported),
    }
}

/// The sources `text` reads, and a query that counts their events with the
/// rule's source filter alone, before the detection logic; `None` when they
/// cannot be told.
pub fn source_filter(language: LanguageId, text: &str) -> Option<SourceFilter> {
    match language {
        LanguageId::Kql => kql::source_filter(text),
        LanguageId::Spl => spl::source_filter(text),
        LanguageId::Cql => cql::source_filter(text),
        LanguageId::Exabeam => exabeam::source_filter(text),
        LanguageId::Lucene => lucene::source_filter(text),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NOW: &str = "2026-12-04T01:00:00Z";

    fn now() -> jiff::Timestamp {
        NOW.parse().unwrap()
    }

    /// The languages with a file whose body 06b has not filled yet.
    const WITH_FILES: [LanguageId; 3] = [LanguageId::Cql, LanguageId::Exabeam, LanguageId::Lucene];

    const WITHOUT_FILES: [LanguageId; 6] = [
        LanguageId::Esql,
        LanguageId::Eql,
        LanguageId::Kuery,
        LanguageId::Falco,
        LanguageId::Yara,
        LanguageId::Datadog,
    ];

    #[test]
    fn the_shape_of_a_query_is_unknown_until_its_language_is_filled() {
        for language in WITH_FILES.into_iter().chain(WITHOUT_FILES) {
            assert_eq!(
                classify(language, "SecurityEvent | where EventID == 4625"),
                QueryShape::Unknown,
                "{language:?}"
            );
        }
    }

    #[test]
    fn no_query_is_time_relative_until_its_language_is_filled() {
        for language in WITH_FILES.into_iter().chain(WITHOUT_FILES) {
            assert!(
                !time_relative(language, "T | where Time > ago(1h)"),
                "{language:?}"
            );
        }
    }

    #[test]
    fn no_query_is_rebased_until_its_language_is_filled() {
        for language in WITH_FILES.into_iter().chain(WITHOUT_FILES) {
            assert_eq!(
                rebase(language, "T | where Time > ago(1h)", now()),
                Err(NotRebasable::Unsupported),
                "{language:?}"
            );
        }
    }

    #[test]
    fn no_query_has_a_source_filter_until_its_language_is_filled() {
        for language in WITH_FILES.into_iter().chain(WITHOUT_FILES) {
            assert_eq!(
                source_filter(language, "SecurityEvent | take 1"),
                None,
                "{language:?}"
            );
        }
    }

    #[test]
    fn kql_is_dispatched_to_its_file() {
        assert_eq!(
            classify(LanguageId::Kql, "T | where a == 1"),
            QueryShape::RowWise
        );
        assert_eq!(
            classify(LanguageId::Kql, "T | summarize count()"),
            QueryShape::Aggregating
        );
        assert!(time_relative(LanguageId::Kql, "T | where t > ago(1h)"));
        assert_eq!(
            rebase(LanguageId::Kql, "T | where t > ago(1h)", now()),
            Ok("T | where t > datetime(2026-12-04T01:00:00Z) - 1h".to_owned())
        );
    }

    #[test]
    fn spl_is_dispatched_to_its_file() {
        assert_eq!(
            classify(LanguageId::Spl, "index=main | where a=1"),
            QueryShape::RowWise
        );
        assert_eq!(
            classify(LanguageId::Spl, "index=main | stats count"),
            QueryShape::Aggregating
        );
        assert!(time_relative(LanguageId::Spl, "index=main earliest=-1h"));
        assert_eq!(
            rebase(LanguageId::Spl, "index=main earliest=-1h", now()),
            Ok("index=main earliest=-1h".to_owned())
        );
    }

    #[test]
    fn a_query_is_read_by_the_language_it_is_told_to_be_in() {
        // `take 10` is a KQL operator; to SPL it is no command of the catalog, to Falco no query.
        assert_eq!(
            classify(LanguageId::Kql, "T | take 10"),
            QueryShape::Aggregating
        );
        assert_eq!(
            classify(LanguageId::Falco, "T | take 10"),
            QueryShape::Unknown
        );
    }

    #[test]
    fn the_error_says_what_is_missing() {
        assert_eq!(
            NotRebasable::Unsupported.to_string(),
            "rebasing the time functions of this language is not supported"
        );
    }

    #[test]
    fn a_shape_is_one_of_three() {
        assert_ne!(QueryShape::RowWise, QueryShape::Aggregating);
        assert_ne!(QueryShape::Aggregating, QueryShape::Unknown);
        assert_ne!(QueryShape::RowWise, QueryShape::Unknown);
    }
}

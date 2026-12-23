//! What `opentide backtest` needs to know about a query's text
//! (`specs/backtest.md`, Execution plans): whether it is row-wise (so one
//! query over the whole span replaces one per run), whether its time functions
//! can be rebased on a run's own "now", and which sources it reads (so the
//! data presence of a result can be counted).
//!
//! I/O-free, like the rest of this crate, and read off the language's parse
//! tree, never its text. One file per language (`kql`, `spl`, `cql`,
//! `exabeam`, `lucene`, `esql` and `eql`, and `datadog` and `yaral` for their source filter alone)
//! holds that language's three functions and [`source`] the shared type; the functions below
//! dispatch on [`LanguageId`]. Issues 06a (KQL, SPL) and 06b (CQL, Exabeam, Lucene; the source
//! filter for all) filled the bodies of their own files, and issue 3836 those of ES|QL and EQL
//! (shape, time and rebase, no source filter). Where a function cannot tell, it answers the
//! cautious thing: a query of unknown shape, text that cannot be rebased, no source filter.
//!
//! A language with no file here (the rest of [`LanguageId`]) has no analysis:
//! [`QueryShape::Unknown`], never rebased, no source filter. SentinelOne's
//! S1QL is one: its backtest is an estimate whatever the query, and a streaming
//! rule needs no classification.

use opentide_core::LanguageId;

mod classify;
pub mod cql;
pub mod datadog;
pub mod eql;
pub mod esql;
pub mod exabeam;
pub mod kql;
pub mod lucene;
pub mod source;
pub mod spl;
pub mod yaral;

pub use source::SourceFilter;

/// How a query's result over a whole span relates to what each run sees.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QueryShape {
    /// Filters and projections only: no aggregation, join, `take`, `top` or
    /// `sample`. Its result over the whole span is the union of what each run
    /// sees, so one query over the span replaces one per run.
    ///
    /// **Planner contract:** this says nothing about the clock. A row-wise query for which
    /// [`time_relative`] is `true` must not be folded: its `ago(1h)` or `earliest=` is part of
    /// what it selects, so one query over the whole span would not return what each run sees. The
    /// planner sends it run by run, rebased ([`rebase`]), or as written with the note
    /// `time_relative_query`.
    RowWise,
    /// An aggregation, join, `take`, `top` or `sample`: it is sent once per
    /// run.
    Aggregating,
    /// Not classified (yet): treated as aggregating, never as row-wise.
    Unknown,
}

/// How a query's time functions were moved to a run's own "now".
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rebase {
    /// The text was rewritten: send `text`. `substitutions` is how many time functions were
    /// replaced (0 when the query reads no clock, and `text` is the query as it was).
    Rewritten {
        /// The query with its time functions moved to the run's instant.
        text: String,
        /// The number of time functions replaced.
        substitutions: usize,
    },
    /// The text needs no rewrite: the platform takes the instant as a parameter of the job
    /// (Splunk's `now`, `earliest_time` and `latest_time`). Send the query as it is and the
    /// instant as the job's parameter (issue 11c).
    JobParameter,
}

/// Why a query's time functions cannot be moved to a run's own "now". In every case the executor
/// replays the query as written, `estimated`, with the note `time_relative_query`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum NotRebasable {
    /// The language has no rebasing, it is not filled in yet, or the text hides what it reads
    /// (a Splunk macro). The caller replays as written.
    #[error("rebasing the time functions of this language is not supported")]
    Unsupported,
    /// The query binds a name the clock functions go by (`let ago = ...`, a parameter `now`):
    /// a call of it may be the query's own function, not the clock. The caller replays as written.
    #[error("a name the query binds shadows a function that reads the clock")]
    Shadowed,
    /// The text does not parse, or a clock call has arguments the language does not give it
    /// (`ago()`, `ago(1h, 2h)`). The caller replays as written, and the text is `validate`'s to
    /// report.
    #[error("the query is malformed where it reads the clock")]
    Malformed,
    /// The query generates rows by the real clock (`makeresults`, `gentimes`, `reltime`, `time()`),
    /// which a run's instant does not move. The caller replays as written.
    #[error("the query generates events by the real clock")]
    Generator,
}

/// How `text`, a query in `language`, relates to the rows each run sees.
///
/// Text that does not parse, text with no query in it (the empty text) and a query that uses
/// what the tree does not show (a macro, a stored function) is never [`QueryShape::RowWise`].
///
/// **A [`QueryShape::RowWise`] query for which [`time_relative`] is `true` must not be folded**
/// into one query over the span: its time functions are part of what it selects. Read both
/// before choosing a plan.
pub fn classify(language: LanguageId, text: &str) -> QueryShape {
    match language {
        LanguageId::Kql => kql::classify(text),
        LanguageId::Spl => spl::classify(text),
        LanguageId::Cql => cql::classify(text),
        LanguageId::Exabeam => exabeam::classify(text),
        LanguageId::Lucene => lucene::classify(text),
        LanguageId::Esql => esql::classify(text),
        LanguageId::Eql => eql::classify(text),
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
        LanguageId::Esql => esql::time_relative(text),
        LanguageId::Eql => eql::time_relative(text),
        _ => false,
    }
}

/// `text` with its time functions moved to `now`, so that a run at `now` reads
/// what the rule read when it ran there, or [`Rebase::JobParameter`] where the platform takes the
/// instant itself.
pub fn rebase(
    language: LanguageId,
    text: &str,
    now: jiff::Timestamp,
) -> Result<Rebase, NotRebasable> {
    match language {
        LanguageId::Kql => kql::rebase(text, now),
        LanguageId::Spl => spl::rebase(text, now),
        LanguageId::Cql => cql::rebase(text, now),
        LanguageId::Exabeam => exabeam::rebase(text, now),
        LanguageId::Lucene => lucene::rebase(text, now),
        LanguageId::Esql => esql::rebase(text, now),
        LanguageId::Eql => eql::rebase(text, now),
        _ => Err(NotRebasable::Unsupported),
    }
}

/// The sources `text` reads, and a query that counts their events with the
/// rule's source filter alone, before the detection logic; `None` when they
/// cannot be told.
///
/// Lucene, ES|QL and EQL have none, and so has every language with no arm here: a Lucene query is the rule's
/// detection logic, so counting it would report a rule that is correctly quiet as `no_data`. The
/// stream (Graylog) or watchlist (Carbon Black) is the block's setting, which each backtester
/// counts on its own, or says it cannot.
pub fn source_filter(language: LanguageId, text: &str) -> Option<SourceFilter> {
    match language {
        LanguageId::Kql => kql::source_filter(text),
        LanguageId::Spl => spl::source_filter(text),
        LanguageId::Cql => cql::source_filter(text),
        LanguageId::Exabeam => exabeam::source_filter(text),
        LanguageId::Datadog => datadog::source_filter(text),
        LanguageId::Yaral => yaral::source_filter(text),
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

    /// The languages with no file here, which have no analysis.
    const WITHOUT_FILES: [LanguageId; 3] = [LanguageId::Kuery, LanguageId::Falco, LanguageId::Yara];

    #[test]
    fn the_shape_of_a_query_is_unknown_in_a_language_with_no_file() {
        for language in WITHOUT_FILES {
            assert_eq!(
                classify(language, "SecurityEvent | where EventID == 4625"),
                QueryShape::Unknown,
                "{language:?}"
            );
        }
    }

    #[test]
    fn no_query_is_time_relative_in_a_language_with_no_file() {
        for language in WITHOUT_FILES {
            assert!(
                !time_relative(language, "T | where Time > ago(1h)"),
                "{language:?}"
            );
        }
    }

    #[test]
    fn no_query_is_rebased_in_a_language_with_no_file() {
        for language in WITHOUT_FILES {
            assert_eq!(
                rebase(language, "T | where Time > ago(1h)", now()),
                Err(NotRebasable::Unsupported),
                "{language:?}"
            );
        }
    }

    #[test]
    fn no_query_has_a_source_filter_in_a_language_with_no_file() {
        for language in WITHOUT_FILES {
            assert_eq!(
                source_filter(language, "SecurityEvent | take 1"),
                None,
                "{language:?}"
            );
        }
    }

    #[test]
    fn datadog_has_a_source_filter_and_no_other_analysis() {
        assert_eq!(
            source_filter(LanguageId::Datadog, "source:okta status:error"),
            Some(SourceFilter::new(["okta"], "source:okta"))
        );
        assert_eq!(source_filter(LanguageId::Datadog, "status:error"), None);
        assert_eq!(
            classify(LanguageId::Datadog, "source:okta"),
            QueryShape::Unknown
        );
        assert!(!time_relative(LanguageId::Datadog, "source:okta"));
    }

    #[test]
    fn yaral_is_dispatched_to_its_file_for_a_source_filter() {
        let rule = "rule r {\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n  condition:\n    $e\n}\n";
        assert_eq!(
            source_filter(LanguageId::Yaral, rule),
            Some(SourceFilter::new(
                ["metadata.event_type = \"USER_LOGIN\""],
                "metadata.event_type = \"USER_LOGIN\""
            ))
        );
    }

    #[test]
    fn cql_is_dispatched_to_its_file() {
        assert_eq!(
            classify(LanguageId::Cql, "#repo=x a=1"),
            QueryShape::RowWise
        );
        assert_eq!(
            classify(LanguageId::Cql, "#repo=x | count()"),
            QueryShape::Aggregating
        );
        assert!(time_relative(LanguageId::Cql, "eval(t = now())"));
        assert_eq!(
            rebase(LanguageId::Cql, "eval(t = now())", now()),
            Ok(Rebase::Rewritten {
                text: "eval(t = 1796346000000)".to_owned(),
                substitutions: 1
            })
        );
        assert_eq!(
            source_filter(LanguageId::Cql, "#repo=x a=1"),
            Some(SourceFilter::new(["#repo=x"], "#repo=x | count()"))
        );
    }

    #[test]
    fn exabeam_is_dispatched_to_its_file() {
        assert_eq!(classify(LanguageId::Exabeam, "a:1"), QueryShape::RowWise);
        assert_eq!(
            classify(LanguageId::Exabeam, "a:1 GROUP-BY b"),
            QueryShape::Aggregating
        );
        assert!(!time_relative(LanguageId::Exabeam, "a:1"));
        assert_eq!(
            rebase(LanguageId::Exabeam, "a:1", now()),
            Ok(Rebase::Rewritten {
                text: "a:1".to_owned(),
                substitutions: 0
            })
        );
        assert_eq!(
            source_filter(LanguageId::Exabeam, "product:Okta a:1"),
            Some(SourceFilter::new(["Okta"], "product:Okta"))
        );
        assert_eq!(source_filter(LanguageId::Exabeam, "a:1"), None);
    }

    #[test]
    fn lucene_is_dispatched_to_its_file() {
        assert_eq!(classify(LanguageId::Lucene, "a:b"), QueryShape::RowWise);
        assert_eq!(
            classify(LanguageId::Lucene, "a:b AND ("),
            QueryShape::Unknown
        );
        assert!(!time_relative(LanguageId::Lucene, "a:b"));
        assert_eq!(
            rebase(LanguageId::Lucene, "a:b", now()),
            Ok(Rebase::Rewritten {
                text: "a:b".to_owned(),
                substitutions: 0
            })
        );
        // The query is the detection logic: there is no source to count from the text.
        assert_eq!(source_filter(LanguageId::Lucene, "a:b"), None);
    }

    #[test]
    fn esql_is_dispatched_to_its_file() {
        let query = "FROM logs-* METADATA _id | WHERE a == 1 | KEEP _id, @timestamp";
        assert_eq!(classify(LanguageId::Esql, query), QueryShape::RowWise);
        assert_eq!(
            classify(LanguageId::Esql, "FROM logs-* | STATS c = COUNT(*)"),
            QueryShape::Aggregating
        );
        assert_eq!(
            classify(LanguageId::Esql, "FROM logs-* | WHERE"),
            QueryShape::Unknown
        );
        assert!(!time_relative(LanguageId::Esql, query));
        assert!(time_relative(
            LanguageId::Esql,
            "FROM logs-* | WHERE @timestamp > NOW() - 1 hour"
        ));
        assert_eq!(
            rebase(LanguageId::Esql, query, now()),
            Ok(Rebase::Rewritten {
                text: query.to_owned(),
                substitutions: 0
            })
        );
        assert_eq!(
            rebase(
                LanguageId::Esql,
                "FROM logs-* | WHERE @timestamp > NOW() - 1 hour",
                now()
            ),
            Err(NotRebasable::Unsupported)
        );
        assert_eq!(source_filter(LanguageId::Esql, query), None);
    }

    #[test]
    fn eql_is_dispatched_to_its_file() {
        let query = "process where process.name == \"mimikatz.exe\"";
        assert_eq!(classify(LanguageId::Eql, query), QueryShape::RowWise);
        assert_eq!(
            classify(LanguageId::Eql, "process where true | head 5"),
            QueryShape::Aggregating
        );
        assert_eq!(
            classify(LanguageId::Eql, "process where"),
            QueryShape::Unknown
        );
        assert!(!time_relative(LanguageId::Eql, query));
        assert!(time_relative(LanguageId::Eql, "process where"));
        assert_eq!(
            rebase(LanguageId::Eql, query, now()),
            Ok(Rebase::Rewritten {
                text: query.to_owned(),
                substitutions: 0
            })
        );
        assert_eq!(
            rebase(LanguageId::Eql, "process where", now()),
            Err(NotRebasable::Malformed)
        );
        assert_eq!(source_filter(LanguageId::Eql, query), None);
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
            Ok(Rebase::Rewritten {
                text: "T | where t > datetime(2026-12-04T01:00:00Z) - 1h".to_owned(),
                substitutions: 1
            })
        );
        assert_eq!(
            source_filter(LanguageId::Kql, "T | where EventID == 1102"),
            Some(SourceFilter::new(["T"], "['T']\n| count"))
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
            Ok(Rebase::JobParameter)
        );
        assert_eq!(
            source_filter(
                LanguageId::Spl,
                "index=wineventlog EventCode=1102 | stats count by host"
            ),
            Some(SourceFilter::new(
                ["wineventlog"],
                "index=wineventlog | stats count"
            ))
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
    fn each_reason_says_what_blocks_the_rebase() {
        assert_eq!(
            NotRebasable::Shadowed.to_string(),
            "a name the query binds shadows a function that reads the clock"
        );
        assert_eq!(
            NotRebasable::Malformed.to_string(),
            "the query is malformed where it reads the clock"
        );
        assert_eq!(
            NotRebasable::Generator.to_string(),
            "the query generates events by the real clock"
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

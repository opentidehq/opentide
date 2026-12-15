//! The sources a rule reads, for the data presence of a result
//! (`specs/backtest.md`, Completeness: data presence): zero alerts means quiet
//! only if the rule's source had data. Each language's file reads the filter
//! off its parse tree (`kql`, `spl`, `cql`, `exabeam`, `lucene`); where one query
//! cannot count every source, or the query names none, the answer is `None`.

/// The sources a query reads, and a query that counts their events.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SourceFilter {
    /// The tables, indexes, data views, repositories or streams the query
    /// reads, as the language names them. A query that reads several counts
    /// each; the result's `source_events` is their sum.
    pub sources: Vec<String>,
    /// A query in the same language that counts the events of those sources
    /// with the rule's source filter alone, before its detection logic. One
    /// query counts every source: its result is their sum.
    pub count_query: String,
    /// The names the platform keeps the retention of these sources under, when
    /// the query names them all: the sources themselves for most languages,
    /// SPL's `index=` values only (a `sourcetype` or `source` is no index).
    /// `None` when the query names no such name, so the retention it is read
    /// for is the tenant's whole.
    pub retention: Option<Vec<String>>,
}

impl SourceFilter {
    /// A filter over `sources`, counted by `count_query`.
    pub fn new<I, S>(sources: I, count_query: impl Into<String>) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let sources: Vec<String> = sources.into_iter().map(Into::into).collect();
        Self {
            retention: Some(sources.clone()),
            sources,
            count_query: count_query.into(),
        }
    }

    /// This filter, its retention read under `names` (`None`: under none).
    #[must_use]
    pub fn with_retention(mut self, names: Option<Vec<String>>) -> Self {
        self.retention = names;
        self
    }
}

#[cfg(test)]
mod tests {
    use super::SourceFilter;

    #[test]
    fn a_filter_keeps_its_sources_in_order_and_its_query() {
        let filter = SourceFilter::new(
            ["SecurityEvent", "Event"],
            "union SecurityEvent, Event | count",
        );
        assert_eq!(filter.sources, ["SecurityEvent", "Event"]);
        assert_eq!(filter.count_query, "union SecurityEvent, Event | count");
    }

    #[test]
    fn the_default_filter_reads_nothing() {
        let filter = SourceFilter::default();
        assert!(filter.sources.is_empty());
        assert_eq!(filter.count_query, "");
        assert_ne!(filter, SourceFilter::new(["T"], ""));
    }
}

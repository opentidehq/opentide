//! Lucene, in the dialects of Graylog and Carbon Black Cloud: the shape of a query, whether its
//! time functions need rebasing, how to rebase them, and its source filter (issue 06b).
//!
//! Everything is read off the tree of the query (`opentide_lucene::syntax_tree`, which is `None`
//! for text that does not parse), never the text. One grammar serves both dialects: they differ in
//! the diagnostics, not in what a query is. A query that does not parse, or holds no query (the
//! empty text), is [`QueryShape::Unknown`], time-relative and [`NotRebasable::Malformed`].
//!
//! # Shape
//!
//! Lucene is a filter language: it has no aggregation, join or limit, so a query that parses is
//! [`QueryShape::RowWise`]. A Graylog definition that aggregates does so in its block's `series`
//! and `group_by`, which is the alert model's and not the query text's to say.
//!
//! # Time
//!
//! The language has no function of the clock. Its one reader of it is date math in a range
//! (`@timestamp:[now-1h TO now]`, which Elasticsearch's `query_string` takes), which this file does
//! not rewrite: a query with a range bound that starts with `now` is time-relative and
//! [`NotRebasable::Unsupported`], so that it is never folded and is replayed as written. Every other
//! query that parses reads no clock, and [`rebase`](super::rebase) gives it back as it is.
//!
//! # Source filter
//!
//! The query as a whole, which is a filter and so names its own events: the sources are none (a
//! Graylog stream or a Carbon Black watchlist is the block's setting, not the text's), and the count
//! query is the query itself, which the platform's count endpoint answers.

use jiff::Timestamp;
use opentide_lucene::{SyntaxKind as K, SyntaxNode};

use super::{NotRebasable, QueryShape, Rebase, SourceFilter};

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    if tree(text).is_some() {
        QueryShape::RowWise
    } else {
        QueryShape::Unknown
    }
}

/// The tree of `text` when it parses clean and holds a query: the empty text and a text of
/// whitespace are none.
fn tree(text: &str) -> Option<SyntaxNode> {
    let root = opentide_lucene::syntax_tree(text)?;
    root.children().next().is_some().then_some(root)
}

/// Whether the tree reads the clock: a range bound of date math (`now`, `now-1h`, `now/d`).
fn has_date_math(root: &SyntaxNode) -> bool {
    root.descendants()
        .filter(|node| node.kind() == K::RangeQuery)
        .flat_map(|range| range.children_with_tokens())
        .filter_map(|element| element.into_token())
        .any(|token| token.kind() == K::RangeTerm && token.text().starts_with("now"))
}

/// Whether `text` reads the clock: date math in a range. Text that does not parse, and text with
/// no query in it, might, so it is taken to.
pub(super) fn time_relative(text: &str) -> bool {
    tree(text).is_none_or(|root| has_date_math(&root))
}

/// `text` as it is, when it reads no clock. [`NotRebasable::Malformed`] when the text does not
/// parse or holds no query, [`NotRebasable::Unsupported`] when a range has date math.
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = now;
    let root = tree(text).ok_or(NotRebasable::Malformed)?;
    if has_date_math(&root) {
        return Err(NotRebasable::Unsupported);
    }
    Ok(Rebase::Rewritten {
        text: text.to_owned(),
        substitutions: 0,
    })
}

/// The query itself, counted: it names no source of its own.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    tree(text)?;
    Some(SourceFilter::new(Vec::<String>::new(), text.trim()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at() -> Timestamp {
        "2026-12-04T01:00:00Z".parse().unwrap()
    }

    #[test]
    fn a_query_that_parses_is_row_wise() {
        for text in [
            "a:b",
            "a:b AND c:d",
            "a:b OR NOT c:d",
            "+a:b -c:d",
            "message:\"failed login\"",
            "a:/ab+c/",
            "user:adm*",
            "a:[1 TO 5]",
            "a:{1 TO 5}",
            "a:b~2",
            "a:b^3",
            "*",
            "(a:b OR c:d) AND e:f",
            // Graylog's and Carbon Black's.
            "source:fw AND gl2_remote_ip:10.0.0.1",
            "process_name:cmd.exe AND parent_name:winword.exe",
        ] {
            assert_eq!(classify(text), QueryShape::RowWise, "`{text}`");
        }
    }

    #[test]
    fn text_that_does_not_parse_or_holds_no_query_is_not_told_reads_the_clock_and_is_malformed() {
        for text in ["", "   ", "\n", "a:b AND (", "a:\"unclosed", "a:[1 TO"] {
            assert_eq!(classify(text), QueryShape::Unknown, "`{text}`");
            assert!(time_relative(text), "`{text}`");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "`{text}`");
            assert_eq!(source_filter(text), None, "`{text}`");
        }
    }

    #[test]
    fn a_query_without_date_math_reads_no_clock_and_is_its_own_rebase() {
        for text in [
            "a:b",
            "a:\"now\"",
            "now",
            "a:now",
            "created:[2026-01-01 TO 2026-02-01]",
            "a:[1 TO *]",
        ] {
            assert!(!time_relative(text), "`{text}`");
            assert_eq!(
                rebase(text, at()),
                Ok(Rebase::Rewritten {
                    text: text.to_owned(),
                    substitutions: 0
                }),
                "`{text}`"
            );
        }
    }

    #[test]
    fn a_range_bound_of_date_math_reads_the_clock_and_is_not_rebased() {
        for text in [
            "@timestamp:[now-1h TO now]",
            "@timestamp:[2026-01-01 TO now]",
            "@timestamp:{now/d TO *}",
            "a:b AND t:[now-7d TO now]",
        ] {
            assert!(time_relative(text), "`{text}`");
            assert_eq!(
                rebase(text, at()),
                Err(NotRebasable::Unsupported),
                "`{text}`"
            );
            // It is still a filter, which the planner must not fold.
            assert_eq!(classify(text), QueryShape::RowWise, "`{text}`");
        }
    }

    #[test]
    fn the_source_filter_is_the_query_and_names_no_source() {
        let filter = source_filter("  source:fw AND NOT user:root \n").unwrap();
        assert!(filter.sources.is_empty());
        assert_eq!(filter.count_query, "source:fw AND NOT user:root");
        assert_eq!(source_filter("*").unwrap().count_query, "*");
    }
}

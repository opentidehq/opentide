//! Lucene, in the dialects of Graylog and Carbon Black Cloud: the shape of a query, whether its
//! time functions need rebasing, how to rebase them, and its source filter (issue 06b).
//!
//! Everything is read off the tree of the query (`opentide_lucene::syntax_tree_in`, which is `None`
//! for text that does not parse), never the text. One grammar serves both dialects, but for Carbon
//! Black's bare networks: they differ in the diagnostics, not in what a query is. A query that does not parse, or holds no query (the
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
//! (`@timestamp:[now-1h TO now]`, quoted or not) or after a comparison (`t:>now-1h`), which
//! Elasticsearch's `query_string` takes and this file does not rewrite: a query with a bound that
//! starts with `now` is time-relative and
//! [`NotRebasable::Unsupported`], so that it is never folded and is replayed as written. Every other
//! query that parses reads no clock, and [`rebase`](super::rebase) gives it back as it is.
//!
//! # Source filter
//!
//! None. The query is the rule's detection logic, and the spec counts "the table, index, data view,
//! repository or stream, before the detection logic": counting the query would report a rule that is
//! correctly quiet as `no_data`. A Graylog stream or a Carbon Black watchlist is the block's
//! setting, not the text's: the Graylog backtester counts its streams, and Carbon Black's reports
//! that it cannot say.

use jiff::Timestamp;
use opentide_lucene::{Dialect, SyntaxKind as K, SyntaxNode};

use super::{NotRebasable, QueryShape, Rebase};

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    if trees(text).is_empty() {
        QueryShape::Unknown
    } else {
        QueryShape::RowWise
    }
}

/// The trees of `text`, one for each way a product may read it: those that parse clean and hold a
/// query. The empty text and a text of whitespace have none.
///
/// The caller names no platform, and Carbon Black Cloud reads a bare network
/// (`netconn_ipv4:192.168.0.0/24`) where every other product's `/` opens a regular expression, which
/// a second network closes: a text with two has a tree each way. What may hold of the query is
/// asked of both.
fn trees(text: &str) -> Vec<SyntaxNode> {
    [Dialect::Elastic, Dialect::CarbonBlack]
        .into_iter()
        .filter_map(|dialect| opentide_lucene::syntax_tree_in(text, dialect))
        .filter(|root| root.children().next().is_some())
        .collect()
}

/// Whether the tree reads the clock: date math (`now`, `now-1h`, `now/d`) as a bound of a range,
/// quoted or not, or after a comparison (`t:>now-1h`, `t:<=now`). A bare `now` (`a:now`, `a:"now"`)
/// is a word to search for, not the clock.
fn has_date_math(root: &SyntaxNode) -> bool {
    root.descendants().any(|node| match node.kind() {
        K::RangeQuery => node
            .children_with_tokens()
            .filter_map(|element| element.into_token())
            .any(|token| {
                matches!(token.kind(), K::RangeTerm | K::Phrase)
                    && token.text().trim_matches('"').starts_with("now")
            }),
        K::TermQuery | K::PhraseQuery => {
            let text = node.text().to_string();
            let bound = text.trim_start_matches(['>', '<', '=']);
            bound.len() < text.len() && bound.trim_matches('"').starts_with("now")
                || (bound.is_empty() && quoted_bound_follows(&node))
        }
        _ => false,
    })
}

/// Whether the comparison `node` (`t:>=`, `t:<`) is followed by a quoted bound of date math
/// (`t:>="now-1d"`): the parser reads the quoted bound as a clause of its own after the clause.
fn quoted_bound_follows(node: &SyntaxNode) -> bool {
    // The bound comes after the clause the comparison is in, however many nodes that is wrapped in:
    // `t:>="now"`, `NOT t:>=...`, `-t:>=...` (a modifier), `t:(>="now")` (a group). Go up until a
    // node has a next sibling.
    let mut current = node.clone();
    loop {
        if let Some(next) = current.next_sibling() {
            return next.kind() == K::PhraseQuery
                && next.text().to_string().trim_matches('"').starts_with("now");
        }
        match current.parent() {
            Some(parent) => current = parent,
            None => return false,
        }
    }
}

/// Whether `text` reads the clock: date math in a range. Text that does not parse, and text with
/// no query in it, might, so it is taken to.
pub(super) fn time_relative(text: &str) -> bool {
    let trees = trees(text);
    trees.is_empty() || trees.iter().any(has_date_math)
}

/// `text` as it is, when it reads no clock. [`NotRebasable::Malformed`] when the text does not
/// parse or holds no query, [`NotRebasable::Unsupported`] when a range has date math.
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = now;
    let trees = trees(text);
    if trees.is_empty() {
        return Err(NotRebasable::Malformed);
    }
    if trees.iter().any(has_date_math) {
        return Err(NotRebasable::Unsupported);
    }
    Ok(Rebase::Rewritten {
        text: text.to_owned(),
        substitutions: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backtest::source_filter;
    use opentide_core::LanguageId;

    #[test]
    fn a_comparison_followed_by_a_quoted_bound_is_date_math_only_when_the_bound_starts_with_now() {
        // The quoted bound is a clause of its own after the comparison: a phrase that is not
        // date math, and a word that starts with `now` but is no phrase, are neither the clock.
        assert!(time_relative("t:>=\"now-1d\""));
        assert!(time_relative("t:<\"now\""));
        assert!(!time_relative("t:>=\"2020-01-01\""));
        assert!(!time_relative("t:<\"yesterday\" AND x:y"));
        assert!(!time_relative("t:>= nowhere"));
        assert_eq!(
            rebase("t:>=\"2020-01-01\"", at()),
            Ok(Rebase::Rewritten {
                text: "t:>=\"2020-01-01\"".to_owned(),
                substitutions: 0
            })
        );
        assert_eq!(
            rebase("t:>=\"now-1d\"", at()),
            Err(NotRebasable::Unsupported)
        );
    }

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
            "netconn_ipv4:192.168.0.0/24 AND process_name:cmd.exe",
            "netconn_ipv6:\"2001:db8::/127\"",
        ] {
            assert_eq!(classify(text), QueryShape::RowWise, "`{text}`");
        }
    }

    #[test]
    fn text_that_does_not_parse_or_holds_no_query_is_not_told_reads_the_clock_and_is_malformed() {
        for text in [
            "",
            "   ",
            "\n",
            "device_name:10.0.0.0/8",
            "a:b AND (",
            "a:\"unclosed",
            "a:[1 TO",
        ] {
            assert_eq!(classify(text), QueryShape::Unknown, "`{text}`");
            assert!(time_relative(text), "`{text}`");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "`{text}`");
            assert_eq!(source_filter(LanguageId::Lucene, text), None, "`{text}`");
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
            "netconn_ipv4:192.168.0.0/24",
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
            "t:[now-1h TO \"now\"]",
            "t:[\"now-1h\" TO *]",
            "t:>now-1h",
            "t:>=now-1d AND u:b",
            "t:<now",
            "t:<=now",
            "t:>=\"now-1d\"",
            "t:>\"now-1h\"",
            "t:<\"now\"",
            "t:<=\"now/d\" AND a:b",
            "NOT t:>=\"now-1d\"",
            "-t:>=\"now-1d\"",
            "+t:>=\"now-1d\"",
            "!t:>=\"now-1d\"",
            "a:b AND NOT t:>=\"now-1d\"",
            "t:(>=\"now-1d\")",
            "a:b -t:<\"now\" c:d",
            // Every product but Carbon Black reads one regular expression from `/` to `/`.
            "netconn_ipv4:10.0.0.0/8 AND t:[now-1h TO now] AND netconn_ipv4:192.168.0.0/16",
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
    fn a_word_that_is_now_or_a_comparison_with_no_now_is_not_the_clock() {
        for text in [
            "a:now",
            "a:\"now\"",
            "a:>5",
            "a:>=2026-01-01",
            "now",
            "a:<b",
        ] {
            assert!(!time_relative(text), "`{text}`");
        }
    }

    #[test]
    fn the_query_is_detection_logic_so_it_is_no_source_filter() {
        for text in [
            "source:fw AND NOT user:root",
            "*",
            "a:b",
            "t:[now-1h TO now]",
            "",
        ] {
            assert_eq!(source_filter(LanguageId::Lucene, text), None, "`{text}`");
        }
    }
}

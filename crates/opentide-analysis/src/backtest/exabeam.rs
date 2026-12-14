//! The Exabeam Query Language: the shape of a query, whether its time functions need rebasing,
//! how to rebase them, and its source filter (issue 06b).
//!
//! Everything is read off the typed syntax tree of the query (`opentide_exabeam::syntax_tree`,
//! which is `None` for text that does not parse), never the text. A query that does not parse, or
//! holds no query (the empty text), is [`QueryShape::Unknown`], time-relative and
//! [`NotRebasable::Malformed`].
//!
//! # Shape
//!
//! A query is [`QueryShape::RowWise`] when it is a filter (field terms, ranges, lists, filter
//! functions such as `RGX(...)`, `AND`, `OR`, `NOT`), with at most `FROM`, `WHERE`, `AS`, a
//! `SELECT` of fields and `RGX_EXTRACT` columns, and an `ORDER-BY` (which changes the order and
//! not which rows there are). It is not when it has a `GROUP-BY`, an aggregate column (`COUNT`,
//! `MIN`, `MAX`, `SUM`, `AVG`), `SELECT DISTINCT`, a `LIMIT` (which cuts the rows to the first
//! ones, so a run sees other rows than the span does) or a `FOREACH`. What the tree does not show is
//! not told: a column function the language does not list, and a context table (`user IN "Table"."Column"`),
//! whose rows live in the tenant.
//!
//! # Time
//!
//! The language has no clock: its time fields take absolute ranges. A query that parses reads
//! none, and [`rebase`](super::rebase) gives it back as it is.
//!
//! # Source filter
//!
//! The filter of the first statement: its implicit filter and the filters of its `WHERE` clauses,
//! all of which are applied before the statement's aggregation, joined with `AND`. The sources are
//! the tables its `FROM` clauses name, none when it has none. A statement with no filter, and a
//! query that starts with a `FOREACH`, have none.

use jiff::Timestamp;
use opentide_exabeam::{SyntaxKind as K, SyntaxNode};

use super::classify::{Operators, combine};
use super::{NotRebasable, QueryShape, Rebase, SourceFilter};
use QueryShape::{Aggregating, RowWise, Unknown};

/// The functions of a `SELECT` column, by upper-case name, with their class: the five
/// aggregations the language has (`opentide_exabeam::check`'s `AGGREGATES`) and `RGX_EXTRACT`,
/// which reads one event and writes one. A name not listed is not told. A test holds it sorted.
pub(super) const COLUMN_FUNCTIONS: Operators = Operators::new(&[
    ("AVG", Aggregating),
    ("COUNT", Aggregating),
    ("MAX", Aggregating),
    ("MIN", Aggregating),
    ("RGX_EXTRACT", RowWise),
    ("SUM", Aggregating),
]);

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    let Some(root) = tree(text) else {
        return Unknown;
    };
    combine(root.descendants().filter_map(|node| part(&node)))
}

/// The tree of `text` when it parses clean and holds a query: the empty text is none.
fn tree(text: &str) -> Option<SyntaxNode> {
    let root = opentide_exabeam::syntax_tree(text)?;
    root.children().any(|node| is_query(&node)).then_some(root)
}

/// Whether the child `node` of the root is a query: a filter alone (a query that is nothing but one
/// has no statement around it), or a statement with a part.
fn is_query(node: &SyntaxNode) -> bool {
    match node.kind() {
        K::Filter => true,
        K::Statement | K::ForeachStatement => node.children().next().is_some(),
        _ => false,
    }
}

/// The class of one node of the tree, `None` for the ones that say nothing of it.
fn part(node: &SyntaxNode) -> Option<QueryShape> {
    match node.kind() {
        K::Statement | K::Filter => Some(RowWise),
        K::ForeachStatement | K::GroupByClause | K::LimitClause => Some(Aggregating),
        K::ContextTerm => Some(Unknown),
        K::SelectClause if is_distinct(node) => Some(Aggregating),
        K::Aggregate => Some(node.first_token().map_or(Unknown, |name| {
            COLUMN_FUNCTIONS.shape(&name.text().to_ascii_uppercase())
        })),
        _ => None,
    }
}

/// Whether the `SELECT` clause `node` is `SELECT DISTINCT`.
fn is_distinct(node: &SyntaxNode) -> bool {
    node.children_with_tokens()
        .filter_map(|element| element.into_token())
        .any(|token| token.kind() == K::Keyword && token.text().eq_ignore_ascii_case("DISTINCT"))
}

/// Whether `text` reads the clock. The language has none, so only text that does not parse, or
/// holds no query, might.
pub(super) fn time_relative(text: &str) -> bool {
    tree(text).is_none()
}

/// `text` as it is: the language has no clock to move. [`NotRebasable::Malformed`] when the text
/// does not parse or holds no query.
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = now;
    tree(text).ok_or(NotRebasable::Malformed)?;
    Ok(Rebase::Rewritten {
        text: text.to_owned(),
        substitutions: 0,
    })
}

/// The filter of the first statement, and the tables it reads.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let root = tree(text)?;
    let first = root.first_child()?;
    let mut filters: Vec<String> = Vec::new();
    let mut tables: Vec<String> = Vec::new();
    let parts: Vec<SyntaxNode> = match first.kind() {
        K::Filter => vec![first],
        K::Statement => first.children().collect(),
        _ => return None,
    };
    for part in parts {
        match part.kind() {
            K::Filter => filters.push(part.text().to_string()),
            K::WhereClause => filters.extend(
                part.children()
                    .filter(|child| child.kind() == K::Filter)
                    .map(|child| child.text().to_string()),
            ),
            K::FromClause => tables.extend(
                part.children()
                    .filter(|child| child.kind() == K::TableName)
                    .map(|child| child.text().to_string()),
            ),
            _ => {}
        }
    }
    let query = match filters.as_slice() {
        [] => return None,
        [only] => only.trim().to_owned(),
        several => several
            .iter()
            .map(|filter| format!("({})", filter.trim()))
            .collect::<Vec<_>>()
            .join(" AND "),
    };
    Some(SourceFilter::new(tables, query))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at() -> Timestamp {
        "2026-12-04T01:00:00Z".parse().unwrap()
    }

    #[test]
    fn the_column_functions_are_sorted_without_a_duplicate() {
        assert!(COLUMN_FUNCTIONS.is_sorted());
    }

    #[test]
    fn every_aggregation_of_the_language_is_classified() {
        for name in ["COUNT", "MIN", "MAX", "SUM", "AVG"] {
            assert_eq!(COLUMN_FUNCTIONS.shape(name), Aggregating, "{name}");
        }
        assert_eq!(COLUMN_FUNCTIONS.shape("RGX_EXTRACT"), RowWise);
        assert_eq!(COLUMN_FUNCTIONS.shape("MEDIAN"), Unknown);
        assert_eq!(COLUMN_FUNCTIONS.names().count(), 6);
    }

    #[test]
    fn a_filter_is_row_wise() {
        for text in [
            "subject:\"network\"",
            "a:1 AND b:2",
            "a:1 OR b:2",
            "NOT a:1",
            "(a:1 OR b:2) AND c:[1 TO 5]",
            "a=(x, y)",
            "RGX(\"x\")",
            "free text",
            "FROM events WHERE a:1",
            "SELECT a, b WHERE a:1",
            "SELECT RGX_EXTRACT(a, \"x\") AS b WHERE a:1",
            "WHERE a:1 ORDER-BY a DESC",
            "a:1 | b:2",
        ] {
            assert_eq!(classify(text), RowWise, "`{text}`");
        }
    }

    #[test]
    fn a_grouping_an_aggregate_a_limit_or_a_foreach_is_not_row_wise() {
        for text in [
            "a:1 GROUP-BY b",
            "SELECT b, COUNT(*) AS n GROUP-BY b",
            "SELECT SUM(bytes) WHERE a:1",
            "SELECT MIN(bytes) WHERE a:1",
            "SELECT max(bytes) WHERE a:1",
            "SELECT AVG(bytes) WHERE a:1",
            "SELECT DISTINCT a WHERE a:1",
            "SELECT distinct a WHERE a:1",
            "a:1 LIMIT 5",
            "a:1 | FOREACH user [ b:2 ] LIMIT 3",
            "SELECT DISTINCT src_host, SUM(bytes_out) AS sent WHERE subject:\"network\" GROUP-BY src_host ORDER-BY sent DESC",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn an_aggregation_in_a_later_statement_counts() {
        assert_eq!(classify("a:1 | b:2 GROUP-BY c"), Aggregating);
        assert_eq!(classify("a:1 GROUP-BY c | b:2"), Aggregating);
    }

    #[test]
    fn what_the_tree_does_not_show_is_not_told() {
        assert_eq!(classify("user IN \"Admins\".\"Name\""), Unknown);
        assert_eq!(classify("SELECT MEDIAN(a) WHERE b:1"), Unknown);
        // An aggregation outweighs a part that is not told.
        assert_eq!(
            classify("user IN \"Admins\".\"Name\" GROUP-BY a"),
            Aggregating
        );
    }

    #[test]
    fn text_that_does_not_parse_or_holds_no_query_is_not_told_reads_the_clock_and_is_malformed() {
        for text in ["", "  ", "a:1 AND", "a:(", "SELECT a FROM"] {
            assert_eq!(classify(text), Unknown, "`{text}`");
            assert!(time_relative(text), "`{text}`");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "`{text}`");
            assert_eq!(source_filter(text), None, "`{text}`");
        }
    }

    #[test]
    fn a_query_that_parses_reads_no_clock_and_is_its_own_rebase() {
        for text in [
            "a:1",
            "time:[2026-11-01T00:00:00Z TO *] AND a:1",
            "a:1 GROUP-BY b",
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
    fn the_source_filter_is_the_filter_of_the_first_statement() {
        let filter = source_filter("subject:\"network\" AND NOT dest_ip:[10.0.0.0/8]").unwrap();
        assert!(filter.sources.is_empty());
        assert_eq!(
            filter.count_query,
            "subject:\"network\" AND NOT dest_ip:[10.0.0.0/8]"
        );
        let filter = source_filter(
            "SELECT DISTINCT src_host, SUM(bytes_out) AS sent\nWHERE subject:\"network\" AND a:1\nGROUP-BY src_host",
        )
        .unwrap();
        assert_eq!(filter.count_query, "subject:\"network\" AND a:1");
    }

    #[test]
    fn the_filters_of_a_statement_are_all_applied_before_its_aggregation() {
        let filter = source_filter("a:1 WHERE b:2 GROUP-BY c").unwrap();
        assert_eq!(filter.count_query, "(a:1) AND (b:2)");
        let filter = source_filter("WHERE a:1 OR b:2 WHERE c:3").unwrap();
        assert_eq!(filter.count_query, "(a:1 OR b:2) AND (c:3)");
    }

    #[test]
    fn the_sources_are_the_tables_the_statement_reads() {
        let filter = source_filter("FROM events WHERE a:1").unwrap();
        assert_eq!(filter.sources, ["events"]);
        assert_eq!(filter.count_query, "a:1");
    }

    #[test]
    fn only_the_first_statement_is_the_source() {
        let filter = source_filter("a:1 | b:2").unwrap();
        assert_eq!(filter.count_query, "a:1");
    }

    #[test]
    fn a_query_with_no_filter_or_that_starts_with_foreach_names_no_source() {
        assert_eq!(source_filter("SELECT a"), None);
        assert_eq!(source_filter("SELECT COUNT(*) GROUP-BY a"), None);
        assert_eq!(source_filter("FOREACH user [ b:2 ] LIMIT 3"), None);
    }
}

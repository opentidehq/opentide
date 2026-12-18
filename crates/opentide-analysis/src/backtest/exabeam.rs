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
//! The source only, never the detection logic: the spec counts "the table, index, data view,
//! repository or stream, before the detection logic", and a count with the rule's own filter would
//! report a rule that is correctly quiet as `no_data`. In the language the source is `product` and
//! `vendor` (the Common Information Model's fields for what produced the event); the other fields
//! (`activity_type`, `outcome`, `src_ip`, ...) are the rule's. The filter is the `product` terms
//! (else the `vendor` terms) of the first filter of the first statement, joined by `AND` with the
//! other of the two when it has both. A filter that follows a `GROUP-BY`, a `LIMIT`, an aggregate or a
//! `SELECT DISTINCT` is on their output and not on the events, so it is not read; neither is a term
//! whose field a column is aliased as (`SELECT a AS product WHERE product:x`). Only a term that is a top-level conjunct counts (not one under `OR`, `NOT` or a
//! group, nor a comparison or range), and a value that is all wildcard is none. `None` when the
//! statement has no such term or two of the primary field.
//!
//! `|` between statements is a pipeline, not a union: each statement works on the output of the one
//! before, so the events all come from the first statement and its source is the query's. A
//! `FOREACH` inside a statement reads the same events.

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

/// What a node of the tree says of the shape of the query it is in.
#[derive(Debug, Clone, Copy)]
enum Part {
    /// Nothing: a node a filter or a column is made of.
    Neutral,
    /// That class, wherever the node is.
    Shape(QueryShape),
    /// A `SELECT`: aggregating when `DISTINCT`, nothing else.
    Select,
    /// A column function: the class `COLUMN_FUNCTIONS` gives its name.
    Column,
}

/// Every node kind of the tree (`opentide_exabeam::debug_node_kinds`) with what it says. A test
/// lists the tree's kinds against this table, so a kind added to the grammar fails it until it is
/// classified here; a kind the table does not list is [`Unknown`], never row-wise.
const NODES: &[(K, Part)] = &[
    (K::SourceFile, Part::Neutral),
    (K::Statement, Part::Shape(RowWise)),
    (K::ForeachStatement, Part::Shape(Aggregating)),
    (K::SelectClause, Part::Select),
    (K::Column, Part::Neutral),
    (K::Aggregate, Part::Column),
    (K::FromClause, Part::Neutral),
    (K::WhereClause, Part::Neutral),
    (K::AsClause, Part::Neutral),
    (K::GroupByClause, Part::Shape(Aggregating)),
    // Changes the order and not which rows there are.
    (K::OrderByClause, Part::Neutral),
    // Cuts the rows to the first ones, so a run sees other rows than the span does.
    (K::LimitClause, Part::Shape(Aggregating)),
    (K::Alias, Part::Neutral),
    (K::TableName, Part::Neutral),
    // A filter, however it is written, selects rows one by one.
    (K::Filter, Part::Shape(RowWise)),
    (K::OrExpression, Part::Neutral),
    (K::AndExpression, Part::Neutral),
    (K::NotExpression, Part::Neutral),
    (K::Group, Part::Neutral),
    (K::FieldTerm, Part::Neutral),
    // `user IN "Table"."Column"`: the rows of the table live in the tenant.
    (K::ContextTerm, Part::Shape(Unknown)),
    (K::ContextTable, Part::Neutral),
    (K::Call, Part::Neutral),
    (K::FreeText, Part::Neutral),
    (K::List, Part::Neutral),
    (K::Range, Part::Neutral),
    (K::FieldName, Part::Neutral),
];

/// What the table says of the kind `kind`; `None` for a kind it does not list.
fn listed(kind: K) -> Option<Part> {
    NODES
        .iter()
        .find(|(listed, _)| *listed == kind)
        .map(|(_, part)| *part)
}

/// The class of one node of the tree, `None` for the ones that say nothing of it.
fn part(node: &SyntaxNode) -> Option<QueryShape> {
    let Some(part) = listed(node.kind()) else {
        return Some(Unknown);
    };
    match part {
        Part::Neutral => None,
        Part::Shape(shape) => Some(shape),
        Part::Select => is_distinct(node).then_some(Aggregating),
        Part::Column => Some(node.first_token().map_or(Unknown, |name| {
            COLUMN_FUNCTIONS.shape(&name.text().to_ascii_uppercase())
        })),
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

/// The fields that name what produced an event, in the order the source is taken from them.
const SOURCE_FIELDS: [&str; 2] = ["product", "vendor"];

/// The `product` and `vendor` terms of the first filter of the first statement, and a query that
/// counts their events.
///
/// Only the first filter counts, and only while nothing aggregates before it: a filter that follows a
/// `GROUP-BY`, a `LIMIT`, an aggregate or a `SELECT DISTINCT` is a filter on the output of that part,
/// not on the events. `None` when a column of the statement is aliased as a source field (`SELECT a AS
/// product WHERE product:x`): the term then names the alias.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let root = tree(text)?;
    let first = root.first_child()?;
    let filter = match first.kind() {
        K::Filter => first.clone(),
        K::Statement => first_filter(&first)?,
        _ => return None,
    };
    let aliased = first
        .descendants()
        .filter(|node| node.kind() == K::Alias)
        .any(|alias| {
            let name = alias.text().to_string();
            SOURCE_FIELDS
                .iter()
                .any(|field| field.eq_ignore_ascii_case(&name))
        });
    if aliased {
        return None;
    }
    let expression = filter.first_child()?;
    let conjuncts: Vec<SyntaxNode> = match expression.kind() {
        K::FieldTerm => vec![expression],
        K::AndExpression => expression.children().collect(),
        _ => Vec::new(),
    };
    let terms: Vec<(&'static str, String, Vec<String>)> =
        conjuncts.iter().filter_map(source_term).collect();
    let field = SOURCE_FIELDS
        .iter()
        .find(|field| terms.iter().any(|(name, _, _)| name == *field))?;
    let mut primary = terms.iter().filter(|(name, _, _)| name == field);
    let (_, _, values) = primary.next()?;
    if primary.next().is_some() {
        return None;
    }
    let query = terms
        .iter()
        .map(|(_, text, _)| text.as_str())
        .collect::<Vec<_>>()
        .join(" AND ");
    Some(SourceFilter::new(values.clone(), query))
}

/// The first filter of `statement` (its implicit filter or the filter of its first `WHERE`), when
/// no clause that groups, limits or aggregates comes before it.
fn first_filter(statement: &SyntaxNode) -> Option<SyntaxNode> {
    for part in statement.children() {
        match part.kind() {
            K::Filter => return Some(part),
            K::WhereClause => return part.children().find(|child| child.kind() == K::Filter),
            K::GroupByClause | K::LimitClause => return None,
            K::SelectClause if aggregates(&part) => return None,
            _ => {}
        }
    }
    None
}

/// Whether the `SELECT` clause `node` reads a group of events: `DISTINCT`, or an aggregate column.
fn aggregates(node: &SyntaxNode) -> bool {
    is_distinct(node)
        || node
            .descendants()
            .any(|column| part(&column) == Some(Aggregating))
}

/// `product:"Okta"`, `vendor=(a, b)`: the source term `node` is, with its field, its text and the
/// values it tests, when it is one.
fn source_term(node: &SyntaxNode) -> Option<(&'static str, String, Vec<String>)> {
    if node.kind() != K::FieldTerm {
        return None;
    }
    let parts: Vec<_> = node
        .children_with_tokens()
        .filter(|element| element.kind() != K::Whitespace)
        .collect();
    let [field, operator, value] = parts.as_slice() else {
        return None;
    };
    let name = field
        .as_node()
        .filter(|n| n.kind() == K::FieldName)?
        .text()
        .to_string();
    let field = SOURCE_FIELDS.iter().find(|field| **field == name)?;
    if !matches!(operator.kind(), K::Colon | K::Eq | K::EqEq) {
        return None;
    }
    let words: Vec<String> = if let Some(token) = value.as_token() {
        if !matches!(token.kind(), K::Word | K::String) {
            return None;
        }
        vec![token.text().to_owned()]
    } else {
        let list = value.as_node().filter(|node| node.kind() == K::List)?;
        list.children_with_tokens()
            .filter_map(|element| element.into_token())
            .filter(|token| matches!(token.kind(), K::Word | K::String))
            .map(|token| token.text().to_owned())
            .collect()
    };
    let values: Vec<String> = words
        .iter()
        .map(|word| word.trim_matches('"').to_owned())
        .collect();
    let useful = !values.is_empty()
        && values
            .iter()
            .all(|value| !value.is_empty() && !value.chars().all(|c| c == '*'));
    useful.then(|| (*field, node.text().to_string(), values))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_text_whose_tree_is_only_an_error_holds_no_query() {
        // `/* c */` parses, to a tree of one `Error` node: it is no filter and no statement.
        for text in ["/* c */", "/* a */ /* b */"] {
            assert_eq!(classify(text), Unknown, "{text:?}");
            assert!(time_relative(text), "{text:?}");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "{text:?}");
        }
        assert_eq!(classify("a:b"), RowWise);
    }

    fn at() -> Timestamp {
        "2026-12-04T01:00:00Z".parse().unwrap()
    }

    #[test]
    fn the_column_functions_are_sorted_without_a_duplicate() {
        assert!(COLUMN_FUNCTIONS.is_sorted());
    }

    #[test]
    fn every_aggregation_of_the_language_is_classified() {
        for name in opentide_exabeam::check::AGGREGATES {
            assert_eq!(COLUMN_FUNCTIONS.shape(name), Aggregating, "{name}");
        }
        assert_eq!(COLUMN_FUNCTIONS.shape("RGX_EXTRACT"), RowWise);
        assert_eq!(COLUMN_FUNCTIONS.shape("MEDIAN"), Unknown);
        assert_eq!(
            COLUMN_FUNCTIONS.names().count(),
            opentide_exabeam::check::AGGREGATES.len() + 1,
            "COLUMN_FUNCTIONS lists a name that is neither an aggregation nor RGX_EXTRACT"
        );
    }

    #[test]
    fn every_node_kind_of_the_tree_is_classified_and_the_table_lists_only_those() {
        let kinds = opentide_exabeam::debug_node_kinds();
        assert_eq!(kinds.len(), 27, "the grammar has gained or lost node kinds");
        for kind in &kinds {
            assert!(
                NODES
                    .iter()
                    .any(|(listed, _)| format!("{listed:?}") == *kind),
                "`{kind}` has no class in NODES"
            );
        }
        for (listed, _) in NODES {
            assert!(
                kinds.contains(&format!("{listed:?}")),
                "NODES lists `{listed:?}`, which the tree does not have"
            );
        }
        assert_eq!(NODES.len(), kinds.len());
    }

    #[test]
    fn a_node_kind_the_table_does_not_list_is_not_told() {
        // `Error` is a kind of the tree that a clean parse never has: it is not in the table.
        assert!(listed(K::Error).is_none());
        assert!(listed(K::Filter).is_some());
        let tree = opentide_exabeam::syntax_tree("a:1").unwrap();
        assert_eq!(part(&tree.first_child().unwrap()), Some(RowWise));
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

    fn sources(text: &str) -> Option<(Vec<String>, String)> {
        source_filter(text).map(|filter| (filter.sources, filter.count_query))
    }

    fn found(sources: &[&str], count: &str) -> Option<(Vec<String>, String)> {
        Some((
            sources.iter().map(|s| (*s).to_owned()).collect(),
            count.to_owned(),
        ))
    }

    #[test]
    fn the_source_is_the_product_of_the_first_statement_and_never_the_detection_logic() {
        assert_eq!(
            sources("product:\"Okta\" AND activity_type:\"app-login\" AND outcome:\"failure\""),
            found(&["Okta"], "product:\"Okta\"")
        );
        assert_eq!(
            sources("vendor=Microsoft src_ip:[10.0.0.0/8]"),
            found(&["Microsoft"], "vendor=Microsoft")
        );
        assert_eq!(
            sources("SELECT user WHERE product:\"Okta\" AND outcome:\"failure\" ORDER-BY user"),
            found(&["Okta"], "product:\"Okta\"")
        );
        assert_eq!(
            sources("product:\"Okta\" AND outcome:\"failure\" GROUP-BY user"),
            found(&["Okta"], "product:\"Okta\"")
        );
        // The same filter after an aggregate is on its output.
        assert_eq!(
            source_filter(
                "SELECT COUNT(*) AS n WHERE product:\"Okta\" AND outcome:\"failure\" GROUP-BY user"
            ),
            None
        );
    }

    #[test]
    fn a_detection_predicate_is_not_in_the_count() {
        let filter = source_filter("product:Okta AND outcome:failure AND user:admin").unwrap();
        assert_eq!(filter.count_query, "product:Okta");
        assert!(!filter.count_query.contains("outcome"));
        assert_eq!(source_filter("outcome:failure AND user:admin"), None);
    }

    #[test]
    fn the_vendor_narrows_a_product_and_is_the_source_without_one() {
        assert_eq!(
            sources("vendor:Okta product:\"Identity\""),
            found(&["Identity"], "vendor:Okta AND product:\"Identity\"")
        );
        assert_eq!(sources("vendor:Okta"), found(&["Okta"], "vendor:Okta"));
    }

    #[test]
    fn a_list_of_products_is_each_one_a_source() {
        assert_eq!(
            sources("product:(Okta, \"Azure AD\") AND a:1"),
            found(&["Okta", "Azure AD"], "product:(Okta, \"Azure AD\")")
        );
    }

    #[test]
    fn only_the_first_filter_of_the_first_statement_counts() {
        assert_eq!(
            sources("WHERE product:Okta"),
            found(&["Okta"], "product:Okta")
        );
        assert_eq!(
            sources("FROM events WHERE product:Okta AND a:1"),
            found(&["Okta"], "product:Okta")
        );
        // A later `WHERE` of a statement is not read, and nor is a filter in a later statement.
        assert_eq!(sources("WHERE a:1 WHERE product:Okta"), None);
        assert_eq!(sources("FROM events WHERE a:1 WHERE product:Okta"), None);
        assert_eq!(sources("a:1 | product:Okta"), None);
        // A filter that does not start with a clause keyword is one filter, with `WHERE` as a word
        // in it: its terms are all conjuncts.
        assert_eq!(
            sources("product:Okta WHERE vendor:Okta"),
            found(&["Okta"], "product:Okta AND vendor:Okta")
        );
    }

    #[test]
    fn a_filter_after_a_group_a_limit_or_an_aggregate_is_on_their_output_so_it_is_no_source() {
        for text in [
            "GROUP-BY c WHERE product:x",
            "SELECT a GROUP-BY c WHERE product:x",
            "SELECT a LIMIT 5 WHERE product:x",
            "SELECT a ORDER-BY a LIMIT 5 WHERE product:x",
            "SELECT COUNT(*) AS n WHERE product:x",
            "SELECT SUM(bytes) WHERE product:x",
            "SELECT DISTINCT a WHERE product:x",
            "SELECT MAX(a) AS m GROUP-BY b WHERE product:x",
        ] {
            assert_eq!(source_filter(text), None, "`{text}`");
        }
        // A clause that does not aggregate before the filter does not stop it.
        assert_eq!(
            sources("SELECT a, RGX_EXTRACT(b, \"x\") AS c WHERE product:x"),
            found(&["x"], "product:x")
        );
        assert_eq!(
            sources("ORDER-BY a WHERE product:x"),
            found(&["x"], "product:x")
        );
    }

    #[test]
    fn a_column_aliased_as_a_source_field_makes_the_term_name_the_alias() {
        for text in [
            "SELECT a AS product WHERE product:x",
            "SELECT a AS vendor WHERE vendor:x",
            "SELECT a AS PRODUCT WHERE product:x",
            "WHERE product:x SELECT a AS product",
        ] {
            assert_eq!(source_filter(text), None, "`{text}`");
        }
        // An alias of another name is no reason.
        assert_eq!(
            sources("SELECT a AS product_x WHERE product:x"),
            found(&["x"], "product:x")
        );
    }

    #[test]
    fn a_term_that_is_not_a_plain_top_level_conjunct_is_no_source() {
        for text in [
            "product:Okta OR product:Azure",
            "NOT product:Okta",
            "(product:Okta)",
            "product:*",
            "product:\"*\"",
            "product:>5",
            "product:[a TO b]",
            "product!=Okta",
            "product_name:Okta",
            "Okta",
        ] {
            assert_eq!(source_filter(text), None, "`{text}`");
        }
    }

    #[test]
    fn two_terms_of_the_primary_field_cannot_be_summed_by_one_count() {
        assert_eq!(sources("product:Okta AND product:Azure"), None);
        assert_eq!(sources("vendor:a vendor:b"), None);
        assert_eq!(
            sources("product:Okta vendor:a vendor:b"),
            found(&["Okta"], "product:Okta AND vendor:a AND vendor:b")
        );
    }

    #[test]
    fn the_pipe_is_a_pipeline_so_the_first_statement_is_the_source() {
        assert_eq!(
            sources("product:Okta | product:Azure"),
            found(&["Okta"], "product:Okta")
        );
        assert_eq!(sources("outcome:1 | product:Okta"), None);
    }

    #[test]
    fn a_query_that_starts_with_foreach_or_has_no_filter_names_no_source() {
        assert_eq!(source_filter("SELECT a"), None);
        assert_eq!(source_filter("SELECT COUNT(*) GROUP-BY a"), None);
        assert_eq!(source_filter("FOREACH user [ product:Okta ] LIMIT 3"), None);
    }
}

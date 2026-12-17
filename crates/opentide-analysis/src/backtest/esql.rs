//! ES|QL (Elastic): the shape of a query, whether its time functions need rebasing, and how to
//! rebase them (issue 3836).
//!
//! Everything is read off the tree of the query (`opentide_esql::parser::parse`), never the text,
//! so a command name, `NOW` or a `LIMIT` in a string or a comment counts for nothing. A query that
//! does not parse, or holds no query (the empty text, `SET` alone, comments alone), is
//! [`QueryShape::Unknown`], time-relative and [`NotRebasable::Malformed`].
//!
//! # Shape
//!
//! A query is [`QueryShape::RowWise`] when it reads documents with `FROM` and every command of its
//! own pipeline works on one row at a time: [`ROW_WISE_COMMANDS`] (`WHERE`, `EVAL`, `KEEP`,
//! `DROP`, `RENAME`, `DISSECT`, `GROK`, `ENRICH`). `METADATA _id` after `FROM` changes the
//! columns, not the rows. The list is of what is safe, not of what is known to be unsafe: a command
//! that is not on it is [`QueryShape::Aggregating`], and so is a command the grammar does not
//! know (it parses, as Kibana drops it and runs the rest), so that a command added to ES|QL
//! is never folded until it is read here. These are refused, among others:
//!
//! - `STATS` and `INLINE STATS`, which aggregate;
//! - `LIMIT`, `SORT` and `SAMPLE`, which keep some rows: a run sees other rows than the span does;
//! - `MV_EXPAND`, `LOOKUP JOIN` and every other join, `FORK`, `CHANGE_POINT`, `COMPLETION` and
//!   `RERANK`, which add, drop or order rows by what the others are;
//! - a source command that is not `FROM` (`ROW`, `SHOW`, `TS`, `PROMQL`, `EXPLAIN`): `ROW` and
//!   `SHOW` read no documents, and the others are not read here.
//!
//! A subquery in the `FROM` list or in an `IN` is refused too: it is a query of its own, with
//! commands of its own that are not read.
//!
//! # Time
//!
//! The clock is `NOW()` (the function name in any case, as a call: a field or a string called
//! `now` is not one) and the query parameters (`?`, `?name`, `?_tstart` and `?_tend` too), which
//! the rule or the caller binds to an instant. Either makes the query time-relative and
//! [`NotRebasable::Unsupported`]: it is not rewritten, so that the planner does not fold it and
//! replays it as written. Every other query that parses reads no clock, and
//! [`rebase`](super::rebase) gives it back as it is.
//!
//! # Source filter
//!
//! None, and the dispatch in [`source_filter`](super::source_filter) has no arm for it: the
//! `FROM` is the rule's source, but counting it is the backtester's own (the Elastic backtester
//! counts the `FROM` of an ES|QL rule itself), and the text is not the place to read it.

use jiff::Timestamp;
use opentide_esql::{SyntaxKind as K, SyntaxNode};

use super::{NotRebasable, QueryShape, Rebase};

/// The processing commands that work on one row at a time: what they return for a row does not
/// depend on the other rows of the span.
///
/// `ENRICH` joins a row with a policy's rows by its own fields and never changes how many rows
/// there are.
const ROW_WISE_COMMANDS: [K; 8] = [
    K::WHERE_COMMAND,
    K::EVAL_COMMAND,
    K::KEEP_COMMAND,
    K::DROP_COMMAND,
    K::RENAME_COMMAND,
    K::DISSECT_COMMAND,
    K::GROK_COMMAND,
    K::ENRICH_COMMAND,
];

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    let Some(query) = tree(text).as_ref().and_then(query_of) else {
        return QueryShape::Unknown;
    };
    if is_row_wise(&query) {
        QueryShape::RowWise
    } else {
        QueryShape::Aggregating
    }
}

/// The tree of `text` when it parses clean and holds a query: the empty text, `SET` commands
/// alone and a text of comments are none.
fn tree(text: &str) -> Option<SyntaxNode> {
    let parse = opentide_esql::parser::parse(text);
    if !parse.errors.is_empty() {
        return None;
    }
    let root = SyntaxNode::new_root(parse.green);
    query_of(&root).is_some().then_some(root)
}

/// The pipeline of the tree: its `QUERY` node.
fn query_of(root: &SyntaxNode) -> Option<SyntaxNode> {
    root.children().find(|node| node.kind() == K::QUERY)
}

/// Whether the pipeline reads documents with `FROM` and holds nothing but row-wise commands after
/// it, with no subquery anywhere.
fn is_row_wise(query: &SyntaxNode) -> bool {
    let mut commands = query.children();
    commands
        .next()
        .is_some_and(|source| source.kind() == K::FROM_COMMAND)
        && commands.all(|command| ROW_WISE_COMMANDS.contains(&command.kind()))
        && !query
            .descendants()
            .any(|node| node.kind() == K::SOURCE_SUBQUERY)
}

/// Whether the tree reads the clock: a call of `NOW`, or a query parameter, which may be bound to
/// an instant. A field called `now` and a string `"now"` are neither.
fn reads_clock(root: &SyntaxNode) -> bool {
    root.descendants().any(|node| match node.kind() {
        K::PARAMETER => true,
        K::FUNCTION_CALL => node
            .first_child()
            .filter(|name| name.kind() == K::IDENTIFIER)
            .is_some_and(|name| name.text().to_string().eq_ignore_ascii_case("now")),
        _ => false,
    })
}

/// Whether `text` reads the clock: `NOW()` or a query parameter. Text that does not parse, and
/// text with no query in it, might, so it is taken to.
pub(super) fn time_relative(text: &str) -> bool {
    tree(text).is_none_or(|root| reads_clock(&root))
}

/// `text` as it is, when it reads no clock. [`NotRebasable::Malformed`] when the text does not
/// parse or holds no query, [`NotRebasable::Unsupported`] when it calls `NOW` or has a parameter.
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = now;
    let root = tree(text).ok_or(NotRebasable::Malformed)?;
    if reads_clock(&root) {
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
    use QueryShape::{Aggregating, RowWise, Unknown};
    use opentide_core::LanguageId;

    fn at() -> Timestamp {
        "2026-12-04T01:00:00Z".parse().unwrap()
    }

    #[test]
    fn the_issue_queries_are_row_wise() {
        assert_eq!(
            classify(
                "FROM hunt-main METADATA _id, _version, _index | WHERE event.category == \"authentication\" AND event.outcome == \"failure\" | KEEP _id, @timestamp, user.name, host.name"
            ),
            RowWise
        );
    }

    #[test]
    fn a_from_with_row_wise_commands_is_row_wise() {
        for text in [
            "FROM logs-*",
            "from logs-*",
            "FROM logs-* METADATA _id",
            "FROM logs-* METADATA _id, _index, _version",
            "FROM logs-*, winlogbeat-* | WHERE a == 1",
            "FROM remote:logs-* | WHERE a == 1",
            "FROM logs-* | WHERE a == 1 | WHERE b == 2",
            "FROM logs-* | EVAL x = TO_LOWER(user.name) | WHERE x == \"root\"",
            "FROM logs-* | KEEP @timestamp, user.*",
            "FROM logs-* | DROP message",
            "FROM logs-* | RENAME user.name AS u",
            "FROM logs-* | DISSECT message \"%{a} %{b}\"",
            "FROM logs-* | GROK message \"%{IP:ip}\"",
            "FROM logs-* | ENRICH policy ON host.name WITH owner",
            "FROM logs-* METADATA _id | WHERE a == 1 | EVAL b = a + 1 | DISSECT m \"%{x}\" | GROK m \"%{IP:ip}\" | ENRICH p ON h | RENAME b AS c | DROP a | KEEP _id, @timestamp, c",
            "SET unmapped_fields=\"nullify\"; FROM logs-* | WHERE a == 1",
            "FROM logs-*\n// a comment\n| WHERE a == 1 /* | STATS c = COUNT(*) */",
            "FROM logs-* | WHERE message LIKE \"*LIMIT 5*\"",
            "FROM logs-* | WHERE a == \"| STATS count(*)\"",
        ] {
            assert_eq!(classify(text), RowWise, "`{text}`");
        }
    }

    #[test]
    fn each_command_that_is_not_row_wise_makes_the_query_aggregating() {
        for text in [
            "FROM logs-* | STATS c = COUNT(*) BY host.name",
            "FROM logs-* | WHERE a == 1 | STATS c = COUNT(*)",
            "FROM logs-* | INLINE STATS c = COUNT(*) BY host.name",
            "FROM logs-* | LIMIT 10",
            "FROM logs-* | WHERE a == 1 | LIMIT 10",
            "FROM logs-* | SORT @timestamp DESC",
            "FROM logs-* | MV_EXPAND tags",
            "FROM logs-* | LOOKUP JOIN users ON user.name",
            "FROM logs-* | LEFT JOIN users ON user.name",
            "FROM logs-* | SAMPLE 0.1",
            "FROM logs-* | CHANGE_POINT c ON t",
            "FROM logs-* | COMPLETION x = prompt WITH { \"inference_id\": \"m\" }",
            "FROM logs-* | RERANK \"q\" ON message WITH { \"inference_id\": \"m\" }",
            "FROM logs-* | FORK (WHERE a == 1) (WHERE b == 2)",
            "FROM logs-* | FUSE",
            "FROM logs-* | DEDUP",
            "FROM logs-* | FILLNULL 0 ON a",
            // A command added to ES|QL after the grammar was written: it parses as an unknown
            // command and is never folded.
            "FROM logs-* | NOSUCHCOMMAND a b",
            // One refused command anywhere in the pipeline is enough.
            "FROM logs-* | WHERE a == 1 | LIMIT 5 | WHERE b == 2",
            "FROM logs-* | KEEP a | SORT a | KEEP a",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn a_source_command_that_is_not_from_is_aggregating() {
        for text in [
            "ROW a = 1",
            "ROW a = 1 | WHERE a == 1",
            "SHOW INFO",
            "TS metrics-* | WHERE a == 1",
            "FROM logs-* | FROM other-*",
            "WHERE a == 1",
            "EXPLAIN (FROM logs-*)",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn a_subquery_is_aggregating_wherever_it_is() {
        for text in [
            "FROM (FROM a | WHERE x == 1), b",
            "FROM (FROM a | STATS c = COUNT(*)), b | WHERE x == 1",
            "FROM logs-* | WHERE host.name IN (FROM watchlist | KEEP host.name)",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn text_that_does_not_parse_or_holds_no_query_is_not_told_reads_the_clock_and_is_malformed() {
        for text in [
            "",
            "   ",
            "\n",
            "// a comment",
            "/* a comment */",
            "SET unmapped_fields=\"nullify\";",
            "FROM",
            "FROM logs-* |",
            "FROM logs-* | WHERE",
            "FROM logs-* | WHERE (a == 1",
            "FROM logs-* | WHERE a ==",
            "FROM logs-* | WHERE a == \"unclosed",
            "FROM logs-* | KEEP",
            "FROM logs-* WHERE a == 1",
            "| WHERE a == 1",
        ] {
            assert_eq!(classify(text), Unknown, "`{text}`");
            assert!(time_relative(text), "`{text}`");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "`{text}`");
            assert_eq!(source_filter(LanguageId::Esql, text), None, "`{text}`");
        }
    }

    #[test]
    fn a_call_of_now_reads_the_clock_wherever_it_is_and_is_not_rebased() {
        for text in [
            "FROM logs-* | WHERE @timestamp > NOW() - 1 hour",
            "FROM logs-* | WHERE @timestamp > now() - 1 hour",
            "FROM logs-* | WHERE @timestamp > Now() - 1 hour",
            "FROM logs-* | EVAL age = DATE_DIFF(\"minutes\", @timestamp, NOW())",
            "FROM logs-* | EVAL t = NOW() | WHERE a == 1",
            "FROM logs-* | WHERE a == 1 AND (b == 2 OR @timestamp > NOW() - 5 minutes)",
            "FROM logs-* | STATS c = COUNT(*) WHERE @timestamp > NOW() - 1 hour",
            "FROM logs-* | WHERE a == 1 | EVAL x = TO_STRING(NOW())",
            "FROM logs-* | WHERE @timestamp > NOW ( ) - 1 hour",
            "FROM logs-* | WHERE @timestamp > /* c */ NOW() - 1 hour",
            "FROM logs-* | WHERE @timestamp > NOW() // c",
        ] {
            assert!(time_relative(text), "`{text}`");
            assert_eq!(
                rebase(text, at()),
                Err(NotRebasable::Unsupported),
                "`{text}`"
            );
        }
        // It is still a filter, which the planner must not fold.
        assert_eq!(
            classify("FROM logs-* | WHERE @timestamp > NOW() - 1 hour"),
            RowWise
        );
        assert_eq!(
            classify("FROM logs-* | EVAL t = NOW() | WHERE a == 1"),
            RowWise
        );
    }

    #[test]
    fn a_query_parameter_reads_the_clock_and_is_not_rebased() {
        for text in [
            "FROM logs-* | WHERE @timestamp >= ?_tstart AND @timestamp < ?_tend",
            "FROM logs-* | WHERE @timestamp >= ?_tstart",
            "FROM logs-* | WHERE @timestamp < ?_tend",
            "FROM logs-* | WHERE a == ?",
            "FROM logs-* | WHERE a == ?name",
            "FROM logs-* | WHERE a == ?1",
            "FROM logs-* | EVAL x = ?p | WHERE a == 1",
            "FROM logs-* | KEEP ??col",
        ] {
            assert!(time_relative(text), "`{text}`");
            assert_eq!(
                rebase(text, at()),
                Err(NotRebasable::Unsupported),
                "`{text}`"
            );
        }
    }

    #[test]
    fn a_query_without_now_or_a_parameter_reads_no_clock_and_is_its_own_rebase() {
        for text in [
            "FROM logs-*",
            "FROM logs-* | WHERE a == 1",
            // `now` as a string, a field, a comment, a quoted name, and another function.
            "FROM logs-* | WHERE a == \"NOW()\"",
            "FROM logs-* | WHERE message LIKE \"*now()*\"",
            "FROM logs-* | WHERE now == 1",
            "FROM logs-* | WHERE a.now == 1",
            "FROM logs-* | WHERE `now` == 1",
            "FROM logs-* | KEEP now",
            "FROM logs-* | WHERE a == 1 // NOW()",
            "FROM logs-* | WHERE a == 1 /* NOW() */",
            "FROM logs-* | WHERE @timestamp > DATE_PARSE(\"yyyy-MM-dd\", \"2026-01-01\")",
            "FROM logs-* | WHERE a == NOWHERE(1)",
            "FROM logs-* | WHERE a == knows(1)",
            "FROM logs-* | STATS c = COUNT(*)",
            "FROM logs-* | LIMIT 5",
            "ROW a = 1",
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
    fn the_query_is_detection_logic_so_it_is_no_source_filter() {
        for text in [
            "FROM logs-* | WHERE a == 1",
            "FROM logs-* METADATA _id",
            "FROM logs-* | STATS c = COUNT(*)",
            "",
        ] {
            assert_eq!(source_filter(LanguageId::Esql, text), None, "`{text}`");
        }
    }
}

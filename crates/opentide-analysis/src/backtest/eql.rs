//! EQL (Elastic): the shape of a query, whether its time functions need rebasing, and how to
//! rebase them (issue 3836).
//!
//! Everything is read off the tree of the query (`opentide_eql::parser::parse`), never the text,
//! so a word in a string or a comment counts for nothing. A query that does not parse, or holds no
//! query (the empty text, or comments alone), is [`QueryShape::Unknown`], time-relative and
//! [`NotRebasable::Malformed`].
//!
//! # Shape
//!
//! A query is [`QueryShape::RowWise`] only when it is one event query: `<category> where
//! <condition>`, with `any` for a category too. The condition filters the events and nothing else,
//! so the events a query returns over a span are the union of those each run returns.
//!
//! It is [`QueryShape::Aggregating`] when it is anything else that parses:
//!
//! - a `sequence`, a `sample` or a `join`, which relate events to one another;
//! - a pipe of any name (`| head 5`, `| tail 5`, `| unique`, `| count`, `| sort`, `| filter`): a
//!   pipe works on the whole result, and `head` and `tail` cut it, so a run sees other events
//!   than the span does;
//! - a condition that reads other events: a lineage test (`descendant of [ ... ]`), which holds a
//!   subquery.
//!
//! # Time
//!
//! The language has no function of the clock: a query that parses reads none, and
//! [`rebase`](super::rebase) gives it back as it is. Elasticsearch's own window (`from`,
//! `to`, the rule's `from: now-6m`) is the rule's schedule, not its text. Text that does not parse
//! might, so it is taken to, as Lucene's is.
//!
//! # Source filter
//!
//! None, and the dispatch in [`source_filter`](super::source_filter) has no arm for it: the index
//! patterns are the rule's `index` list, not the query's, and the query is the detection logic, so
//! counting it would report a rule that is correctly quiet as `no_data`.

use jiff::Timestamp;
use opentide_eql::{SyntaxKind as K, SyntaxNode};

use super::{NotRebasable, QueryShape, Rebase};

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    let Some(root) = tree(text) else {
        return QueryShape::Unknown;
    };
    if is_event_query(&root) {
        QueryShape::RowWise
    } else {
        QueryShape::Aggregating
    }
}

/// The tree of `text` when it parses clean and holds a query: the empty text and a text of
/// comments are none.
fn tree(text: &str) -> Option<SyntaxNode> {
    let parse = opentide_eql::parser::parse(text);
    if !parse.errors.is_empty() {
        return None;
    }
    let root = SyntaxNode::new_root(parse.green);
    root.children().any(|node| is_query(&node)).then_some(root)
}

/// Whether `node`, a child of the root, is the query: the four forms the language has.
fn is_query(node: &SyntaxNode) -> bool {
    matches!(
        node.kind(),
        K::EVENT_QUERY | K::SEQUENCE | K::SAMPLE | K::JOIN
    )
}

/// Whether the tree is one event query and nothing more: no pipe, and no subquery (which is a
/// `sequence`'s, a `sample`'s or a `join`'s term, or a lineage test's: `descendant of [ ... ]`).
///
/// The other forms are not the root's event query. A pipe stage and a subquery are looked for in
/// the whole tree and not only below the root, so that a grammar that came to put one somewhere new
/// would still be refused.
fn is_event_query(root: &SyntaxNode) -> bool {
    root.children().any(|node| node.kind() == K::EVENT_QUERY)
        && !root
            .descendants()
            .any(|node| matches!(node.kind(), K::PIPE_STAGE | K::SUBQUERY))
}

/// Whether `text` reads the clock: never, for a query that parses. Text that does not parse, and
/// text with no query in it, might, so it is taken to.
pub(super) fn time_relative(text: &str) -> bool {
    tree(text).is_none()
}

/// `text` as it is: the language reads no clock. [`NotRebasable::Malformed`] when the text does
/// not parse or holds no query.
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = now;
    tree(text).ok_or(NotRebasable::Malformed)?;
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
    fn one_event_query_is_row_wise() {
        for text in [
            // From the issue.
            "process where process.name == \"mimikatz.exe\"",
            "any where true",
            "any where event.category == \"authentication\"",
            "process where true",
            "\"process\" where true",
            "file where file.name : \"*.exe\" and not user.name in (\"root\", \"admin\")",
            "network where cidrMatch(destination.ip, \"10.0.0.0/8\") == false",
            "process where process.name like~ (\"cmd*\", \"powershell*\")",
            "process where stringContains~(process.command_line, \"-enc\")",
            "process where process.args_count > 3 and process.parent.name regex \"w.*\"",
            "registry where registry.path : \"HKLM\\\\Run\\\\*\" or ?registry.data.strings == null",
            "process where (a == 1 or b == 2) and c != 3",
            // Layout and comments are not the query.
            "process\nwhere\n  process.name == \"a.exe\"\n",
            "// a rule\nprocess where true /* nested /* block */ comment */",
        ] {
            assert_eq!(classify(text), RowWise, "`{text}`");
        }
    }

    #[test]
    fn a_sequence_a_sample_or_a_join_is_aggregating() {
        for text in [
            "sequence [process where true] [network where true]",
            "sequence by host.id with maxspan=5m [process where true] [network where true]",
            "sequence [process where true] by host.id until [file where true]",
            "sequence [process where true] ![network where true]",
            "sample by host.id [process where true] [network where true]",
            "join by host.id [process where true] [network where true]",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn a_pipe_of_any_name_is_aggregating() {
        for text in [
            "process where true | head 5",
            "process where true | tail 5",
            "any where true | head 1",
            "process where true | unique process.name",
            "process where true | count",
            "process where true | sort process.name",
            "process where true | filter process.name == \"a\"",
            // A pipe name the language does not have is still a pipe.
            "process where true | nosuchpipe 1",
            "process where true | head 5 | tail 2",
            // What the builder refuses after the grammar is still a pipe to the grammar.
            "process where true | head",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn a_condition_that_holds_a_subquery_is_aggregating() {
        for text in [
            "process where descendant of [process where process.name == \"a.exe\"]",
            "process where child of [process where true] and a == 1",
            "process where not descendant of [process where true]",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn a_word_in_a_string_or_a_comment_is_not_a_pipe_or_a_sequence() {
        for text in [
            "process where process.name == \"| head 5\"",
            "process where process.command_line : \"sequence [a] [b]\"",
            "process where process.name == \"sample\" // | head 5",
            "process where true /* | tail 1 */",
            "process where `sequence` == 1",
            "process where process.name == \"|\"",
        ] {
            assert_eq!(classify(text), RowWise, "`{text}`");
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
            "process where",
            "process where (a == 1",
            "process where a ==",
            "process where \"unclosed",
            "process",
            "where true",
            "| head 5",
            "sequence [process where true",
            "process where true |",
            "process where true ]",
        ] {
            assert_eq!(classify(text), Unknown, "`{text}`");
            assert!(time_relative(text), "`{text}`");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "`{text}`");
            assert_eq!(source_filter(LanguageId::Eql, text), None, "`{text}`");
        }
    }

    #[test]
    fn a_query_that_parses_reads_no_clock_and_is_its_own_rebase() {
        for text in [
            "process where true",
            "any where true",
            "process where process.name == \"now\"",
            "process where now == 1",
            "process where @timestamp > \"now-1h\"",
            "process where true | head 5",
            "sequence by host.id [process where true] [network where true]",
            "sample by host.id [process where true] [network where true]",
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
            "process where process.name == \"a.exe\"",
            "any where true",
            "sequence [process where true] [network where true]",
            "",
        ] {
            assert_eq!(source_filter(LanguageId::Eql, text), None, "`{text}`");
        }
    }
}

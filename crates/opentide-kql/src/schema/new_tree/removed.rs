//! Which operator of a query took a column out of its result, read from the
//! query alone (#5016).
//!
//! The column pass knows a result's columns only where it knows the source's.
//! This answers for one name, whatever the source: after `| summarize count()
//! by x` there is no `Account`, also on a custom table. It answers `None`
//! wherever it cannot tell, so a `Some` is certain.
//!
//! Verus: out of scope (rule 1): what an operator returns is Kusto's to say

use super::{assigned_names, glob_matches, simple_call, simple_ident, text, value_of};
use crate::ast;
use crate::syntax::{SyntaxNode, name_text};
use crate::syntax_util::name;
use foldhash::{HashMap, HashMapExt};
use opentide_parse::ast::AstNode;

/// The aggregates that return columns beside the one their item names.
const MANY_COLUMNS: [&str; 8] = [
    "any",
    "arg_max",
    "arg_min",
    "argmax",
    "argmin",
    "percentiles",
    "percentilesw",
    "take_any",
];

/// The operator that removed the column `column` from what `source` returns,
/// as written (`summarize`, `project-away`), or `None`: the result has it, or
/// the query does not show that it does not.
///
/// The result is that of the last tabular statement, where a stage appended
/// to the query reads. Column names compare with case, as in Kusto.
pub fn removing_operator(source: &str, column: &str) -> Option<String> {
    let parsed = crate::parser::parse_once(source);
    if !parsed.errors.is_empty() {
        return None;
    }
    let root = SyntaxNode::new_root(parsed.green);
    let query = Removal { source, column };
    // What each tabular `let` so far did to the column.
    let mut lets: HashMap<String, Option<String>> = HashMap::new();
    let mut last = None;
    for child in root.children() {
        if let Some(statement) = ast::LetStatement::cast(child.clone()) {
            let Some(bound) = statement.name() else {
                continue;
            };
            let bound = name_text(&bound).to_owned();
            match statement
                .syntax()
                .first_child()
                .and_then(ast::TabularExpression::cast)
            {
                Some(value) => {
                    let removed = query.tabular(&value, &lets);
                    lets.insert(bound, removed);
                }
                None => {
                    lets.remove(&bound);
                }
            }
        } else if let Some(body) = ast::Query::cast(child).and_then(|q| q.body()) {
            last = query.tabular(&body, &lets);
        }
    }
    last
}

struct Removal<'a> {
    source: &'a str,
    column: &'a str,
}

impl Removal<'_> {
    fn tabular(
        &self,
        expression: &ast::TabularExpression,
        lets: &HashMap<String, Option<String>>,
    ) -> Option<String> {
        let mut removed = expression
            .tabular_source()
            .and_then(|source| source.tabular_primary())
            .and_then(|primary| match primary {
                ast::TabularPrimary::TableRef(table) => table
                    .table()
                    .and_then(|t| lets.get(name_text(&t)).cloned().flatten()),
                ast::TabularPrimary::ParenTabular(paren) => paren
                    .tabular_expression()
                    .and_then(|body| self.tabular(&body, lets)),
                _ => None,
            });
        for operator in expression.tabular_operators() {
            removed = self.after(&operator, removed);
        }
        removed
    }

    /// What `removed` becomes after `operator`.
    fn after(&self, operator: &ast::TabularOperator, removed: Option<String>) -> Option<String> {
        use ast::TabularOperator as O;
        let node = operator.syntax();
        let here = |keyword: &str| Some(removed.clone().unwrap_or_else(|| keyword.to_owned()));
        // An operator that lists its result: `items` are all of it.
        let lists = |keyword: &str| {
            if node
                .children()
                .filter(|child| ast::ColumnItem::can_cast(child.kind()))
                .any(|item| self.may_name(&item))
            {
                None
            } else {
                here(keyword)
            }
        };
        match operator {
            O::WhereOperator(_)
            | O::FilterOperator(_)
            | O::TakeOperator(_)
            | O::LimitOperator(_)
            | O::RenderOperator(_)
            | O::AsOperator(_)
            | O::SortOperator(_)
            | O::TopOperator(_)
            | O::ProjectReorderOperator(_) => removed,
            O::ProjectOperator(_) => lists("project"),
            O::SummarizeOperator(_) => lists("summarize"),
            // `distinct *` keeps every column, and `distinct *, x = 1` adds one.
            O::DistinctOperator(op) => {
                if op.star_args().next().is_some() {
                    if op.column_items().any(|item| self.may_name(item.syntax())) {
                        None
                    } else {
                        removed
                    }
                } else {
                    lists("distinct")
                }
            }
            O::CountOperator(count) => {
                let made = count.name();
                if self.column == made.as_ref().map_or("Count", |name| name.text()) {
                    None
                } else {
                    here("count")
                }
            }
            O::ProjectAwayOperator(away) => {
                if self.listed(away.column_refs()) {
                    here("project-away")
                } else {
                    removed
                }
            }
            O::ProjectKeepOperator(keep) => {
                if self.listed(keep.column_refs()) {
                    removed
                } else {
                    here("project-keep")
                }
            }
            O::ProjectRenameOperator(rename) => {
                let is = |side: Option<ast::ColumnRef>| {
                    matches!(side, Some(ast::ColumnRef::NameRef(r))
                        if name(self.source, r.syntax()) == self.column)
                };
                if rename.rename_items().any(|item| is(item.new())) {
                    None
                } else if rename.rename_items().any(|item| is(item.old())) {
                    here("project-rename")
                } else {
                    removed
                }
            }
            // They add columns, and may give the name back.
            O::ExtendOperator(_)
            | O::SerializeOperator(_)
            | O::ParseOperator(_)
            | O::ParseWhereOperator(_)
            | O::MvExpandOperator(_) => {
                removed.filter(|_| !self.mentioned(text(self.source, node)))
            }
            // A join, a union, a plugin and the rest may bring any column.
            _ => None,
        }
    }

    /// Whether a name or a pattern of `refs` is the column.
    fn listed(&self, refs: impl Iterator<Item = ast::ColumnRef>) -> bool {
        refs.into_iter().any(|column| match column {
            ast::ColumnRef::NameRef(r) => name(self.source, r.syntax()) == self.column,
            ast::ColumnRef::ColumnPattern(pattern) => {
                glob_matches(text(self.source, pattern.syntax()), self.column)
            }
        })
    }

    /// Whether the item of a `project`, `summarize` or `distinct` may give a
    /// column of the name.
    fn may_name(&self, item: &SyntaxNode) -> bool {
        let names = assigned_names(item);
        let assigned = names
            .iter()
            .any(|r| name(self.source, r.syntax()) == self.column);
        let value = value_of(item).unwrap_or_else(|| item.clone());
        let many = simple_call(&value)
            .and_then(ast::FunctionCall::cast)
            .and_then(|call| call.name())
            .is_some_and(|n| MANY_COLUMNS.contains(&name_text(&n)));
        if assigned {
            return true;
        }
        if names.len() == 1 && !many {
            return false;
        }
        if names.is_empty()
            && let Some(bare) = simple_ident(item)
        {
            return name(self.source, &bare) == self.column;
        }
        let written = text(self.source, item);
        (many && written.contains('*')) || self.mentioned(written)
    }

    /// Whether `written` holds the name as a word, or Kusto may make the name of it:
    /// `ColumnN`, or a function's or an object's name, `_` and more
    /// (`count_`, `set_x` of `make_set(x)`, `d_a` of `d.a`).
    fn mentioned(&self, written: &str) -> bool {
        // A name that is not a plain identifier (`['x y']`) can't be split out of
        // the text: any occurrence counts, so a `Some` stays certain.
        let plain = self.column.chars().all(|c| c.is_alphanumeric() || c == '_');
        (!plain && written.contains(self.column))
            || written
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|word| word == self.column)
            || self.column.starts_with("Column")
            || self.column.split_once('_').is_some_and(|(prefix, _)| {
                written.contains(prefix.strip_suffix('s').unwrap_or(prefix))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::removing_operator;

    fn by(query: &str, column: &str) -> Option<String> {
        removing_operator(query, column)
    }

    #[test]
    fn a_bracketed_name_the_query_writes_again_is_not_removed() {
        assert_eq!(by("T | project b | extend ['x y'] = 1", "x y"), None);
        assert_eq!(by("T | summarize arg_max(t, ['x-y']) by b", "x-y"), None);
        assert_eq!(by("T | project b", "x y"), Some("project".to_owned()));
    }

    #[test]
    fn the_first_operator_that_removed_it_is_named() {
        for (query, operator) in [
            ("T | project b | where b == 1", "project"),
            ("T | summarize count() by b | project c", "summarize"),
            ("T | distinct b", "distinct"),
            ("T | count", "count"),
            ("T | project-away a", "project-away"),
            ("T | project-away ['a']", "project-away"),
            ("T | project-keep b*", "project-keep"),
            ("T | project-rename b = a", "project-rename"),
            (
                "T | project b | filter x | take 1 | limit 1 | as y",
                "project",
            ),
            (
                "T | project b | sort by b | top 1 by b | project-reorder b",
                "project",
            ),
            ("T | project b | extend c = 1", "project"),
            ("T | project b | serialize c = 1", "project"),
            ("T | project b | parse b with * 'x' c", "project"),
            ("T | project b | parse-where b with 'x' c", "project"),
            ("T | project b | mv-expand b", "project"),
            ("T | project b | project-keep b", "project"),
            ("T | project b | project-away x", "project"),
            ("let t = T | project b; t", "project"),
            ("let t = (T | project b); (t) | take 1", "project"),
            ("T | project a; T | project b", "project"),
        ] {
            assert_eq!(by(query, "a").as_deref(), Some(operator), "{query}");
        }
    }

    #[test]
    fn a_column_that_is_or_may_be_there_is_not_removed() {
        for query in [
            "T",
            "T | project a",
            "T | project b, a = c",
            "T | distinct *",
            "T | project-away b*",
            "T | project-keep a",
            "T | project-rename a = b",
            "T | project b | extend a = 1",
            "T | project b | join (U) on b",
            "T | project b | lookup U on b",
            "T | project b | evaluate bag_unpack(b)",
            "let t = T | project b; let t = 1; t",
            "let t = T | project b; T",
            "T | project b; T",
            "T | project (",
        ] {
            assert_eq!(by(query, "a"), None, "{query}");
        }
    }

    /// An item with no name of its own is read for the column's: a `*` in it
    /// brings every column only under an aggregate that returns many.
    #[test]
    fn a_star_brings_the_column_only_under_an_aggregate_that_returns_many() {
        for query in [
            "T | summarize count() * 2 by c",
            "T | summarize arg_max(t, b) by c",
        ] {
            assert_eq!(by(query, "a").as_deref(), Some("summarize"), "{query}");
        }
    }

    #[test]
    fn a_name_kusto_makes_of_an_expression_is_not_removed() {
        for (query, column) in [
            ("T | summarize count()", "count_"),
            ("T | summarize make_set(b)", "set_b"),
            ("T | summarize arg_max(t, *) by b", "a"),
            ("T | summarize x = take_any(*) by b", "a"),
            ("T | project d.a", "d_a"),
            ("T | project 1 + 2", "Column1"),
            ("T | count", "Count"),
        ] {
            assert_eq!(by(query, column), None, "{query}");
        }
        assert_eq!(
            by("T | summarize count() by b", "src_ip").as_deref(),
            Some("summarize")
        );
        assert_eq!(
            by("T | summarize n = count() * 2", "a").as_deref(),
            Some("summarize")
        );
    }
}

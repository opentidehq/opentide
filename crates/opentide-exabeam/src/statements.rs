//! What the stages of a search say, for the lowering to the detection MIR
//! (`opentide-lower`): the items between the pipes and the clauses of each, out
//! of [`crate::syntax_tree`]'s own tree, each name and value as the query writes
//! it. [`crate::reading`] does the same for a filter.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use vstd::prelude::*;

use crate::ast;
use crate::reading::{Part, part, span, texts};

/// One item between the pipes of a search.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stage {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Stages,
}

/// What an item between pipes says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
// Where a pointer has 32 bits, the variant is not large.
#[cfg_attr(
    target_pointer_width = "64",
    expect(
        clippy::large_enum_variant,
        reason = "a search has few stages, and a proof reads them without a box"
    )
)]
pub enum Stages {
    /// Clauses, in any order.
    Statement(Statement),
    /// `FOREACH field [ … ] LIMIT n`.
    Each(Each),
    /// A statement with a clause written twice, or with one that is not read.
    Unread,
}

/// The clauses of a statement, each with where it is written.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Statement {
    /// The bare filters and those of `WHERE`, in the order written.
    pub filters: Vec<(Part, ByteSpan)>,
    /// `SELECT`.
    pub select: Option<Select>,
    /// `FROM name`.
    pub from: Option<(String, ByteSpan)>,
    /// `AS name` after a statement.
    pub alias: Option<(String, ByteSpan)>,
    /// `GROUP-BY`: its fields.
    pub group: Option<(Vec<String>, ByteSpan)>,
    /// `ORDER-BY`: each field, and whether `DESC` (`true`) or `ASC` is written.
    #[expect(clippy::type_complexity, reason = "plain, as the other clauses")]
    pub order: Option<(Vec<(String, Option<bool>)>, ByteSpan)>,
    /// `LIMIT n`.
    pub limit: Option<(u32, ByteSpan)>,
}

/// `SELECT`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Select {
    /// Its columns.
    pub columns: Vec<Selected>,
    /// Whether it says `DISTINCT`.
    pub distinct: bool,
    /// Where the clause is.
    pub at: ByteSpan,
}

/// One column of a `SELECT`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Selected {
    /// What it shows.
    pub shows: Shows,
    /// The name `AS` gives it.
    pub alias: Option<String>,
}

/// What a column shows.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shows {
    /// `*`.
    Star,
    /// A field.
    Field(String),
    /// A function of the rows of a group, and its field: none for `COUNT(*)`.
    Aggregate(Function, Option<String>),
    /// `RGX_EXTRACT`: the field, if any, and the pattern as written, quotes too.
    Extract(Option<String>, String),
}

/// A function of the rows of a group.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Function {
    /// `COUNT`.
    Count,
    /// `MIN`.
    Min,
    /// `MAX`.
    Max,
    /// `SUM`.
    Sum,
    /// `AVG`.
    Avg,
}

/// `FOREACH`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Each {
    /// The field whose values it takes.
    pub field: Option<String>,
    /// The `LIMIT` behind the brackets.
    pub limit: Limited,
    /// The statement in the brackets: none where another `FOREACH` is there.
    pub inner: Option<Box<Stage>>,
}

/// The `LIMIT` of a `FOREACH`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Limited {
    /// None is written.
    Absent,
    /// A number of rows, and where the clause is.
    Rows(u32, ByteSpan),
    /// One whose number is not read, such as one too large.
    Unread,
}

/// The stages of a search, one for each query of its tree.
#[must_use]
pub fn stages(queries: &[ast::Query]) -> Vec<Stage> {
    queries
        .iter()
        .map(|query| match query {
            ast::Query::Statement(of) => statement(of),
            ast::Query::ForeachStatement(of) => Stage {
                at: span(of.syntax()),
                says: Stages::Each(each(of)),
            },
        })
        .collect()
}

/// A statement as a stage.
fn statement(of: &ast::Statement) -> Stage {
    Stage {
        at: span(of.syntax()),
        says: clauses(of).map_or(Stages::Unread, Stages::Statement),
    }
}

/// What a `FOREACH` says.
fn each(of: &ast::ForeachStatement) -> Each {
    let field = of.field_name().and_then(|n| n.word_token());
    let limit = of.limit_clause().map_or(Limited::Absent, |clause| {
        rows(&clause).map_or(Limited::Unread, |rows| {
            Limited::Rows(rows, span(clause.syntax()))
        })
    });
    // Only a statement is read, so this never calls itself.
    let inner = match of.query() {
        Some(ast::Query::Statement(of)) => Some(Box::new(statement(&of))),
        _ => None,
    };
    Each {
        field: field.map(|token| token.text().to_owned()),
        limit,
        inner,
    }
}

/// The number of a `LIMIT`.
fn rows(clause: &ast::LimitClause) -> Option<u32> {
    clause.word_token()?.text().parse().ok()
}

/// The clauses of a statement, `None` where one is written twice or is not
/// read.
fn clauses(statement: &ast::Statement) -> Option<Statement> {
    fn once<T>(slot: &mut Option<T>, value: T) -> Option<()> {
        slot.replace(value).is_none().then_some(())
    }
    let mut of = Statement::default();
    for clause in statement.parts() {
        match clause {
            ast::Part::Filter(filter) => {
                let at = span(filter.syntax());
                of.filters.push((part(filter.expr()?), at));
            }
            ast::Part::WhereClause(clause) => {
                let at = span(clause.syntax());
                of.filters.push((part(clause.filter()?.expr()?), at));
            }
            ast::Part::SelectClause(clause) => {
                once(&mut of.select, select(&clause)?)?;
            }
            ast::Part::FromClause(clause) => {
                let name = clause.table_name()?.word_token()?.text().to_owned();
                once(&mut of.from, (name, span(clause.syntax())))?;
            }
            ast::Part::AsClause(clause) => {
                let name = clause.table_name()?.word_token()?.text().to_owned();
                once(&mut of.alias, (name, span(clause.syntax())))?;
            }
            ast::Part::GroupByClause(clause) => {
                let keys = clause
                    .field_names()
                    .filter_map(|n| n.word_token())
                    .map(|t| t.text().to_owned())
                    .collect();
                once(&mut of.group, (keys, span(clause.syntax())))?;
            }
            ast::Part::OrderByClause(clause) => {
                once(&mut of.order, (order(&clause), span(clause.syntax())))?;
            }
            ast::Part::LimitClause(clause) => {
                once(&mut of.limit, (rows(&clause)?, span(clause.syntax())))?;
            }
        }
    }
    Some(of)
}

/// A `SELECT`, `None` where a column of it is not read.
fn select(clause: &ast::SelectClause) -> Option<Select> {
    let distinct = clause
        .syntax()
        .children_with_tokens()
        .filter_map(|p| p.into_token())
        .any(|t| t.text().eq_ignore_ascii_case("distinct"));
    let columns: Option<Vec<Selected>> = clause.columns().map(|c| column(&c)).collect();
    Some(Select {
        columns: columns?,
        distinct,
        at: span(clause.syntax()),
    })
}

/// A column, `None` where it is not read.
fn column(of: &ast::Column) -> Option<Selected> {
    let alias = of
        .alias()
        .and_then(|a| a.word_token())
        .map(|t| t.text().to_owned());
    let shows = if of.star_token().is_some() {
        Shows::Star
    } else if let Some(name) = of.field_name().and_then(|n| n.word_token()) {
        Shows::Field(name.text().to_owned())
    } else {
        called(&of.aggregate()?)?
    };
    Some(Selected { shows, alias })
}

/// A column that is a function: an aggregation, or `RGX_EXTRACT`.
fn called(call: &ast::Aggregate) -> Option<Shows> {
    let name = call.word_token()?.text().to_ascii_uppercase();
    let mut fields = call.field_names().filter_map(|n| n.word_token());
    let field = fields.next().map(|t| t.text().to_owned());
    if fields.next().is_some() {
        return None;
    }
    let others = texts(call.arguments());
    if name == "RGX_EXTRACT" {
        let [pattern] = others.as_slice() else {
            return None;
        };
        return Some(Shows::Extract(field, pattern.clone()));
    }
    let function = match name.as_str() {
        "COUNT" => Function::Count,
        "MIN" => Function::Min,
        "MAX" => Function::Max,
        "SUM" => Function::Sum,
        "AVG" => Function::Avg,
        _ => return None,
    };
    // `COUNT(*)` counts rows; every other one reads one field.
    let star = matches!(others.as_slice(), [one] if one == "*");
    let counted = function == Function::Count && star && field.is_none();
    (counted || (others.is_empty() && field.is_some())).then_some(Shows::Aggregate(function, field))
}

/// The fields of an `ORDER-BY`, each with whether it is descending where that is
/// written.
fn order(clause: &ast::OrderByClause) -> Vec<(String, Option<bool>)> {
    let mut keys: Vec<(String, Option<bool>)> = Vec::new();
    for part in clause.syntax().children_with_tokens().skip(1) {
        if let Some(token) = part.as_token() {
            let down = match token.text().to_ascii_uppercase().as_str() {
                "ASC" => false,
                "DESC" => true,
                _ => continue,
            };
            if let Some(last) = keys.last_mut() {
                last.1 = Some(down);
            }
        } else if let Some(name) = part
            .into_node()
            .and_then(ast::FieldName::cast)
            .and_then(|n| n.word_token())
        {
            keys.push((name.text().to_owned(), None));
        }
    }
    keys
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reading::Says;

    fn of(query: &str) -> Vec<Stage> {
        let tree = crate::syntax_tree(query).unwrap();
        let file = ast::SourceFile::cast(tree).unwrap();
        stages(&file.queries().collect::<Vec<_>>())
    }

    /// The statement of a query that is one.
    fn one(query: &str) -> Statement {
        match of(query).pop() {
            Some(Stage {
                says: Stages::Statement(of),
                ..
            }) => of,
            other => panic!("{query}: {other:?}"),
        }
    }

    fn written(query: &str, at: ByteSpan) -> &str {
        query.get(at.start..at.end).unwrap()
    }

    fn columns(query: &str) -> Vec<(Shows, Option<String>)> {
        let select = one(query).select.unwrap();
        select
            .columns
            .into_iter()
            .map(|c| (c.shows, c.alias))
            .collect()
    }

    fn field(name: &str) -> Shows {
        Shows::Field(name.to_owned())
    }

    fn aggregate(function: Function, of: &str) -> Shows {
        Shows::Aggregate(function, Some(of.to_owned()))
    }

    #[test]
    fn each_clause_is_read_with_its_place() {
        let query = "SELECT user FROM base WHERE a:\"1\" GROUP-BY user, host \
                     ORDER-BY user LIMIT 5 AS top";
        let of = one(query);
        let select = of.select.unwrap();
        assert_eq!(written(query, select.at), "SELECT user");
        assert!(!select.distinct);
        let (from, at) = of.from.unwrap();
        assert_eq!((from.as_str(), written(query, at)), ("base", "FROM base"));
        let [(filter, at)] = of.filters.as_slice() else {
            panic!("{:?}", of.filters);
        };
        assert_eq!(written(query, filter.at), "a:\"1\"");
        assert_eq!(written(query, *at), "WHERE a:\"1\"");
        let (keys, at) = of.group.unwrap();
        assert_eq!(keys, ["user", "host"]);
        assert_eq!(written(query, at), "GROUP-BY user, host");
        let (keys, at) = of.order.unwrap();
        assert_eq!(keys, [("user".to_owned(), None)]);
        assert_eq!(written(query, at), "ORDER-BY user");
        let (rows, at) = of.limit.unwrap();
        assert_eq!((rows, written(query, at)), (5, "LIMIT 5"));
        let (name, at) = of.alias.unwrap();
        assert_eq!((name.as_str(), written(query, at)), ("top", "AS top"));
    }

    #[test]
    fn a_stage_is_between_two_pipes() {
        let query = "\"z\" | SELECT a | LIMIT 2";
        let places: Vec<&str> = of(query)
            .iter()
            .map(|stage| written(query, stage.at))
            .collect();
        assert_eq!(places, ["\"z\"", "SELECT a", "LIMIT 2"]);
    }

    #[test]
    fn a_clause_written_twice_or_not_read_is_unread() {
        for query in [
            "SELECT a SELECT b",
            "FROM a FROM b",
            "SELECT a AS x GROUP-BY a GROUP-BY b",
            "SELECT a AS top AS x AS y",
            "SELECT a ORDER-BY a ORDER-BY b",
            "SELECT a LIMIT 1 LIMIT 2",
            "SELECT a LIMIT 4294967296",
            "SELECT MEDIAN(a)",
            "SELECT MIN(*)",
            "SELECT COUNT(a, b)",
            "SELECT RGX_EXTRACT()",
            "SELECT RGX_EXTRACT(\"a\", \"b\")",
            "SELECT RGX_EXTRACT(a, b, \"c\")",
        ] {
            let stages = of(query);
            let says: Vec<&Stages> = stages.iter().map(|stage| &stage.says).collect();
            assert_eq!(says, [&Stages::Unread], "{query}");
        }
    }

    #[test]
    fn each_form_of_a_column_is_read() {
        assert_eq!(columns("SELECT *"), [(Shows::Star, None)]);
        assert_eq!(
            columns("SELECT user, host AS h"),
            [(field("user"), None), (field("host"), Some("h".to_owned()))]
        );
        assert_eq!(
            columns("SELECT COUNT(*) AS n, count(a), min(b), MAX(c), Sum(d), AVG(e)"),
            [
                (
                    Shows::Aggregate(Function::Count, None),
                    Some("n".to_owned())
                ),
                (aggregate(Function::Count, "a"), None),
                (aggregate(Function::Min, "b"), None),
                (aggregate(Function::Max, "c"), None),
                (aggregate(Function::Sum, "d"), None),
                (aggregate(Function::Avg, "e"), None),
            ]
        );
        // The pattern keeps its quotes, and whether it can be used is not asked.
        assert_eq!(
            columns("SELECT RGX_EXTRACT(a, \"(x)(y)\") AS x, rgx_extract('(')"),
            [
                (
                    Shows::Extract(Some("a".to_owned()), "\"(x)(y)\"".to_owned()),
                    Some("x".to_owned())
                ),
                (Shows::Extract(None, "'('".to_owned()), None),
            ]
        );
    }

    #[test]
    fn select_distinct_is_said() {
        let of = one("SELECT DISTINCT a, b").select.unwrap();
        assert!(of.distinct);
        assert_eq!(of.columns.len(), 2);
        assert!(one("select distinct a").select.unwrap().distinct);
    }

    #[test]
    fn each_direction_of_an_order_is_read() {
        let (keys, _) = one("SELECT a ORDER-BY a ASC, b desc, c").order.unwrap();
        assert_eq!(
            keys,
            [
                ("a".to_owned(), Some(false)),
                ("b".to_owned(), Some(true)),
                ("c".to_owned(), None),
            ]
        );
    }

    #[test]
    fn the_filters_of_a_statement_stay_in_their_order() {
        let query = "\"z\" | a:\"1\" WHERE b:\"2\"";
        let filters = one(query).filters;
        let places: Vec<(&str, &str)> = filters
            .iter()
            .map(|(filter, at)| (written(query, filter.at), written(query, *at)))
            .collect();
        assert_eq!(
            places,
            [("a:\"1\"", "a:\"1\""), ("b:\"2\"", "WHERE b:\"2\"")]
        );
        assert!(matches!(filters[1].0.says, Says::Field(..)));
    }

    #[test]
    fn foreach_is_read_with_and_without_a_limit() {
        for (query, limit) in [
            ("\"z\" | FOREACH user [ SELECT a ]", None),
            (
                "\"z\" | FOREACH user [ SELECT a ] LIMIT 3",
                Some((3, "LIMIT 3")),
            ),
        ] {
            let Some(Stage {
                at,
                says: Stages::Each(each),
            }) = of(query).pop()
            else {
                panic!("{query}");
            };
            assert_eq!(Some(written(query, at)), query.get(6..), "{query}");
            assert_eq!(each.field.as_deref(), Some("user"), "{query}");
            let found = match each.limit {
                Limited::Absent => None,
                Limited::Rows(rows, at) => Some((rows, written(query, at))),
                Limited::Unread => panic!("{query}"),
            };
            assert_eq!(found, limit, "{query}");
            let inner = each.inner.unwrap();
            assert_eq!(written(query, inner.at), "SELECT a", "{query}");
            assert!(matches!(inner.says, Stages::Statement(_)), "{query}");
        }
    }

    #[test]
    fn foreach_says_what_of_it_is_not_read() {
        let query = "\"z\" | FOREACH user [ SELECT a SELECT b ] LIMIT 4294967296";
        let Some(Stage {
            says: Stages::Each(each),
            ..
        }) = of(query).pop()
        else {
            panic!("{query}");
        };
        assert_eq!(each.limit, Limited::Unread);
        assert_eq!(each.inner.unwrap().says, Stages::Unread);
    }
}

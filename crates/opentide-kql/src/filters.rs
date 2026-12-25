//! What an exclusion needs of KQL (RFC 0025): whether a `raw` fragment only
//! removes rows, which names a query declares with `let`, and whether a name
//! can be written bare.
//!
//! Verus: out of scope (rule 5): which operators KQL has, and which only filter, mirrors the vendor's grammar

use opentide_parse::ast::AstNode;

use crate::ast::{SourceFile, TabularExpression, TabularOperator};
use crate::lexer::lex_kql;
use crate::parser::parse;
use crate::syntax::{SyntaxKind, SyntaxNode};

/// What the source of the check reads `raw` after.
const SOURCE: &str = "T\n";

/// Why `raw`, a fragment appended after a query, does more than remove rows,
/// or `None` when it only filters: each of its stages is a `where`, a
/// `filter`, a `search` or a `join kind=leftanti`. An empty fragment (blank,
/// or comments alone) filters nothing. A fragment that does not parse is not
/// judged: the language check reports it.
pub fn filter_fault(raw: &str) -> Option<String> {
    let first = lex_kql(raw)
        .into_iter()
        .map(|lexeme| SyntaxKind::from_raw(lexeme.kind))
        .find(|kind| !matches!(kind, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT))?;
    if first != SyntaxKind::PIPE {
        return Some("it does not start with `|`, so it continues the query's last stage".into());
    }
    let source = format!("{SOURCE}{raw}");
    let parsed = parse(&source);
    if !parsed.errors.is_empty() {
        return None;
    }
    let file = SourceFile::cast(SyntaxNode::new_root(parsed.green))?;
    let queries: Vec<_> = file.queries().collect();
    if file.let_statements().next().is_some()
        || file.query_parameters_statements().next().is_some()
        || file.control_command().is_some()
        || file.semicolon_token().is_some()
        || queries.len() != 1
    {
        return Some("it holds a statement of its own, not only pipe stages".into());
    }
    let body: TabularExpression = queries[0].body()?;
    body.tabular_operators()
        .find_map(|operator| refused(&operator))
}

fn refused(operator: &TabularOperator) -> Option<String> {
    match operator {
        TabularOperator::WhereOperator(_)
        | TabularOperator::FilterOperator(_)
        | TabularOperator::SearchOperator(_) => None,
        TabularOperator::JoinOperator(join) => {
            let kind = join.operator_options().find_map(|option| {
                (option.name()?.text() == "kind")
                    .then(|| option.value()?.value().map(|value| value.text().to_owned()))?
            });
            (kind.as_deref() != Some("leftanti"))
                .then(|| "only a `join kind=leftanti` removes rows and nothing else".into())
        }
        other => {
            let text = other.syntax().text().to_string();
            let name = text.split_whitespace().next().unwrap_or_default();
            Some(format!("`{name}` is not a filter"))
        }
    }
}

/// The names the statements of `query` declare with `let`, in order.
pub fn declared_lets(query: &str) -> Vec<String> {
    let parsed = parse(query);
    let Some(file) = SourceFile::cast(SyntaxNode::new_root(parsed.green)) else {
        return Vec::new();
    };
    file.let_statements()
        .filter_map(|statement| statement.name().map(|name| name.text().to_owned()))
        .collect()
}

/// Whether `name` is `[A-Za-z_][A-Za-z0-9_]*`.
fn is_plain(name: &str) -> bool {
    name.chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Whether a `let` can bind `name`: a plain identifier, no literal, that the
/// parser reads back as the name it binds. Unlike [`is_identifier`] this
/// takes the keywords KQL also allows as names (`limit`, `count`).
pub fn is_let_name(name: &str) -> bool {
    is_plain(name)
        && !matches!(name, "true" | "false" | "null")
        && parse(&format!("let {name} = 1;\n{SOURCE}| where A == {name}"))
            .errors
            .is_empty()
}

/// Whether `name` is a plain identifier (`[A-Za-z_][A-Za-z0-9_]*`) that the
/// lexer reads as a name, not a keyword: what can be written bare as a field.
pub fn is_identifier(name: &str) -> bool {
    let keyword = match lex_kql(name).as_slice() {
        [only] => {
            let kind = SyntaxKind::from_raw(only.kind);
            kind.is_word() && kind != SyntaxKind::IDENT
        }
        _ => false,
    };
    is_plain(name) && !keyword
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn filters_are_filters() {
        for raw in [
            "",
            "  \n// only a comment\n",
            "| where A != 1",
            "// why\n| where A\n| filter B\n| search \"x\"",
            "| join kind=leftanti (W | summarize count() by H) on H",
            "| where (",
        ] {
            assert_eq!(filter_fault(raw), None, "{raw:?}");
        }
    }

    #[test]
    fn everything_else_is_refused() {
        for raw in [
            "| summarize count()",
            "| take 0",
            "| project-away A",
            "| extend A = 1",
            "| where A | take 1",
            "| join (W) on H",
            "| join kind=inner (W) on H",
            "| join kind=leftouter (W) on H",
            "| union T2",
            "| where A; T2",
            "or A == 1",
            "where A == 1",
        ] {
            assert!(filter_fault(raw).is_some(), "{raw:?}");
        }
    }

    #[test]
    fn declared_names_and_identifiers() {
        assert_eq!(
            declared_lets("let a = 1;\nlet b = dynamic([1]);\nT | where A == a"),
            ["a", "b"]
        );
        assert_eq!(declared_lets("T"), Vec::<String>::new());
        for (name, plain) in [
            ("A_1", true),
            ("where", false),
            ("a.b", false),
            ("1a", false),
        ] {
            assert_eq!(is_identifier(name), plain, "{name}");
        }
        for (name, binds) in [
            ("A_1", true),
            ("limit", true),
            ("count", true),
            ("where", false),
            ("by", false),
            // Kusto's reserved words are no names (#4812).
            ("string", false),
            ("first", false),
            ("kind", false),
            ("true", false),
            ("null", false),
            ("a b", false),
            ("x = 1; T", false),
        ] {
            assert_eq!(is_let_name(name), binds, "{name}");
        }
    }
}

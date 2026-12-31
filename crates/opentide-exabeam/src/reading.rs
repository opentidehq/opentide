//! What a filter's tree says, for the lowering to the detection MIR
//! (`opentide-lower`): the terms and connectives of [`crate::syntax_tree`]'s own
//! tree, without their parentheses, each name and value as the query writes it.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use vstd::prelude::*;

use crate::ast::{self, Expr};
use crate::{SyntaxNode, SyntaxToken};

/// How many connectives may be in each other. What is deeper is [`Says::Deep`],
/// so that a reader of the parts may call itself for each one.
pub const DEEPEST: usize = 32;

/// A term or a connective, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What a part of a filter says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// `a OR b`: one list for a chain of them, whatever its parentheses.
    Or(Vec<Part>),
    /// `a AND b`, or terms side by side: a chain in parentheses is part of this
    /// list where `AND` stands between all of its own terms.
    And(Vec<Link>),
    /// `NOT a`.
    Not(Box<Part>),
    /// A test of a field: its name, the operator, and what it asks for.
    Field(String, Sign, Asks),
    /// `field IN "Table"."Column"`: the field, and each string between its
    /// quotes.
    In(String, Vec<String>),
    /// A function that stands alone: its name, and its arguments as written.
    Call(String, Vec<String>),
    /// A value that stands alone, as the query writes it.
    Free(String),
    /// A connective that is in more than [`DEEPEST`] others.
    Deep,
    /// A term that lacks a part, which no query that parses has.
    Broken,
}

/// A term of a chain of `AND`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    /// Whether `AND` is written before it.
    pub joined: bool,
    /// Whether the chain has it as it is, not in parentheses.
    pub bare: bool,
    /// The term.
    pub part: Part,
}

/// The operator of a field's test.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `:`, `=`.
    Loose,
    /// `==`.
    Exact,
    /// `!=`.
    Unequal,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
}

/// What a test of a field asks for: each value as the query writes it, its
/// quotes too.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Asks {
    /// One value.
    One(String),
    /// `(a, b)`.
    List(Vec<String>),
    /// `[a TO b]`, `{a TO b}`, `[a]`: whether each end is a brace, and the bounds.
    Range(bool, bool, Vec<String>),
    /// `RGX("a")`: the function's name and its arguments.
    Call(String, Vec<String>),
    /// None of these, which no query that parses has.
    Broken,
}

/// An expression of a filter.
#[must_use]
pub fn part(of: Expr) -> Part {
    read(of, 0)
}

pub(crate) fn span(of: &SyntaxNode) -> ByteSpan {
    let at = of.text_range();
    ByteSpan::new(at.start().into(), at.end().into())
}

/// An expression without the parentheses around it, and whether it had any.
fn bare(mut of: Expr) -> (Expr, bool) {
    let mut had = false;
    while let Expr::Group(group) = &of {
        match group.expr() {
            Some(inner) => {
                of = inner;
                had = true;
            }
            None => break,
        }
    }
    (of, had)
}

/// The operands of a chain, in their order, each with whether `AND` is written
/// before it.
fn operands(of: &Expr) -> Vec<(bool, Expr)> {
    let mut found = Vec::new();
    let mut joined = false;
    for child in of.syntax().children_with_tokens() {
        if let Some(token) = child.as_token() {
            joined |= token.text().eq_ignore_ascii_case("and");
        } else if let Some(part) = child.into_node().and_then(Expr::cast) {
            found.push((std::mem::take(&mut joined), part));
        }
    }
    found
}

/// The terms of a chain of `OR`, whatever its parentheses. A loop, since a chain
/// may nest as deep as the parser reads.
fn either(of: &Expr) -> Vec<Expr> {
    let mut left: Vec<Expr> = operands(of).into_iter().rev().map(|(_, one)| one).collect();
    let mut found = Vec::new();
    while let Some(one) = left.pop() {
        let (one, _) = bare(one);
        if matches!(one, Expr::OrExpression(_)) {
            left.extend(operands(&one).into_iter().rev().map(|(_, one)| one));
        } else {
            found.push(one);
        }
    }
    found
}

/// The terms of a chain of `AND`, each with whether it is joined and whether it
/// is bare.
fn both(of: &Expr) -> Vec<(bool, bool, Expr)> {
    let mut left: Vec<(bool, bool, Expr)> = operands(of)
        .into_iter()
        .rev()
        .map(|(joined, one)| (joined, true, one))
        .collect();
    let mut found = Vec::new();
    while let Some((joined, outside, one)) = left.pop() {
        let (one, grouped) = bare(one);
        if matches!(one, Expr::AndExpression(_)) {
            let inside = operands(&one);
            // Terms side by side may be alternatives, which stay together.
            if inside.iter().skip(1).all(|(joined, _)| *joined) {
                let more = inside.into_iter().enumerate().rev();
                left.extend(
                    more.map(|(i, (said, one))| (if i == 0 { joined } else { said }, false, one)),
                );
                continue;
            }
        }
        found.push((joined, outside && !grouped, one));
    }
    found
}

/// The text of each token of a list but the commas.
pub(crate) fn texts(of: impl IntoIterator<Item = SyntaxToken>) -> Vec<String> {
    of.into_iter()
        .filter(|token| token.text() != ",")
        .map(|token| token.text().to_owned())
        .collect()
}

fn read(of: Expr, depth: usize) -> Part {
    let (of, _) = bare(of);
    let at = span(of.syntax());
    let says = match &of {
        Expr::OrExpression(_) | Expr::AndExpression(_) | Expr::NotExpression(_)
            if depth > DEEPEST =>
        {
            Says::Deep
        }
        Expr::OrExpression(_) => {
            let parts = either(&of).into_iter();
            Says::Or(parts.map(|one| read(one, depth + 1)).collect())
        }
        Expr::AndExpression(_) => {
            let parts = both(&of).into_iter();
            Says::And(
                parts
                    .map(|(joined, bare, one)| Link {
                        joined,
                        bare,
                        part: read(one, depth + 1),
                    })
                    .collect(),
            )
        }
        Expr::NotExpression(not) => not
            .term()
            .and_then(|term| Expr::cast(term.syntax().clone()))
            .map_or(Says::Broken, |term| {
                Says::Not(Box::new(read(term, depth + 1)))
            }),
        Expr::FieldTerm(term) => field(term),
        Expr::ContextTerm(term) => {
            let tables = term
                .context_tables()
                .filter_map(|table| table.string_token());
            term.field_name()
                .and_then(|name| name.word_token())
                .map_or(Says::Broken, |name| {
                    let tables = tables.map(|token| between_quotes(token.text())).collect();
                    Says::In(name.text().to_owned(), tables)
                })
        }
        Expr::Call(call) => called(call).map_or(Says::Broken, |(name, of)| Says::Call(name, of)),
        Expr::FreeText(free) => free
            .text()
            .map_or(Says::Broken, |token| Says::Free(token.text().to_owned())),
        Expr::Group(_) => Says::Broken,
    };
    Part { at, says }
}

/// What a string holds as written, without its quotes.
fn between_quotes(token: &str) -> String {
    token
        .get(1..token.len().saturating_sub(1))
        .unwrap_or_default()
        .to_owned()
}

fn called(call: &ast::Call) -> Option<(String, Vec<String>)> {
    let name = call.word_token()?;
    Some((name.text().to_owned(), texts(call.arguments())))
}

fn field(term: &ast::FieldTerm) -> Says {
    let name = term.field_name().and_then(|name| name.word_token());
    let sign = term
        .comparison()
        .or_else(|| term.operator())
        .and_then(|token| {
            Some(match token.text() {
                ":" | "=" => Sign::Loose,
                "==" => Sign::Exact,
                "!=" => Sign::Unequal,
                ">" => Sign::Gt,
                ">=" => Sign::Ge,
                "<" => Sign::Lt,
                "<=" => Sign::Le,
                _ => return None,
            })
        });
    let (Some(name), Some(sign)) = (name, sign) else {
        return Says::Broken;
    };
    let asks = match (term.scalar(), term.value()) {
        (Some(value), None) => Asks::One(value.text().to_owned()),
        (None, Some(ast::Value::List(items))) => Asks::List(texts(items.items())),
        (None, Some(ast::Value::Range(range))) => {
            let brace = |of: Option<SyntaxToken>, with: &str| of.is_some_and(|t| t.text() == with);
            let mut bounds = texts(range.bounds());
            bounds.retain(|bound| !bound.eq_ignore_ascii_case("to"));
            Asks::Range(brace(range.open(), "{"), brace(range.close(), "}"), bounds)
        }
        (None, Some(ast::Value::Call(call))) => {
            called(&call).map_or(Asks::Broken, |(name, of)| Asks::Call(name, of))
        }
        _ => Asks::Broken,
    };
    Says::Field(name.text().to_owned(), sign, asks)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(query: &str) -> Part {
        let tree = crate::syntax_tree(query).unwrap();
        let file = ast::SourceFile::cast(tree).unwrap();
        let filter = file.filter().or_else(|| match file.queries().next() {
            Some(ast::Query::Statement(of)) => of.parts().find_map(|part| match part {
                ast::Part::Filter(filter) => Some(filter),
                _ => None,
            }),
            _ => None,
        });
        part(filter.unwrap().expr().unwrap())
    }

    /// A part as a line: `&` where `AND` is written, `~` where terms stand side
    /// by side, and a term not bare in parentheses.
    fn line(of: &Part) -> String {
        match &of.says {
            Says::Or(parts) => {
                let parts: Vec<String> = parts.iter().map(line).collect();
                format!("[{}]", parts.join(" | "))
            }
            Says::And(links) => {
                let mut out = "[".to_owned();
                for (i, link) in links.iter().enumerate() {
                    if i > 0 {
                        out.push_str(if link.joined { " & " } else { " ~ " });
                    }
                    let one = line(&link.part);
                    out.push_str(&if link.bare { one } else { format!("({one})") });
                }
                out.push(']');
                out
            }
            Says::Not(part) => format!("!{}", line(part)),
            Says::Field(name, sign, asks) => format!("{name} {sign:?} {asks:?}"),
            Says::In(name, tables) => format!("{name} in {tables:?}"),
            Says::Call(name, of) => format!("{name}{of:?}"),
            Says::Free(text) => text.clone(),
            Says::Deep => "deep".to_owned(),
            Says::Broken => "broken".to_owned(),
        }
    }

    #[test]
    fn a_filter_is_read_into_its_parts() {
        for (query, parts) in [
            ("\"a\" OR (\"b\" OR \"c\")", r#"["a" | "b" | "c"]"#),
            ("\"a\" AND (\"b\" AND \"c\")", r#"["a" & ("b") & ("c")]"#),
            ("(\"a\" AND \"b\") \"c\"", r#"[("a") & ("b") ~ "c"]"#),
            // Side by side in parentheses, two terms may be alternatives.
            ("\"a\" AND (\"b\" \"c\")", r#"["a" & (["b" ~ "c"])]"#),
            ("NOT (user:\"a\")", r#"!user Loose One("\"a\"")"#),
            ("a:(\"b\", 'c')", r#"a Loose List(["\"b\"", "'c'"])"#),
            ("a:{1 TO 5}", r#"a Loose Range(true, true, ["1", "5"])"#),
            (
                "a:[10.0.0.0/8]",
                r#"a Loose Range(false, false, ["10.0.0.0/8"])"#,
            ),
            ("a:>=5", r#"a Ge One("5")"#),
            ("a:RGXi(\"b\")", r#"a Loose Call("RGXi", ["\"b\""])"#),
            ("RGX(\"b\")", r#"RGX["\"b\""]"#),
            ("user IN \"T\".\"C\"", r#"user in ["T", "C"]"#),
            ("a==\"b\"", r#"a Exact One("\"b\"")"#),
            ("a:<5", r#"a Lt One("5")"#),
            ("a != 5", r#"a Unequal One("5")"#),
            ("a:[1 to 5]", r#"a Loose Range(false, false, ["1", "5"])"#),
            ("a:[1 TO 5}", r#"a Loose Range(false, true, ["1", "5"])"#),
            (
                "a:RGX(\"b\", \"c\")",
                r#"a Loose Call("RGX", ["\"b\"", "\"c\""])"#,
            ),
            ("a:(\"b\", \"b\")", r#"a Loose List(["\"b\"", "\"b\""])"#),
            // The first term of parentheses is joined as they are.
            ("\"z\" (\"a\" AND \"b\")", r#"["z" ~ ("a") & ("b")]"#),
            (
                "\"a\" OR \"b\" OR \"c\" OR \"d\" OR \"e\"",
                r#"["a" | "b" | "c" | "d" | "e"]"#,
            ),
        ] {
            assert_eq!(line(&of(query)), parts, "{query}");
        }
    }

    #[test]
    fn a_filter_nests_as_deep_as_a_reader_may_call_itself() {
        let query = format!("{}\"a\"", "NOT ".repeat(DEEPEST + 8));
        let mut part = of(&query);
        let mut depth = 0;
        while let Says::Not(inner) = part.says {
            part = *inner;
            depth += 1;
        }
        assert_eq!((depth, part.says), (DEEPEST + 1, Says::Deep));
    }

    #[test]
    fn each_comparison_sign_is_read_as_itself() {
        for (query, parts) in [
            ("a > 1", r#"a Gt One("1")"#),
            ("a >= 1", r#"a Ge One("1")"#),
            ("a < 1", r#"a Lt One("1")"#),
            ("a <= 1", r#"a Le One("1")"#),
        ] {
            assert_eq!(line(&of(query)), parts, "{query}");
        }
    }

    /// `AND` and `OR` count towards the depth as `NOT` does: a chain that
    /// alternates them is cut at the same place.
    #[test]
    fn alternating_connectives_are_cut_at_the_same_depth() {
        let levels = DEEPEST + 8;
        for (first, second) in [("OR", "AND"), ("AND", "OR")] {
            let mut query = String::new();
            for level in 0..levels {
                let joined = if level % 2 == 0 { first } else { second };
                query.push_str(&format!("\"a\" {joined} ("));
            }
            query.push_str("\"b\"");
            query.push_str(&")".repeat(levels));
            let mut part = of(&query);
            let mut depth = 0;
            loop {
                part = match part.says {
                    Says::Or(mut parts) => parts.pop().unwrap(),
                    Says::And(mut links) => links.pop().unwrap().part,
                    says => {
                        assert_eq!((depth, says), (DEEPEST + 1, Says::Deep), "{first}");
                        break;
                    }
                };
                depth += 1;
            }
        }
    }
}

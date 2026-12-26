//! What a query's tree says, for the lowering to the detection MIR (`opentide-lower`): the
//! clauses of [`crate::syntax_tree`]'s own tree, without their parentheses, each value as the
//! query writes it.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use vstd::prelude::*;

use crate::Lang;
use crate::ast::{self, Expr, FieldValue, ValueExpr};

/// How many clauses may be in each other. What is deeper is [`Says::Deep`], so that a reader
/// of the parts may call itself for each one.
pub const DEEPEST: usize = 32;

/// A clause, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What a clause says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// `a OR b`: one list for a chain of them, whatever its parentheses. None of its parts is
    /// an `Or`.
    Or(Vec<Part>),
    /// `a b`, `a AND b`: one list in the same way.
    And(Vec<Part>),
    /// `-a`, `!a`, `NOT a`.
    Not(Box<Part>),
    /// `+a`.
    Plus,
    /// `*:*`.
    All,
    /// `CIDR(field,block,…)`: the field, the text of each block, and where each is.
    Cidr(Field, Vec<String>, Vec<ByteSpan>),
    /// `field:value`.
    Clause(Field, Value),
    /// A term without a field, as the query writes it.
    Term(String),
    /// A phrase without a field, its quotes too.
    Phrase(String),
    /// `>5` without a field.
    Comparison,
    /// `[1 TO 5]` without a field.
    Range,
    /// A connective that is in more than [`DEEPEST`] others.
    Deep,
    /// A clause that lacks a part, which no query that parses has.
    Broken,
}

/// The field of a clause.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    /// How it is written.
    pub kind: Kind,
    /// Its name as the query writes it.
    pub text: String,
}

/// How a field is written.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `@name`, `#name` or `name`.
    Name,
    /// `"name"`.
    Quoted,
    /// `*`.
    All,
}

/// A value of a field, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Value {
    /// Where the query writes it; of the outermost, its whole clause.
    pub at: ByteSpan,
    /// What it asks for.
    pub asks: Asks,
}

/// What a value of a field asks for.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Asks {
    /// `(a OR b)`: one list for a chain of them, whatever its parentheses.
    Or(Vec<Value>),
    /// `(a b)`, `(a AND b)`: one list in the same way.
    And(Vec<Value>),
    /// `(-a)`, `(!a)`, `(NOT a)`.
    Not(Box<Value>),
    /// `>5`: the operator, and the text of what is compared with.
    Comparison(Sign, Bound),
    /// `[1 TO 5]`: the lower end and the upper one.
    Range(Sign, Bound, Sign, Bound),
    /// A term, as the query writes it.
    Term(String),
    /// A phrase, its quotes too.
    Phrase(String),
    /// A connective that is in more than [`DEEPEST`] others.
    Deep,
    /// A value that lacks a part, which no query that parses has.
    Broken,
}

/// How a value stands to a bound.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// Above it.
    Gt,
    /// Above it, or it.
    Ge,
    /// Below it.
    Lt,
    /// Below it, or it.
    Le,
}

/// What a value is compared with.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bound {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Its text there.
    pub text: String,
}

/// The clause a query is; `None` for a query without one.
///
/// # Errors
///
/// When the query does not parse: where, and what is said of it.
pub fn read(source: &str) -> Result<Option<Part>, (ByteSpan, String)> {
    let tree = crate::syntax_tree(source)?;
    Ok(tree.expr().map(|of| clause(of, source, 0)))
}

fn span(of: &impl AstNode<Language = Lang>) -> ByteSpan {
    let at = of.syntax().text_range();
    ByteSpan::new(at.start().into(), at.end().into())
}

fn text(of: &impl AstNode<Language = Lang>, source: &str) -> String {
    let at = span(of);
    source.get(at.start..at.end).unwrap_or_default().to_owned()
}

/// An expression without the parentheses around it. An empty pair does not parse.
fn bare(mut of: Expr) -> Expr {
    while let Expr::Group(group) = &of {
        match group.expr() {
            Some(inner) => of = inner,
            None => break,
        }
    }
    of
}

/// The parts of a chain of one connective, in their order, whatever its parentheses. A loop,
/// since a chain may nest as deep as the parser reads.
fn chain<T>(of: Vec<T>, bare: fn(T) -> T, inside: impl Fn(&T) -> Option<Vec<T>>) -> Vec<T> {
    let mut left = of;
    left.reverse();
    let mut parts = Vec::new();
    while let Some(one) = left.pop() {
        let one = bare(one);
        match inside(&one) {
            Some(mut more) => {
                more.reverse();
                left.append(&mut more);
            }
            None => parts.push(one),
        }
    }
    parts
}

fn clause(of: Expr, source: &str, depth: usize) -> Part {
    let of = bare(of);
    let at = span(&of);
    let each = |parts: Vec<Expr>| -> Vec<Part> {
        parts
            .into_iter()
            .map(|one| clause(one, source, depth + 1))
            .collect()
    };
    let says = match &of {
        Expr::OrExpr(_) | Expr::AndExpr(_) | Expr::NotExpr(_) if depth > DEEPEST => Says::Deep,
        Expr::OrExpr(or) => Says::Or(each(chain(or.exprs().collect(), bare, |one| match one {
            Expr::OrExpr(of) => Some(of.exprs().collect()),
            _ => None,
        }))),
        Expr::AndExpr(and) => {
            Says::And(each(chain(and.exprs().collect(), bare, |one| match one {
                Expr::AndExpr(of) => Some(of.exprs().collect()),
                _ => None,
            })))
        }
        Expr::NotExpr(not) if not.plus_token().is_some() => Says::Plus,
        Expr::NotExpr(not) => not.operand().map_or(Says::Broken, |operand| {
            Says::Not(Box::new(clause(operand, source, depth + 1)))
        }),
        Expr::MatchAll(_) => Says::All,
        Expr::CidrCall(call) => call.field().map_or(Says::Broken, |of| {
            let blocks = call.cidr_blocks().map(|block| text(&block, source));
            let places = call.cidr_blocks().map(|block| span(&block));
            Says::Cidr(field(&of, source), blocks.collect(), places.collect())
        }),
        Expr::FieldClause(clause) => match (clause.field(), clause.value()) {
            (Some(of), Some(value)) => {
                Says::Clause(field(&of, source), of_field(value, at, source, depth))
            }
            _ => Says::Broken,
        },
        Expr::Term(_) => Says::Term(text(&of, source)),
        Expr::Phrase(_) => Says::Phrase(text(&of, source)),
        Expr::Comparison(_) => Says::Comparison,
        Expr::Range(_) => Says::Range,
        Expr::Group(_) => Says::Broken,
    };
    Part { at, says }
}

fn field(of: &ast::Field, source: &str) -> Field {
    let (kind, text) = match of {
        ast::Field::Attribute(of) => (Kind::Name, text(of, source)),
        ast::Field::CalculatedField(of) => (Kind::Name, text(of, source)),
        ast::Field::TagKey(of) => (Kind::Name, text(of, source)),
        ast::Field::AllAttributes(of) => (Kind::All, text(of, source)),
        ast::Field::QuotedField(of) => (Kind::Quoted, text(of, source)),
    };
    Field { kind, text }
}

/// The value of a clause, which is where the clause is: that is what an operator around it takes.
fn of_field(of: FieldValue, at: ByteSpan, source: &str, depth: usize) -> Value {
    let of = match of {
        FieldValue::ValueGroup(of) => ValueExpr::ValueGroup(of),
        FieldValue::Term(of) => ValueExpr::Term(of),
        FieldValue::Phrase(of) => ValueExpr::Phrase(of),
        FieldValue::Comparison(of) => ValueExpr::Comparison(of),
        FieldValue::Range(of) => ValueExpr::Range(of),
    };
    let asks = value(of, source, depth).asks;
    Value { at, asks }
}

fn bare_value(mut of: ValueExpr) -> ValueExpr {
    while let ValueExpr::ValueGroup(group) = &of {
        match group.value_expr() {
            Some(inner) => of = inner,
            None => break,
        }
    }
    of
}

fn value(of: ValueExpr, source: &str, depth: usize) -> Value {
    let of = bare_value(of);
    let each = |parts: Vec<ValueExpr>| -> Vec<Value> {
        parts
            .into_iter()
            .map(|one| value(one, source, depth + 1))
            .collect()
    };
    let (at, asks) = match &of {
        ValueExpr::ValueOrExpr(or) => (
            span(or),
            if depth > DEEPEST {
                Asks::Deep
            } else {
                let parts = chain(or.value_exprs().collect(), bare_value, |one| match one {
                    ValueExpr::ValueOrExpr(of) => Some(of.value_exprs().collect()),
                    _ => None,
                });
                Asks::Or(each(parts))
            },
        ),
        ValueExpr::ValueAndExpr(and) => (
            span(and),
            if depth > DEEPEST {
                Asks::Deep
            } else {
                let parts = chain(and.value_exprs().collect(), bare_value, |one| match one {
                    ValueExpr::ValueAndExpr(of) => Some(of.value_exprs().collect()),
                    _ => None,
                });
                Asks::And(each(parts))
            },
        ),
        ValueExpr::ValueNotExpr(not) => (
            span(not),
            match not.operand() {
                _ if depth > DEEPEST => Asks::Deep,
                Some(operand) => Asks::Not(Box::new(value(operand, source, depth + 1))),
                None => Asks::Broken,
            },
        ),
        ValueExpr::ValueGroup(group) => (span(group), Asks::Broken),
        ValueExpr::Term(of) => (span(of), Asks::Term(text(of, source))),
        ValueExpr::Phrase(of) => (span(of), Asks::Phrase(text(of, source))),
        ValueExpr::Comparison(of) => (
            span(of),
            match (of.operator(), of.term()) {
                (Some(operator), Some(term)) => {
                    let sign = match operator.text() {
                        ">" => Sign::Gt,
                        ">=" => Sign::Ge,
                        "<" => Sign::Lt,
                        _ => Sign::Le,
                    };
                    Asks::Comparison(sign, bound(&term, source))
                }
                _ => Asks::Broken,
            },
        ),
        ValueExpr::Range(of) => (
            span(of),
            match (of.lower(), of.upper()) {
                (Some(lower), Some(upper)) => Asks::Range(
                    if of.l_curly_token().is_some() {
                        Sign::Gt
                    } else {
                        Sign::Ge
                    },
                    bound(&lower, source),
                    if of.r_curly_token().is_some() {
                        Sign::Lt
                    } else {
                        Sign::Le
                    },
                    bound(&upper, source),
                ),
                _ => Asks::Broken,
            },
        ),
    };
    Value { at, asks }
}

fn bound(of: &impl AstNode<Language = Lang>, source: &str) -> Bound {
    Bound {
        at: span(of),
        text: text(of, source),
    }
}

#[cfg(test)]
mod tests {
    use super::{Asks, DEEPEST, Kind, Part, Says, Value, read};
    use crate::ast::{Expr, ValueExpr};

    fn all<T>(of: &[T], with: &str, line: fn(&T) -> String) -> String {
        let each: Vec<_> = of.iter().map(line).collect();
        format!("({})", each.join(with))
    }

    /// A clause as one line, with parentheses around each connective.
    fn line(part: &Part) -> String {
        match &part.says {
            Says::Or(of) => all(of, " or ", line),
            Says::And(of) => all(of, " and ", line),
            Says::Not(of) => format!("not {}", line(of)),
            Says::Cidr(field, blocks, _) => format!("cidr {} {blocks:?}", field.text),
            Says::Clause(field, of) => {
                let kind = match field.kind {
                    Kind::Name => "",
                    Kind::Quoted => "quoted ",
                    Kind::All => "all ",
                };
                format!("{kind}{} = {}", field.text, value(of))
            }
            Says::Term(text) => format!("term {text}"),
            Says::Phrase(text) => format!("phrase {text}"),
            other => format!("{other:?}"),
        }
    }

    fn value(of: &Value) -> String {
        match &of.asks {
            Asks::Or(of) => all(of, " or ", value),
            Asks::And(of) => all(of, " and ", value),
            Asks::Not(of) => format!("not {}", value(of)),
            Asks::Comparison(sign, of) => format!("{sign:?} {}", of.text),
            Asks::Range(low, from, high, to) => {
                format!("{low:?} {} {high:?} {}", from.text, to.text)
            }
            Asks::Term(text) => format!("term {text}"),
            Asks::Phrase(text) => format!("phrase {text}"),
            other => format!("{other:?}"),
        }
    }

    fn part(query: &str) -> Part {
        read(query)
            .unwrap_or_else(|e| panic!("{query}: {e:?}"))
            .unwrap_or_else(|| panic!("{query}: no clause"))
    }

    #[test]
    fn a_query_is_its_clauses() {
        for (query, is) in [
            ("a", "term a"),
            (r#""a b""#, r#"phrase "a b""#),
            ("*:*", "All"),
            ("*", "term *"),
            ("a b OR c", "((term a and term b) or term c)"),
            ("a && b || c", "((term a and term b) or term c)"),
            ("a (b OR c)", "(term a and (term b or term c))"),
            (
                "a OR (b OR (c)) OR d",
                "(term a or term b or term c or term d)",
            ),
            (
                "((a AND b) c) d",
                "(term a and term b and term c and term d)",
            ),
            ("-a", "not term a"),
            ("!a", "not term a"),
            ("NOT a", "not term a"),
            ("+a", "Plus"),
            ("-(a OR b)", "not (term a or term b)"),
            (r"@a.b\ c:x\:y", r"@a.b\ c = term x\:y"),
            ("#n:1", "#n = term 1"),
            ("env:prod", "env = term prod"),
            ("*:x", "all * = term x"),
            (r#""a.b":x"#, r#"quoted "a.b" = term x"#),
            (r#"@a:"x y""#, r#"@a = phrase "x y""#),
            ("@a:((x))", "@a = term x"),
            (
                "@a:(x OR (y OR -z) OR (u v))",
                "@a = (term x or term y or not term z or (term u and term v))",
            ),
            (
                "@a:(x y (z w))",
                "@a = (term x and term y and term z and term w)",
            ),
            ("@a:(!x)", "@a = not term x"),
            ("@a:>5", "@a = Gt 5"),
            ("@a:>=5ms", "@a = Ge 5ms"),
            ("@a:<-1", "@a = Lt -1"),
            ("@a:<=5", "@a = Le 5"),
            ("@a:[1 TO 5]", "@a = Ge 1 Le 5"),
            ("@a:{1 TO 5}", "@a = Gt 1 Lt 5"),
            ("@a:[1 TO 5}", "@a = Ge 1 Lt 5"),
            ("@a:{* TO 5]", "@a = Gt * Le 5"),
            (">5", "Comparison"),
            ("[1 TO 5]", "Range"),
            (
                "CIDR(@ip,10.0.0.0/8,fc00::/7)",
                r#"cidr @ip ["10.0.0.0/8", "fc00::/7"]"#,
            ),
        ] {
            assert_eq!(line(&part(query)), is, "{query}");
        }
        assert_eq!(read(""), Ok(None));
        assert!(read("(a").is_err());
    }

    /// A clause is where it is without its parentheses, and so is a value, but for the
    /// outermost one of a clause.
    #[test]
    fn a_part_is_where_the_query_writes_it() {
        let query = "(@a:(x OR (y))) (b)";
        let at = |at: opentide_core::ByteSpan| query.get(at.start..at.end).unwrap();
        let whole = part(query);
        assert_eq!(at(whole.at), query);
        let Says::And(of) = &whole.says else {
            panic!("{whole:?}");
        };
        assert_eq!(at(of[0].at), "@a:(x OR (y))");
        assert_eq!(at(of[1].at), "b");
        let Says::Clause(_, value) = &of[0].says else {
            panic!("{whole:?}");
        };
        assert_eq!(at(value.at), "@a:(x OR (y))");
        let Asks::Or(of) = &value.asks else {
            panic!("{whole:?}");
        };
        assert_eq!(at(of[0].at), "x");
        assert_eq!(at(of[1].at), "y");
    }

    /// A connective is read in [`DEEPEST`] others and not in one more: of clauses
    /// and of a field's values alike.
    #[test]
    fn a_connective_in_more_than_the_bound_is_deep() {
        // `inner` in `n` negations, and what that reads as.
        let negated =
            |n: usize, inner: &str| format!("{}{inner}{}", "-(".repeat(n), ")".repeat(n));
        let nots = |n: usize, inner: &str| format!("{}{inner}", "not ".repeat(n));
        for (inner, is) in [
            ("a OR b", "(term a or term b)"),
            ("a AND b", "(term a and term b)"),
            ("-a", "not term a"),
        ] {
            for (n, is) in [(DEEPEST, is), (DEEPEST + 1, "Deep")] {
                let clause = negated(n, inner);
                assert_eq!(line(&part(&clause)), nots(n, is), "{clause}");
                let values = format!("@x:({clause})");
                let read = format!("@x = {}", nots(n, is));
                assert_eq!(line(&part(&values)), read, "{values}");
            }
        }
    }

    /// Whether a query of the names `a` to `d` holds where some are there, read
    /// off the grammar's own tree, connective by connective.
    fn holds(of: &Expr, there: u8) -> bool {
        match of {
            Expr::OrExpr(of) => of.exprs().any(|one| holds(&one, there)),
            Expr::AndExpr(of) => of.exprs().all(|one| holds(&one, there)),
            Expr::NotExpr(of) => !holds(&of.operand().unwrap(), there),
            Expr::Group(of) => holds(&of.expr().unwrap(), there),
            other => is_there(&rowan_text(other), there),
        }
    }

    fn holds_value(of: &ValueExpr, there: u8) -> bool {
        match of {
            ValueExpr::ValueOrExpr(of) => of.value_exprs().any(|one| holds_value(&one, there)),
            ValueExpr::ValueAndExpr(of) => of.value_exprs().all(|one| holds_value(&one, there)),
            ValueExpr::ValueNotExpr(of) => !holds_value(&of.operand().unwrap(), there),
            ValueExpr::ValueGroup(of) => holds_value(&of.value_expr().unwrap(), there),
            other => is_there(&rowan_text(other), there),
        }
    }

    fn rowan_text(of: &impl crate::AstNode<Language = crate::Lang>) -> String {
        of.syntax().text().to_string()
    }

    fn is_there(name: &str, there: u8) -> bool {
        there & 1 << (name.as_bytes()[0] - b'a') != 0
    }

    fn part_holds(of: &Part, there: u8) -> bool {
        match &of.says {
            Says::Or(of) => of.iter().any(|one| part_holds(one, there)),
            Says::And(of) => of.iter().all(|one| part_holds(one, there)),
            Says::Not(of) => !part_holds(of, there),
            Says::Term(text) => is_there(text, there),
            Says::Clause(_, of) => value_holds(of, there),
            other => panic!("{other:?}"),
        }
    }

    fn value_holds(of: &Value, there: u8) -> bool {
        match &of.asks {
            Asks::Or(of) => of.iter().any(|one| value_holds(one, there)),
            Asks::And(of) => of.iter().all(|one| value_holds(one, there)),
            Asks::Not(of) => !value_holds(of, there),
            Asks::Term(text) => is_there(text, there),
            other => panic!("{other:?}"),
        }
    }

    /// Every query of up to four names, two connectives, `-` and parentheses holds as its tree
    /// does: to make one list of a chain changes nothing.
    #[test]
    fn a_chain_holds_as_its_tree_does() {
        let mut queries: Vec<String> = Vec::new();
        for shape in [
            "%a ~ %b ~ %c ~ %d",
            "%(%a ~ %b) ~ %c ~ %d",
            "%a ~ %(%b ~ %c) ~ %d",
            "%a ~ %b ~ %(%c ~ %d)",
            "%(%a ~ %b) ~ %(%c ~ %d)",
            "%(%(%a ~ %b) ~ %c) ~ %d",
            "%a ~ %(%b ~ %(%c ~ %d))",
        ] {
            let (signs, words) = (shape.matches('%').count(), shape.matches('~').count());
            for choice in 0_u32..1 << (signs + words) {
                let mut nth = 0;
                let mut query = String::new();
                for c in shape.chars() {
                    let set = choice >> nth & 1 == 1;
                    match c {
                        '%' if set => query.push('-'),
                        '~' => query.push_str(if set { "OR" } else { "AND" }),
                        '%' => {}
                        other => query.push(other),
                    }
                    nth += usize::from(matches!(c, '%' | '~'));
                }
                queries.push(query);
            }
        }
        for query in queries {
            let tree = crate::syntax_tree(&query).unwrap().expr().unwrap();
            let read = part(&query);
            let grouped = format!("@x:({query})");
            let of_values = part(&grouped);
            let Expr::FieldClause(clause) = crate::syntax_tree(&grouped).unwrap().expr().unwrap()
            else {
                panic!("{grouped}");
            };
            let crate::ast::FieldValue::ValueGroup(values) = clause.value().unwrap() else {
                panic!("{grouped}");
            };
            let values = values.value_expr().unwrap();
            for there in 0..16 {
                assert_eq!(part_holds(&read, there), holds(&tree, there), "{query}");
                assert_eq!(
                    part_holds(&of_values, there),
                    holds_value(&values, there),
                    "{grouped}"
                );
            }
        }
    }

    /// As deep as the parser reads, with 1 MB of stack: what is past the bound says so.
    #[test]
    fn nesting_is_bounded() {
        let mut both = "a".to_owned();
        for n in 0..998 {
            both = format!("({both} {} b)", if n % 2 == 0 { "OR" } else { "AND" });
        }
        let not = format!("{}a{}", "-(".repeat(499), ")".repeat(499));
        for query in [both.clone(), not, format!("@x:{both}")] {
            std::thread::Builder::new()
                .stack_size(1 << 20)
                .spawn(move || assert!(line(&part(&query)).contains("Deep")))
                .unwrap()
                .join()
                .unwrap();
        }
        // A chain is no deeper for its parentheses.
        let chain = format!("{}a{}", "(".repeat(900), " OR b)".repeat(900));
        let Says::Or(of) = part(&chain).says else {
            panic!("{chain}");
        };
        assert_eq!(of.len(), 901);
    }
}

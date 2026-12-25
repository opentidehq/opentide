//! What a query's tree says, for the lowering to the detection MIR (`opentide-lower`): the
//! clauses of [`crate::analyze`]'s own tree, with their fields and values read.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::ops::Range;

use opentide_core::ByteSpan;

use crate::check::{field_value, text};
use crate::ecs::{quote_body, unescape, unescape_quoted};
use crate::syntax::{SyntaxElement, SyntaxKind as K, SyntaxNode};
use crate::{elasticsearch, parser};

/// Whose grammar reads a query.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Reader {
    /// Kibana's, which a rule of Elastic Security goes through.
    #[default]
    Kibana,
    /// Elasticsearch's, which reads ES|QL's `KQL("…")`.
    Elasticsearch,
}

/// A clause, and where it is: without the parentheses around it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What a clause says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// `a or b`, also in a list of values.
    Or(Vec<Part>),
    /// `a and b`, also in a list of values.
    And(Vec<Part>),
    /// `not a`.
    Not(Box<Part>),
    /// `path:{ … }`.
    Nested(Literal, Box<Part>),
    /// `field > value`.
    Range(Literal, Order, Literal),
    /// `field:value`, or a value alone.
    Value(Option<Literal>, Literal),
}

/// An operator of a range.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Order {
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// A field's name or a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Literal {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Whether it is between quotes.
    pub quoted: bool,
    /// The texts between its wildcards: one where it has none.
    pub pieces: Vec<String>,
}

impl Literal {
    /// Its text, where it has no wildcard.
    #[must_use]
    pub fn text(&self) -> Option<&str> {
        match self.pieces.as_slice() {
            [only] => Some(only),
            _ => None,
        }
    }

    /// Whether it is wildcards alone.
    #[must_use]
    pub fn is_any(&self) -> bool {
        self.pieces.len() > 1 && self.pieces.iter().all(String::is_empty)
    }
}

/// Where a query stops to parse, and what the parser says there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unread {
    /// The place.
    pub at: ByteSpan,
    /// The message.
    pub says: String,
}

/// The clause a query is; `None` for a query without one, which asks for nothing.
///
/// # Errors
///
/// When the query does not parse.
pub fn read(source: &str, by: Reader) -> Result<Option<Part>, Unread> {
    let (root, parse) = match by {
        Reader::Kibana => parser::parse(source, false),
        Reader::Elasticsearch => elasticsearch::parse(source),
    };
    if let Some(error) = parse.errors.first() {
        return Err(Unread {
            at: span(error.gap.into()),
            says: error.message.clone(),
        });
    }
    let clause = root.children().next().and_then(|n| clause(&n, source));
    Ok(match by {
        Reader::Kibana => clause,
        Reader::Elasticsearch => clause.map(|mut part| {
            spaced(&mut part, source);
            part
        }),
    })
}

/// Reads the unquoted values again as Elasticsearch does: a run of space is one
/// space, and a `\\` before one is kept.
fn spaced(part: &mut Part, source: &str) {
    match &mut part.says {
        Says::Or(of) | Says::And(of) => of.iter_mut().for_each(|p| spaced(p, source)),
        Says::Not(of) | Says::Nested(_, of) => spaced(of, source),
        Says::Range(_, _, value) | Says::Value(_, value) => {
            if value.quoted {
                return;
            }
            let raw = source.get(value.at.start..value.at.end).unwrap_or_default();
            let (mut out, mut escaped, mut space) = (String::new(), false, false);
            for c in raw.chars() {
                if escaped && c.is_whitespace() {
                    out.push('\\');
                }
                if !(c.is_whitespace() && space && !escaped) {
                    out.push(if c.is_whitespace() { ' ' } else { c });
                }
                space = c.is_whitespace();
                escaped = c == '\\' && !escaped;
            }
            value.pieces = pieces(&out);
        }
    }
}

fn span(at: Range<usize>) -> ByteSpan {
    ByteSpan::new(at.start, at.end)
}

/// The tokens and nodes of a node, without the space between them.
fn inside(node: &SyntaxNode) -> impl Iterator<Item = SyntaxElement> {
    node.children_with_tokens()
        .filter(|e| e.kind() != K::Whitespace)
}

fn clauses(node: &SyntaxNode, source: &str) -> Vec<Part> {
    node.children().filter_map(|n| clause(&n, source)).collect()
}

fn clause(node: &SyntaxNode, source: &str) -> Option<Part> {
    let says = match node.kind() {
        K::Group => return clause(&node.children().next()?, source),
        K::OrQuery => Says::Or(clauses(node, source)),
        K::AndQuery => Says::And(clauses(node, source)),
        K::NotQuery => Says::Not(Box::new(clause(&node.children().next()?, source)?)),
        K::NestedQuery => {
            let path = literal(&inside(node).next()?, source);
            Says::Nested(path?, Box::new(clause(&node.children().nth(1)?, source)?))
        }
        K::RangeExpression => {
            let mut parts = inside(node);
            let field = literal(&parts.next()?, source)?;
            let order = match parts.next()?.kind() {
                K::Lt => Order::Lt,
                K::Lte => Order::Le,
                K::Gt => Order::Gt,
                _ => Order::Ge,
            };
            Says::Range(field, order, literal(&parts.next()?, source)?)
        }
        K::FieldValueExpression => {
            let field = literal(&inside(node).next()?, source)?;
            return values(&field_value(node)?, &field, node, source);
        }
        K::ValueExpression => Says::Value(None, literal(&inside(node).next()?, source)?),
        _ => return None,
    };
    let at = span(node.text_range().into());
    Some(Part { at, says })
}

/// The values of one field: `whole` is the clause where there is but one.
fn values(of: &SyntaxElement, field: &Literal, whole: &SyntaxNode, source: &str) -> Option<Part> {
    let each = |node: &SyntaxNode| -> Vec<Part> {
        inside(node)
            .filter(|e| !matches!(e.kind(), K::OrKw | K::AndKw | K::NotKw))
            .filter_map(|e| listed(&e, field, source))
            .collect()
    };
    if let Some(node) = of.as_node() {
        let says = match node.kind() {
            K::ValueList => {
                let of = inside(node).find(|e| !matches!(e.kind(), K::LParen | K::RParen))?;
                return listed(&of, field, source);
            }
            K::OrList => Says::Or(each(node)),
            K::AndList => Says::And(each(node)),
            K::NotList => Says::Not(Box::new(each(node).pop()?)),
            _ => Says::Value(Some(field.clone()), literal(of, source)?),
        };
        let at = match says {
            Says::Value(..) => whole.text_range(),
            _ => node.text_range(),
        };
        let at = span(at.into());
        return Some(Part { at, says });
    }
    let at = span(whole.text_range().into());
    let says = Says::Value(Some(field.clone()), literal(of, source)?);
    Some(Part { at, says })
}

/// What stands in a list of values.
fn listed(of: &SyntaxElement, field: &Literal, source: &str) -> Option<Part> {
    match of.as_node() {
        Some(node) if node.kind() != K::UnquotedLiteral => values(of, field, node, source),
        _ => Some(Part {
            at: span(of.text_range().into()),
            says: Says::Value(Some(field.clone()), literal(of, source)?),
        }),
    }
}

/// A field's name or a value: a quoted string, or words.
fn literal(of: &SyntaxElement, source: &str) -> Option<Literal> {
    let of = match of.as_node() {
        Some(node) if node.kind() != K::UnquotedLiteral => inside(node).next()?,
        _ => of.clone(),
    };
    let raw = text(of.text_range(), source);
    let quoted = of.kind() == K::QuotedString;
    let pieces = if quoted {
        vec![unescape_quoted(quote_body(raw))]
    } else {
        pieces(raw)
    };
    Some(Literal {
        at: span(of.text_range().into()),
        quoted,
        pieces,
    })
}

/// The texts between the wildcards of an unquoted value. The spaces around it are cut after
/// its escapes are read, as Kibana does (`chars.join('').trim()`).
fn pieces(raw: &str) -> Vec<String> {
    let mut pieces = Vec::new();
    let (mut from, mut escaped) = (0, false);
    for (at, c) in raw.char_indices() {
        if c == '*' && !escaped {
            pieces.push(unescape(raw.get(from..at).unwrap_or_default()).0);
            from = at + 1;
        }
        escaped = c == '\\' && !escaped;
    }
    pieces.push(unescape(raw.get(from..).unwrap_or_default()).0);
    let space = |c: char| c.is_whitespace() && c != '\u{85}' || c == '\u{feff}';
    if let Some(first) = pieces.first_mut() {
        *first = first.trim_start_matches(space).to_owned();
    }
    if let Some(last) = pieces.last_mut() {
        last.truncate(last.trim_end_matches(space).len());
    }
    pieces
}

#[cfg(test)]
mod tests {
    use super::{Part, Reader, Says, read};

    /// A clause as one line.
    fn line(part: &Part) -> String {
        let all = |of: &[Part], with: &str| {
            let each: Vec<_> = of.iter().map(line).collect();
            format!("({})", each.join(with))
        };
        match &part.says {
            Says::Or(of) => all(of, " or "),
            Says::And(of) => all(of, " and "),
            Says::Not(of) => format!("not {}", line(of)),
            Says::Nested(path, of) => format!("{:?}{{{}}}", path.pieces, line(of)),
            Says::Range(field, order, value) => {
                format!("{:?} {order:?} {:?}", field.pieces, value.pieces)
            }
            Says::Value(Some(field), value) => format!("{:?}:{:?}", field.pieces, value.pieces),
            Says::Value(None, value) => format!("{:?}", value.pieces),
        }
    }

    fn says(query: &str) -> String {
        let part = read(query, Reader::Kibana).unwrap_or_else(|e| panic!("{query}: {e:?}"));
        part.as_ref().map_or_else(String::new, line)
    }

    #[test]
    fn a_query_is_its_clauses() {
        for (query, is) in [
            ("", ""),
            ("a:1", r#"["a"]:["1"]"#),
            ("a : foo bar ", r#"["a"]:["foo bar"]"#),
            (r#"a:"foo*""#, r#"["a"]:["foo*"]"#),
            (r"a:f*\*o*", r#"["a"]:["f", "*o", ""]"#),
            (r"a:f\\*", r#"["a"]:["f\\", ""]"#),
            ("*", r#"["", ""]"#),
            (
                "not (a:1 or b >= 2)",
                r#"not (["a"]:["1"] or ["b"] Ge ["2"])"#,
            ),
            (
                "a:(1 or not (2 and 3))",
                r#"(["a"]:["1"] or not (["a"]:["2"] and ["a"]:["3"]))"#,
            ),
            ("a:((1))", r#"["a"]:["1"]"#),
            (
                "a:{ b:1 and c < 2 }",
                r#"["a"]{(["b"]:["1"] and ["c"] Lt ["2"])}"#,
            ),
            (r"a:\u0066oo\u0020", r#"["a"]:["foo"]"#),
        ] {
            assert_eq!(says(query), is, "{query}");
        }
    }

    #[test]
    fn elasticsearch_reads_a_run_of_space_as_one() {
        for (query, is) in [
            ("a:x   y", "x y"),
            (r"a:x\ y", r"x\ y"),
            ("a:\"x  y\"", "x  y"),
        ] {
            let part = read(query, Reader::Elasticsearch).ok().flatten();
            let Some(Says::Value(_, value)) = part.map(|p| p.says) else {
                panic!("{query}");
            };
            assert_eq!(value.text(), Some(is), "{query}");
        }
    }

    #[test]
    fn a_clause_is_where_the_query_writes_it() {
        let query = "(a:1 or b:(x and \"y\"))";
        let part = read(query, Reader::Kibana)
            .ok()
            .flatten()
            .expect("a clause");
        let at = |part: &Part| query.get(part.at.start..part.at.end).map(str::to_owned);
        assert_eq!(at(&part).as_deref(), Some("a:1 or b:(x and \"y\")"));
        let Says::Or(of) = &part.says else {
            panic!("{part:?}");
        };
        assert_eq!(
            of.iter().filter_map(at).collect::<Vec<_>>(),
            ["a:1", "x and \"y\""]
        );
    }
}

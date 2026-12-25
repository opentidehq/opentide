//! `parse` and `parse-where`: their parts as one regular expression.
//!
//! Asked of Kusto on 2026-12-24: a text of the pattern is found anywhere when it
//! is first; what a column takes is the least that lets the rest match, and all
//! the rest when it is last; a `long` is digits with a sign, a `real` has no
//! exponent; white space before a number is passed over; the whole text is
//! covered unless `*` ends the pattern.
//!
//! Verus: out of scope (rule 5): it writes a pattern; tests hold it to what Kusto
//! gave

use std::fmt::Write as _;

use opentide_kql::ast::ParsePart;

use super::name_of;
use super::types::Type;
use crate::form::{Choice, Op, Predicate, Term, int};
use crate::words::{Case, Dialect, Span, Truth};

/// A pattern, with the column each of its groups gives.
pub(super) struct Written {
    text: String,
    case: Case,
    pub(super) columns: Vec<(String, Type)>,
}

/// The pattern of some parts; `None` for one nobody can write.
pub(super) fn pattern(
    parts: &[ParsePart],
    raw: bool,
    flags: Option<&str>,
    named: impl Fn(&str) -> Type,
) -> Option<Written> {
    let flags = flags.unwrap_or_default();
    if flags.contains('U') || flags.contains('m') {
        return None;
    }
    let mut columns = Vec::new();
    let mut text = String::from("(?s)^");
    let mut skips = false;
    for (n, part) in parts.iter().enumerate() {
        let last = n + 1 == parts.len();
        match part {
            ParsePart::ParsePiece(of) => {
                let token = of.piece()?;
                if token.text() == "*" {
                    text.push_str(if last { ".*" } else { ".*?" });
                    skips = true;
                    continue;
                }
                if n == 0 {
                    text.push_str(".*?");
                }
                let piece = opentide_kql::string_token_value(token.text());
                if raw {
                    // A group of its own would move the numbers of the others.
                    if piece.replace("(?:", "").replace("\\(", "").contains('(') {
                        return None;
                    }
                    let _ = write!(text, "(?:{piece})");
                } else {
                    escape(&piece, &mut text);
                }
            }
            ParsePart::ParseColumn(of) => {
                let ty = of.r#type().and_then(|t| t.name());
                let ty = ty.map_or(Type::Str, |t| named(t.text()));
                text.push_str(match ty {
                    Type::Str if last => "(.*)",
                    Type::Str => "(.*?)",
                    Type::Int | Type::Long => r"\s*([-+]?[0-9]+)",
                    Type::Real => r"\s*([-+]?[0-9]+(?:\.[0-9]+)?)",
                    Type::Bool => r"\s*([Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[01])",
                    Type::Time => r"\s*([-0-9T:./ Z+]+?)",
                    Type::Guid => r"\s*([-0-9A-Fa-f]{32,36})",
                    Type::Span | Type::Dyn | Type::Unknown => return None,
                });
                columns.push((name_of(&of.name()?), ty));
            }
        }
        skips = false;
    }
    if !skips {
        text.push('$');
    }
    Some(Written {
        text,
        case: if flags.contains('i') {
            Case::Simple
        } else {
            Case::Exact
        },
        columns,
    })
}

fn escape(of: &str, out: &mut String) {
    for c in of.chars() {
        if c.is_ascii_punctuation() && c != '_' {
            out.push('\\');
        }
        out.push(c);
    }
}

/// Whether the pattern matches a text.
pub(super) fn matches(of: &Written, text: Term) -> Predicate {
    Predicate::test(
        text,
        Op::Regex(Choice::of(of.case), Dialect::Re2, "", Span::Part),
        vec![Term::text(&of.text)],
        Truth::False,
    )
}

/// What one group takes, `""` where nothing matches.
pub(super) fn group(of: &Written, n: i64, text: Term) -> Term {
    super::scalar::captured_by(&of.text, of.case, &int(n), text)
}

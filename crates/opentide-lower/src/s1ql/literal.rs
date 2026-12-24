//! What the query writes as it is: strings, numbers, booleans, null.
//!
//! Verus: out of scope (rule 4): driven from `rowan` tokens

use opentide_s1ql::{SyntaxKind, SyntaxToken, ast};

use crate::form::Constant;

/// A literal's value.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum Lit {
    Text(String),
    Int(i64),
    Real(f64),
    Bool(bool),
    Null,
}

impl Lit {
    pub fn constant(self) -> Constant {
        match self {
            Self::Text(text) => Constant::Text(text),
            Self::Int(n) => Constant::Int(n),
            Self::Real(x) => Constant::Real(x),
            Self::Bool(b) => Constant::Bool(b),
            Self::Null => Constant::Missing,
        }
    }
}

/// A literal, with its sign. `None` for a number a module cannot hold.
pub(super) fn literal(of: &ast::Literal) -> Option<Lit> {
    let token = of.value()?;
    let negative = of.sign().is_some();
    Some(match token.kind() {
        SyntaxKind::STRING | SyntaxKind::RAW_STRING | SyntaxKind::TRIPLE_STRING => {
            Lit::Text(unquote(&token)?)
        }
        SyntaxKind::NUMBER => {
            let digits: String = token.text().chars().filter(|c| *c != '_').collect();
            let digits = if negative {
                format!("-{digits}")
            } else {
                digits
            };
            number(&digits)?
        }
        SyntaxKind::TRUE_KW => Lit::Bool(true),
        SyntaxKind::FALSE_KW => Lit::Bool(false),
        SyntaxKind::NULL_KW => Lit::Null,
        _ => return None,
    })
}

/// The number a text writes: an optional sign, digits with an optional point,
/// and an optional exponent, and nothing else.
pub(super) fn number(text: &str) -> Option<Lit> {
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    if !digits.starts_with(|c: char| c.is_ascii_digit())
        || !digits
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'))
    {
        return None;
    }
    if let Ok(n) = text.parse::<i64>() {
        return Some(Lit::Int(n));
    }
    let real = text.parse::<f64>().ok()?;
    real.is_finite().then_some(Lit::Real(real))
}

/// The text a string token holds. In a plain string `\\`, `\'` and `\"` are the
/// character and a backslash before anything else is dropped; a raw and a
/// triple-quoted string are as written.
pub(super) fn unquote(token: &SyntaxToken) -> Option<String> {
    let text = token.text();
    let (open, close) = match token.kind() {
        SyntaxKind::STRING => (1, 1),
        SyntaxKind::RAW_STRING | SyntaxKind::REGEX_STRING => (2, 1),
        SyntaxKind::TRIPLE_STRING => (3, 3),
        _ => return None,
    };
    let inner = text.get(open..text.len().checked_sub(close)?)?;
    Some(if token.kind() == SyntaxKind::STRING {
        unescape(inner)
    } else {
        inner.to_owned()
    })
}

/// A backslash stands for the character after it.
pub(super) fn unescape(of: &str) -> String {
    let mut out = String::with_capacity(of.len());
    let mut chars = of.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            out.extend(chars.next());
        } else {
            out.push(c);
        }
    }
    out
}

/// The literals of a parenthesised list.
pub(super) fn listed(of: &ast::List) -> Vec<ast::Literal> {
    of.literals().collect()
}

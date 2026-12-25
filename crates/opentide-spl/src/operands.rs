//! What Splunk refuses in a number or a name of an expression, which the lexer and the grammar
//! take as one operand (#5291): a number that is none (`1.2.3`, `1e`, `1e309`), a point and a
//! join right after a number (`5.b`), and a name with a `:` or with a number after a point that
//! is none (`a:b`, `b.5.c`). Measured on Splunk 10.6.1.
//!
//! Only where Splunk reads an expression: `eval`, `where`, `head`, the calls of `fieldformat`,
//! and `eval(...)` in an aggregate and in `transaction`. In the arguments of any other call
//! (`stats sum(abs(1.2.3))`, `rename count(a:b) as c`) and in what `eval` sets, Splunk reads names.
//!
//! Verus: pending #5394

use opentide_core::{Diagnostic, LineIndex, codes};
use rowan::{NodeOrToken, TextRange, TextSize};

use crate::check::{quoted, shown};
use crate::lexer::number_end;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};

/// How the calls and operands inside a node are read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    /// As names: nothing here is reported.
    Names,
    /// As an expression.
    Expression,
    /// An aggregate, or `transaction`: what `eval(...)` holds is an expression.
    Eval,
    /// `fieldformat`: what a call holds is an expression.
    Calls,
}

/// Reports the operands of `nodes`, a tree's nodes in preorder, that Splunk refuses. One pass.
// unproved(pending #5394)
pub(crate) fn collect(
    source: &str,
    nodes: &[SyntaxNode],
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    // How each node around the current one is read, the innermost last, with where it ends.
    let mut around: Vec<(TextSize, Reading)> = Vec::new();
    for node in nodes {
        let range = node.text_range();
        while around.pop_if(|(end, _)| *end <= range.start()).is_some() {}
        let outer = around
            .last()
            .map_or(Reading::Names, |&(_, reading)| reading);
        if let Some(reading) = reading_of(node, outer) {
            around.push((range.end(), reading));
        }
        if around
            .last()
            .map_or(Reading::Names, |&(_, reading)| reading)
            != Reading::Expression
        {
            continue;
        }
        let found = match node.kind() {
            K::NUMBER if !is_count(node) => number(node),
            K::IDENTIFIER if !is_set(node) => name(source, node),
            _ => None,
        };
        if let Some((message, range)) = found {
            out.push(Diagnostic::error(
                codes::SPL_PARSE_ERROR,
                message,
                lines.range(shown(range)),
            ));
        }
    }
}

/// How what `node` holds is read, where it is not as around it (`outer`).
// unproved(pending #5394)
fn reading_of(node: &SyntaxNode, outer: Reading) -> Option<Reading> {
    match node.kind() {
        K::WHERE_COMMAND | K::EVAL_COMMAND | K::HEAD_COMMAND => Some(Reading::Expression),
        K::SUBSEARCH => Some(Reading::Names),
        K::AGGREGATE_ITEM => Some(Reading::Eval),
        K::CATALOG_COMMAND => {
            let name = node
                .children()
                .find(|n| n.kind() == K::CATALOG_COMMAND_NAME)?
                .text()
                .to_string();
            if name.eq_ignore_ascii_case("transaction") {
                Some(Reading::Eval)
            } else if name.eq_ignore_ascii_case("fieldformat") {
                Some(Reading::Calls)
            } else {
                None
            }
        }
        K::FUNCTION_CALL => match outer {
            Reading::Calls => Some(Reading::Expression),
            Reading::Eval => node
                .first_child()
                .is_some_and(|callee| callee.text().to_string().eq_ignore_ascii_case("eval"))
                .then_some(Reading::Expression),
            Reading::Names | Reading::Expression => None,
        },
        _ => None,
    }
}

/// Whether the number is `head`'s count, or an option's of it, which `crate::arguments` checks.
// unproved(pending #5394)
fn is_count(node: &SyntaxNode) -> bool {
    node.parent()
        .and_then(|p| match p.kind() {
            K::COMMAND_OPTION => p.parent(),
            _ => Some(p),
        })
        .is_some_and(|p| p.kind() == K::HEAD_COMMAND)
}

/// Whether the name is what an `eval` sets, which Splunk reads as a name whatever it holds.
// unproved(pending #5394)
fn is_set(node: &SyntaxNode) -> bool {
    node.prev_sibling().is_none() && node.parent().is_some_and(|p| p.kind() == K::ASSIGNMENT)
}

/// The text of the operand that a point right after `last` would join to it: `None` when no point
/// touches it, or when what follows the point is a macro, which may be anything.
// unproved(pending #5394)
fn joined_to(last: &SyntaxToken) -> Option<String> {
    let point = last.next_token().filter(|t| t.kind() == K::DOT)?;
    let next = std::iter::successors(point.next_token(), SyntaxToken::next_token)
        .find(|t| !matches!(t.kind(), K::WHITESPACE | K::COMMENT))?;
    let call = next.next_token().is_some_and(|t| t.kind() == K::L_PAREN);
    match next.kind() {
        K::MACRO_TOKEN => None,
        K::L_PAREN => Some("(...)".to_owned()),
        _ if call => Some(format!("{}(...)", quoted(next.text()))),
        _ => Some(quoted(next.text())),
    }
}

/// Whether `text` is a number that is finite: what Splunk takes of a number's form.
// unproved(library): std's parse of a float decides
fn is_finite(text: &str) -> bool {
    text.parse::<f64>().is_ok_and(f64::is_finite)
}

/// `text` is no number.
// unproved(no-promise): a message's wording
fn no_number(text: &str) -> String {
    let text = quoted(text);
    format!("`{text}` is no number: Splunk refuses the search (\"The number {text} is invalid\")")
}

/// How a `NUMBER` is written: its digits, and whether a point is before or after them.
struct Written {
    digits: String,
    leading: bool,
    trailing: bool,
    plain: bool,
    last: SyntaxToken,
}

// unproved(pending #5394)
fn written(node: &SyntaxNode) -> Option<Written> {
    let tokens: Vec<SyntaxToken> = node
        .children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .collect();
    let digits = tokens.iter().find(|t| t.kind() == K::NUMBER_TOKEN)?;
    let digits = digits.text().to_owned();
    let last = tokens.last()?.clone();
    Some(Written {
        leading: tokens.first()?.kind() == K::DOT,
        trailing: tokens.len() > 1 && last.kind() == K::DOT,
        plain: digits.bytes().all(|b| b.is_ascii_digit()),
        digits,
        last,
    })
}

/// Whether the digits and points make a number: `.5.5` and `1e5.` are none either, since a
/// number has one point, before the exponent.
// unproved(pending #5394)
fn is_formed(number: &Written) -> bool {
    number_end(&number.digits, 0) == (number.digits.len(), true)
        && !(number.leading && (number.digits.contains('.') || number.trailing))
        && (!number.trailing || number.plain)
}

/// Whether a `NUMBER` is one, so that an expression may take its type from it.
// unproved(pending #5394)
pub(crate) fn is_number(node: &SyntaxNode) -> bool {
    written(node).is_some_and(|n| is_formed(&n) && is_finite(&node.text().to_string()))
}

/// What is wrong with a number (`NUMBER`: its digits, with a point before or after them).
// unproved(pending #5394)
fn number(node: &SyntaxNode) -> Option<(String, TextRange)> {
    let number = written(node)?;
    let text = node.text().to_string();
    let range = node.text_range();
    if !is_formed(&number) {
        return Some((no_number(&text), range));
    }
    if !is_finite(&text) {
        let text = quoted(&text);
        let message = format!(
            "`{text}` is too large for a number: Splunk refuses the search (\"The number {text} is invalid\")"
        );
        return Some((message, range));
    }
    let next = joined_to(&number.last)?;
    let digits = &number.digits;
    let message = if number.plain && !number.leading && !number.trailing {
        format!(
            "Splunk reads `{digits}.` as a number and refuses `{next}` right after it: write `{digits} . {next}` to join them"
        )
    } else {
        format!(
            "{}; write `{} . {next}` to join them",
            no_number(&format!("{text}.")),
            quoted(&text)
        )
    };
    Some((message, range))
}

/// What is wrong with a name (`IDENTIFIER`) that a `:` or a number after a point is part of.
// unproved(pending #5394)
fn name(source: &str, node: &SyntaxNode) -> Option<(String, TextRange)> {
    let token = node.first_token().filter(|t| t.kind() == K::IDENT)?;
    let text = token.text();
    let range = token.text_range();
    let written = quoted(text);
    if text.contains(':') {
        let message = format!(
            "`{written}`: a `:` is no part of a name in an expression, and Splunk refuses the search; write `'{written}'` for the field, or `\"{written}\"` for the text"
        );
        return Some((message, range));
    }
    // After a point that a digit follows, Splunk reads a number, which must end the name.
    let point = text
        .as_bytes()
        .windows(2)
        .position(|w| w[0] == b'.' && w[1].is_ascii_digit())?;
    let start = usize::from(range.start());
    let at = start + point + 1;
    let end = usize::from(range.end());
    let (read, formed) = number_end(source, at);
    let number = source.get(at..read).unwrap_or_default();
    let field = format!("write `'{written}'` for the field");
    if !formed || !is_finite(number) {
        let message = format!("`{written}`: {}; {field}", no_number(number));
        return Some((message, range));
    }
    let plain = number.bytes().all(|b| b.is_ascii_digit());
    // What the name goes on with, or a point after it joins: an operand, since Splunk takes an
    // operator there (`a.5.*2`).
    let joins = joined_to(&token).is_some_and(|next| {
        next.starts_with(['(', '"', '\'', '$']) || next.starts_with(char::is_alphanumeric)
    });
    let goes_on = read < end || read == end && joins;
    goes_on.then(|| {
        let point = if plain { "." } else { "" };
        let message = format!(
            "`{written}`: Splunk reads `{}{point}` after the point as a number and refuses what follows it; {field}",
            quoted(number)
        );
        (message, range)
    })
}

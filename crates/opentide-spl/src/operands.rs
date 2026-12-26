//! What Splunk refuses in a number or a name of an expression, which the lexer and the grammar
//! take as one operand (#5291): a number that is none (`1.2.3`, `1e`, `1e309`), a point and a
//! join right after a number (`5.b`), and a name with a `:` or with a number after a point that
//! is none (`a:b`, `b.5.c`). Measured on Splunk 10.6.1.
//!
//! Only where Splunk reads an expression: `eval`, `where`, `head`, the calls of `fieldformat`,
//! and `eval(...)` in an aggregate and in `transaction`. In the arguments of any other call
//! (`stats sum(abs(1.2.3))`, `rename count(a:b) as c`) and in what `eval` sets, Splunk reads names.
//!
//! The type check's walk passes every node here, so what a node holds is read from its green tree
//! and from the source, which allocates nothing.
//!
//! Verus: pending #5394

use opentide_core::{Diagnostic, LineIndex, codes};
use rowan::{GreenNodeData, TextRange, TextSize};

use crate::check::{quoted, shown};
use crate::lexer::number_end;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};

/// Whether Splunk reads `node` as part of an expression: inside `eval`, `where` or `head`, a call
/// of `fieldformat`, or `eval(...)` of an aggregate or of `transaction`, and in no subsearch
/// inside those.
// unproved(pending #5394)
fn in_expression(source: &str, node: &SyntaxNode) -> bool {
    // Whether a call, and a call of `eval`, is between `node` and the ancestor at hand.
    let (mut in_call, mut in_eval) = (false, false);
    for around in node.ancestors() {
        match around.kind() {
            K::WHERE_COMMAND | K::EVAL_COMMAND | K::HEAD_COMMAND => return true,
            K::SUBSEARCH => return false,
            K::AGGREGATE_ITEM => return in_eval,
            K::FUNCTION_CALL => {
                in_call = true;
                in_eval |= is_eval(written_at(source, around.text_range()));
            }
            K::CATALOG_COMMAND => {
                let Some(name) = around
                    .children()
                    .find(|n| n.kind() == K::CATALOG_COMMAND_NAME)
                else {
                    return false;
                };
                let name = written_at(source, name.text_range());
                return name.eq_ignore_ascii_case("transaction") && in_eval
                    || name.eq_ignore_ascii_case("fieldformat") && in_call;
            }
            _ => {}
        }
    }
    false
}

/// The source's text at `range`, which is a node's: the tree holds every byte of it.
fn written_at(source: &str, range: TextRange) -> &str {
    source
        .get(usize::from(range.start())..usize::from(range.end()))
        .unwrap_or_default()
}

/// Whether a call's text is a call of `eval`, which an aggregate has in lower case alone: `EVAL(` is
/// a name to Splunk, and counts nothing.
// unproved(pending #5394)
fn is_eval(call: &str) -> bool {
    let word = call.get(..4);
    let after = call.as_bytes().get(4);
    word == Some("eval")
        // A blank, a comment or the parenthesis: `eval:x(` and `evaluate(` are other names.
        && after.is_some_and(|&b| b == b'(' || b == b'`' || b.is_ascii_whitespace())
}

/// The numbers and names that Splunk could refuse, gathered as another walk of the tree passes
/// them: few can be, and only of those is it asked where they are read.
pub(crate) struct Operands<'a, 'n> {
    source: &'a str,
    /// Where the last command or item that may hold an expression ends: only what is before it
    /// is looked at.
    until: TextSize,
    seen: Vec<&'n SyntaxNode>,
    /// Whether one of them is a number that is none, and so has no type.
    pub(crate) malformed: bool,
}

impl<'a, 'n> Operands<'a, 'n> {
    pub(crate) fn new(source: &'a str) -> Self {
        Self {
            source,
            until: TextSize::new(0),
            seen: Vec::new(),
            malformed: false,
        }
    }

    /// Takes a node of the tree, of the kind `kind` at `range`, the nodes in preorder.
    // unproved(pending #5394)
    #[inline]
    pub(crate) fn see(&mut self, node: &'n SyntaxNode, kind: K, range: TextRange) {
        let inside = range.end() <= self.until;
        let suspect = match kind {
            K::WHERE_COMMAND
            | K::EVAL_COMMAND
            | K::HEAD_COMMAND
            | K::AGGREGATE_ITEM
            | K::CATALOG_COMMAND => {
                self.until = self.until.max(range.end());
                false
            }
            // One that is none, or with a point right after it, which may join. Most are a few
            // digits and nothing else.
            K::NUMBER if inside => {
                let text = written_at(self.source, range);
                let digits = text.len() < 300 && text.bytes().all(|b| b.is_ascii_digit());
                let broken = !digits && !is_number(node);
                self.malformed |= broken;
                broken || self.source.as_bytes().get(usize::from(range.end())) == Some(&b'.')
            }
            K::IDENTIFIER if inside => holds_a_suspect(written_at(self.source, range)),
            _ => false,
        };
        if suspect {
            self.seen.push(node);
        }
    }

    /// Reports those of the nodes seen that Splunk refuses.
    // unproved(pending #5394)
    pub(crate) fn report(self, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
        for node in self.seen {
            let found = match node.kind() {
                K::NUMBER if !is_count(node) => in_expression(self.source, node)
                    .then(|| number(self.source, node))
                    .flatten(),
                K::IDENTIFIER if !is_set(node) => in_expression(self.source, node)
                    .then(|| name(self.source, node))
                    .flatten(),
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
}

/// Whether a name holds a `:` or a point with a digit after it.
// unproved(pending #5394)
fn holds_a_suspect(name: &str) -> bool {
    // One pass over a name with neither, as most are.
    let bytes = name.as_bytes();
    bytes
        .iter()
        .position(|&b| b == b':' || b == b'.')
        .is_some_and(|first| {
            let rest = bytes.get(first..).unwrap_or_default();
            rest.contains(&b':')
                || rest
                    .windows(2)
                    .any(|w| w[0] == b'.' && w[1].is_ascii_digit())
        })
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
    node.parent().is_some_and(|p| {
        p.kind() == K::ASSIGNMENT && p.text_range().start() == node.text_range().start()
    })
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
        // Splunk refuses this name after the join too, but in quotes.
        K::IDENT if holds_a_suspect(next.text()) => Some(in_quotes(next.text())),
        _ => Some(quoted(next.text())),
    }
}

/// How to write the field `name` in an expression: whole, since it is there to be copied, unless it is
/// longer than any field's.
// unproved(no-promise): a message's wording
fn in_quotes(name: &str) -> String {
    if name.len() <= 200 {
        format!("'{name}'")
    } else {
        format!("'{}'", quoted(name))
    }
}

/// `text` is no number.
// unproved(no-promise): a message's wording
fn no_number(text: &str) -> String {
    let text = quoted(text);
    format!("`{text}` is no number: Splunk refuses the search (\"The number {text} is invalid\")")
}

/// How a `NUMBER` is written: its digits, and whether a point is before or after them.
struct Written<'a> {
    digits: &'a str,
    leading: bool,
    trailing: bool,
    plain: bool,
}

// unproved(pending #5394)
fn written(node: &GreenNodeData) -> Option<Written<'_>> {
    let (mut digits, mut leading, mut trailing) = (None, false, false);
    for token in node.children().filter_map(|c| c.into_token()) {
        if token.kind() == K::NUMBER_TOKEN.raw() {
            digits = Some(token.text());
        } else if token.kind() == K::DOT.raw() {
            leading |= digits.is_none();
            trailing |= digits.is_some();
        }
    }
    let digits = digits?;
    Some(Written {
        digits,
        leading,
        trailing,
        plain: digits.bytes().all(|b| b.is_ascii_digit()),
    })
}

/// Whether the digits and points make a number: `.5.5` and `1e5.` are none either, since a
/// number has one point, before the exponent.
// unproved(pending #5394)
fn is_formed(number: &Written<'_>) -> bool {
    number_end(number.digits, 0) == (number.digits.len(), true)
        && !(number.leading && (number.digits.contains('.') || number.trailing))
        && (!number.trailing || number.plain)
}

/// Whether a number's value is finite: what Splunk takes of a number's form. Without an
/// exponent, fewer than 300 bytes cannot pass the largest.
// unproved(pending #5394)
fn is_finite(number: &Written<'_>) -> bool {
    let exponent = number.digits.bytes().any(|b| matches!(b, b'e' | b'E'));
    if !exponent && number.digits.len() < 300 {
        return true;
    }
    let value = if number.leading {
        format!(".{}", number.digits).parse::<f64>()
    } else {
        number.digits.parse::<f64>()
    };
    value.is_ok_and(f64::is_finite)
}

/// Whether a `NUMBER` is one, so that an expression may take its type from it.
// unproved(pending #5394)
pub(crate) fn is_number(node: &SyntaxNode) -> bool {
    written(node.green()).is_some_and(|n| is_formed(&n) && is_finite(&n))
}

/// What is wrong with a number (`NUMBER`: its digits, with a point before or after them).
// unproved(pending #5394)
fn number(source: &str, node: &SyntaxNode) -> Option<(String, TextRange)> {
    let green = node.green();
    let number = written(green)?;
    let range = node.text_range();
    let text = written_at(source, range);
    if !is_formed(&number) {
        return Some((no_number(text), range));
    }
    if !is_finite(&number) {
        let text = quoted(text);
        let message = format!(
            "`{text}` is too large for a number: Splunk refuses the search (\"The number {text} is invalid\")"
        );
        return Some((message, range));
    }
    // Only a point right after it can join something to it.
    if source.as_bytes().get(usize::from(range.end())) != Some(&b'.') {
        return None;
    }
    let next = joined_to(&node.last_token()?)?;
    let digits = number.digits;
    let message = if number.plain && !number.leading && !number.trailing {
        format!(
            "Splunk reads `{digits}.` as a number and refuses `{next}` right after it: write `{digits} . {next}` to join them"
        )
    } else {
        format!(
            "{}; write `{} . {next}` to join them",
            no_number(&format!("{text}.")),
            quoted(text)
        )
    };
    Some((message, range))
}

/// What is wrong with a name (`IDENTIFIER`) that a `:` or a number after a point is part of.
// unproved(pending #5394)
fn name(source: &str, node: &SyntaxNode) -> Option<(String, TextRange)> {
    let green = node.green();
    let token = green.children().next()?.into_token()?;
    if token.kind() != K::IDENT.raw() {
        return None;
    }
    let text = token.text();
    let range = TextRange::at(node.text_range().start(), TextSize::of(text));
    if text.contains(':') {
        let written = quoted(text);
        let message = format!(
            "`{written}`: a `:` is no part of a name in an expression, and Splunk refuses the search; write `{}` for the field, or `\"{written}\"` for the text",
            in_quotes(text)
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
    let field = || format!("write `{}` for the field", in_quotes(text));
    if !formed || !number.parse::<f64>().is_ok_and(f64::is_finite) {
        let message = format!("`{}`: {}; {}", quoted(text), no_number(number), field());
        return Some((message, range));
    }
    let plain = number.bytes().all(|b| b.is_ascii_digit());
    // What the name goes on with, or a point after it joins: an operand, since Splunk takes an
    // operator there (`a.5.*2`).
    let joins = || {
        source.as_bytes().get(end) == Some(&b'.')
            && node
                .first_token()
                .and_then(|t| joined_to(&t))
                .is_some_and(|next| {
                    next.starts_with(['(', '"', '\'', '$'])
                        || next.starts_with(char::is_alphanumeric)
                })
    };
    let goes_on = read < end || read == end && joins();
    goes_on.then(|| {
        let point = if plain { "." } else { "" };
        let message = format!(
            "`{}`: Splunk reads `{}{point}` after the point as a number and refuses what follows it; {}",
            quoted(text),
            quoted(number),
            field()
        );
        (message, range)
    })
}

//! libsinsp's AST read off the tree, through its typed AST (`falco.ungram`):
//! one parse of a condition serves its highlighting and its checks (#1612,
//! ADR 0014 §5a).
//!
//! [`lower`] gives what [`crate::parser::parse`] gives for the same text,
//! spans and values included, or `None`. `None` is never wrong: the caller
//! then runs the parser, which reports libsinsp's syntax errors. It is `None`
//! when the tree has an error, and wherever libsinsp lexes the text otherwise
//! than the tree:
//!
//! - a backspace, vertical tab or form feed (libsinsp's blanks and its POSIX
//!   spaces are not the tree's whitespace);
//! - a word operator or a modifier with no blank after it, a modifier with
//!   no blank before it, a modifier libsinsp does not know, or one before a
//!   name that starts with `and`, `or` or `not`;
//! - a field argument with blanks inside its brackets, or longer than
//!   libsinsp lexes it;
//! - `or(` before an `and`, which libsinsp's `or` loop does not read;
//! - a number operator's value that is not one number;
//! - a quoted string libsinsp refuses to unescape;
//! - a tuning's fragment, and nesting past [`MAX_NESTING`].
//!
//! Each step stands for the function of `parser.rs` it names and moves the
//! same cursor; a token that is not where the cursor is ends the lowering.
//! `tests/lowering.rs` holds the result to the parser's.

use crate::ast;
use crate::cst::{Parsed, is_number};
use crate::parser::{Expr, MODIFIERS, Span, unescape_str};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;

type Element = NodeOrToken<SyntaxNode, SyntaxToken>;

/// Parentheses and transformers nested deeper than this are left to the
/// parser. libsinsp stops at 100 frames of its descent, five a level of
/// parentheses and two a transformer: twelve levels stay far below it.
const MAX_NESTING: u32 = 12;

const NUM_OPS: [&str; 4] = ["<=", "<", ">=", ">"];

/// libsinsp's AST of `text`, read off its tree `parsed`; `None` where the
/// parser must decide (see the module).
pub(crate) fn lower(parsed: &Parsed, text: &str) -> Option<Expr> {
    if text.bytes().any(|b| matches!(b, 8 | 11 | 12)) {
        return None;
    }
    read(parsed, text)
}

/// [`lower`] without its control-byte guard.
fn read(parsed: &Parsed, text: &str) -> Option<Expr> {
    let (root, parse) = parsed;
    if !parse.errors.is_empty() {
        return None;
    }
    let file = ast::SourceFile::cast(root.clone())?;
    if file.append_fragment().is_some() {
        return None;
    }
    let mut lower = Lower {
        text,
        pos: 0,
        nesting: 0,
    };
    let expr = lower.or(&file.expr()?)?;
    (lower.pos == text.len()).then_some(expr)
}

/// The children of `node` in order, whitespace left out: where the grammar
/// interleaves tokens and nodes (a transformer's arguments, a list's items).
fn kids(node: &SyntaxNode) -> impl Iterator<Item = Element> {
    node.children_with_tokens()
        .filter(|e| e.kind() != K::Whitespace)
}

/// The token before `node`, whitespace left out: the keyword of a chain.
fn keyword_before(node: &SyntaxNode) -> Option<SyntaxToken> {
    let mut at = node.prev_sibling_or_token();
    while let Some(e) = at {
        match e {
            NodeOrToken::Token(t) if t.kind() == K::Whitespace => at = t.prev_sibling_or_token(),
            NodeOrToken::Token(t) => return Some(t),
            NodeOrToken::Node(_) => return None,
        }
    }
    None
}

/// libsinsp's cursor over the text.
struct Lower<'a> {
    text: &'a str,
    pos: usize,
    nesting: u32,
}

impl Lower<'_> {
    /// `lex_blank`: whether it moved.
    fn blank(&mut self) -> bool {
        let from = self.pos;
        let bytes = self.text.as_bytes();
        while bytes
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
        {
            self.pos += 1;
        }
        self.pos > from
    }

    fn byte(&self) -> u8 {
        self.text.as_bytes().get(self.pos).copied().unwrap_or(0)
    }

    fn span(&self, start: usize) -> Span {
        Span {
            start,
            end: self.pos,
        }
    }

    /// Steps over what spans `range`, which must start at the cursor.
    fn over(&mut self, range: rowan::TextRange) -> Option<()> {
        (usize::from(range.start()) == self.pos).then(|| self.pos = usize::from(range.end()))
    }

    fn token(&mut self, t: Option<SyntaxToken>) -> Option<SyntaxToken> {
        let t = t?;
        self.over(t.text_range())?;
        Some(t)
    }

    fn node(&mut self, n: &impl AstNode<Language = crate::Lang>) -> Option<()> {
        self.over(n.syntax().text_range())
    }

    fn nest(&mut self) -> Option<()> {
        self.nesting += 1;
        (self.nesting <= MAX_NESTING).then_some(())
    }

    /// `parse_or`.
    fn or(&mut self, e: &ast::Expr) -> Option<Expr> {
        let operands = match e {
            ast::Expr::OrExpression(or) => or
                .or_operands()
                .filter_map(|o| ast::Expr::cast(o.syntax().clone()))
                .collect(),
            e => vec![e.clone()],
        };
        self.chain(&operands, K::OrKw, Self::and, Expr::Or)
    }

    /// `parse_and`.
    fn and(&mut self, e: &ast::Expr) -> Option<Expr> {
        let operands = match e {
            ast::Expr::AndExpression(and) => and
                .and_operands()
                .filter_map(|o| ast::Expr::cast(o.syntax().clone()))
                .collect(),
            e => vec![e.clone()],
        };
        self.chain(&operands, K::AndKw, Self::not, Expr::And)
    }

    /// `parse_or` and `parse_and`: operands joined by `kw` (a blank or `(`
    /// after it), a blank after each.
    fn chain(
        &mut self,
        operands: &[ast::Expr],
        kw: K,
        operand: fn(&mut Self, &ast::Expr) -> Option<Expr>,
        make: fn(Vec<Expr>, Span) -> Expr,
    ) -> Option<Expr> {
        let start = self.pos;
        self.blank();
        let mut children = Vec::new();
        for (i, e) in operands.iter().enumerate() {
            if i > 0 {
                self.token(keyword_before(e.syntax()).filter(|t| t.kind() == kw))?;
                // After `or(` libsinsp reads the parentheses alone
                // (`parse_embedded_remainder`): what follows them is not
                // part of the operand.
                if !self.blank()
                    && (self.byte() != b'(' || !matches!(e, ast::Expr::ParenthesizedExpression(_)))
                {
                    return None;
                }
            }
            children.push(operand(self, e)?);
            self.blank();
        }
        if children.len() > 1 {
            Some(make(children, self.span(start)))
        } else {
            children.pop()
        }
    }

    /// `parse_not`: `not` and a blank, or `not(`, any number of times.
    fn not(&mut self, e: &ast::Expr) -> Option<Expr> {
        self.blank();
        let start = self.pos;
        let ast::Expr::NotExpression(not) = e else {
            return self.check(e);
        };
        let check = not.check()?;
        let mut negated = false;
        for t in not
            .syntax()
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token)
        {
            if t.kind() == K::NotKw {
                self.token(Some(t))?;
                negated = !negated;
                if !self.blank() && self.byte() != b'(' {
                    return None;
                }
            }
        }
        let child = self.check(&ast::Expr::cast(check.syntax().clone())?)?;
        Some(if negated {
            Expr::Not(Box::new(child), self.span(start))
        } else {
            child
        })
    }

    /// `parse_check`.
    fn check(&mut self, e: &ast::Expr) -> Option<Expr> {
        self.blank();
        let start = self.pos;
        match e {
            ast::Expr::ParenthesizedExpression(group) => {
                self.nest()?;
                self.token(group.l_paren_token())?;
                // `parse_embedded_remainder`.
                self.blank();
                let inner = self.or(&group.expr()?)?;
                self.blank();
                self.token(group.r_paren_token())?;
                self.nesting -= 1;
                Some(inner)
            }
            ast::Expr::MacroReference(name) => {
                let name = self.token(name.identifier_token())?;
                Some(Expr::Identifier(name.text().to_owned(), self.span(start)))
            }
            ast::Expr::Comparison(comparison) => self.comparison(comparison, start),
            _ => None,
        }
    }

    /// `parse_condition`, after the field or transformer that starts at
    /// `start`.
    fn comparison(&mut self, c: &ast::Comparison, start: usize) -> Option<Expr> {
        let mut operands = c.operands();
        let left = match operands.next()? {
            ast::Operand::Field(f) => self.field(&f, start)?,
            ast::Operand::FieldTransformer(t) => self.transformer(&t, start)?,
            _ => return None,
        };
        let right = operands.next();
        if operands.next().is_some() {
            return None;
        }
        let operator = c.operator()?;
        let op = operator.syntax().text().to_string();
        self.blank();
        let op_start = self.pos;
        self.node(&operator)?;
        let (op, op_span, right) = match operator {
            ast::Operator::UnaryOperator(_) => {
                let op_span = self.span(op_start);
                return (right.is_none() && c.quoted_string_token().is_none()).then(|| {
                    Expr::Unary {
                        left: Box::new(left),
                        op,
                        op_span,
                        span: self.span(start),
                    }
                });
            }
            ast::Operator::ListOperator(_) => {
                let op_span = self.span(op_start);
                (op, op_span, self.list_value(&right?, true)?)
            }
            ast::Operator::ComparisonOperator(_) if NUM_OPS.contains(&op.as_str()) => {
                let op_span = self.span(op_start);
                (op, op_span, self.number(&right?)?)
            }
            ast::Operator::ComparisonOperator(_) => {
                // A word operator takes the blanks after it (`lex_operator_list`).
                let word = op.as_bytes().first().is_some_and(u8::is_ascii_alphabetic);
                if word && !self.blank() {
                    return None;
                }
                let op_span = self.span(op_start);
                let had_blank = word || self.blank();
                let saved = self.pos;
                if let Some(modifier) = c.operator_modifier() {
                    let text = modifier.syntax().text().to_string();
                    if !had_blank || !MODIFIERS.contains(&text.as_str()) {
                        return None;
                    }
                    self.node(&modifier)?;
                    if !self.blank() {
                        return None;
                    }
                    let list = right?;
                    // `bool_keyword_follows`.
                    if let ast::Operand::ListReference(name) = &list {
                        let name = name.syntax().text().to_string();
                        let keyword = ["and", "or", "not"].iter().any(|kw| {
                            name.strip_prefix(kw).is_some_and(|rest| {
                                !rest.starts_with(|c: char| c.is_ascii_alphanumeric())
                            })
                        });
                        if keyword {
                            return None;
                        }
                    }
                    let op_span = Span {
                        start: op_start,
                        end: saved + text.len(),
                    };
                    (
                        format!("{op} {text}"),
                        op_span,
                        self.list_value(&list, false)?,
                    )
                } else {
                    self.pos = saved;
                    let value = match (right, c.quoted_string_token()) {
                        (Some(operand), None) => self.string_value(&operand)?,
                        (None, Some(quoted)) => {
                            self.blank();
                            self.quoted(&quoted)?
                        }
                        _ => return None,
                    };
                    (op, op_span, value)
                }
            }
        };
        Some(Expr::Binary {
            left: Box::new(left),
            op,
            op_span,
            right: Box::new(right),
            span: self.span(start),
        })
    }

    /// `parse_field_remainder`: a field that starts at `start`.
    fn field(&mut self, f: &ast::Field, start: usize) -> Option<Expr> {
        let name = self.token(f.field_name_token())?;
        let name_span = self.span(start);
        let arg = match f.field_argument() {
            Some(a) => Some(self.field_argument(&a)?),
            None => None,
        };
        Some(Expr::Field {
            name: name.text().to_owned(),
            arg,
            span: self.span(start),
            name_span,
        })
    }

    /// `parse_optional_field_arg`: nothing between its brackets but the
    /// argument.
    fn field_argument(&mut self, a: &ast::FieldArgument) -> Option<String> {
        if a.syntax()
            .children_with_tokens()
            .any(|e| e.kind() == K::Whitespace)
        {
            return None;
        }
        self.token(a.l_brack_token())?;
        let arg = match (a.quoted_string_token(), a.argument_value()) {
            (Some(quoted), None) => {
                self.token(Some(quoted.clone()))?;
                unescaped(&quoted)?
            }
            (None, Some(value)) => {
                let text = value.syntax().text().to_string();
                (field_arg_len(self.text.as_bytes().get(self.pos..)?) == text.len())
                    .then_some(())?;
                self.node(&value)?;
                text
            }
            _ => return None,
        };
        self.token(a.r_brack_token())?;
        Some(arg)
    }

    /// `parse_field_or_transformer_remainder`, for a transformer that
    /// starts at `start`.
    fn transformer(&mut self, t: &ast::FieldTransformer, start: usize) -> Option<Expr> {
        self.nest()?;
        let name = self.token(t.transformer_name_token())?;
        let name = name.text().strip_suffix('(')?.to_owned();
        let mut values = Vec::new();
        // The arguments, their commas and the `)`, in order.
        for e in kids(t.syntax()).skip(1) {
            self.blank();
            let at = self.pos;
            match e {
                NodeOrToken::Token(t) if t.kind() == K::Comma => self.token(Some(t)).map(drop)?,
                NodeOrToken::Token(t) if t.kind() == K::RParen => {
                    self.token(Some(t))?;
                    break;
                }
                NodeOrToken::Token(t) => values.push(self.constant(&t)?),
                NodeOrToken::Node(n) => values.push(match ast::TransformerArgument::cast(n)? {
                    ast::TransformerArgument::Field(f) => self.field(&f, at)?,
                    ast::TransformerArgument::FieldTransformer(t) => self.transformer(&t, at)?,
                    ast::TransformerArgument::TransformerList(l) => self.transformer_list(&l)?,
                }),
            }
        }
        let arg = match t.field_argument() {
            Some(a) => Some(self.field_argument(&a)?),
            None => None,
        };
        self.nesting -= 1;
        Some(Expr::Transformer {
            name,
            values,
            arg,
            span: self.span(start),
        })
    }

    /// `val(`, from `try_parse_transformer_or_val`, at `start`.
    fn value_transformer(&mut self, v: &ast::ValueTransformer, start: usize) -> Option<Expr> {
        let name = self.token(v.transformer_name_token())?;
        let name = name.text().strip_suffix('(')?.to_owned();
        self.blank();
        let at = self.pos;
        let field = self.field(&v.field()?, at)?;
        self.blank();
        self.token(v.r_paren_token())?;
        let arg = match v.field_argument() {
            Some(a) => Some(self.field_argument(&a)?),
            None => None,
        };
        Some(Expr::Transformer {
            name,
            values: vec![field],
            arg,
            span: self.span(start),
        })
    }

    /// `parse_transformer_list`, at its `(`.
    fn transformer_list(&mut self, l: &ast::TransformerList) -> Option<Expr> {
        self.nest()?;
        let start = self.pos;
        let mut children = Vec::new();
        self.token(l.l_paren_token())?;
        for e in kids(l.syntax()).skip(1) {
            self.blank();
            let at = self.pos;
            match e {
                NodeOrToken::Token(t) if t.kind() == K::Comma => self.token(Some(t)).map(drop)?,
                NodeOrToken::Token(t) if t.kind() == K::RParen => {
                    self.token(Some(t))?;
                    self.nesting -= 1;
                    return Some(Expr::TransformerList(children, self.span(start)));
                }
                NodeOrToken::Token(t) => children.push(self.constant(&t)?),
                NodeOrToken::Node(n) => children.push(match ast::ListArgument::cast(n)? {
                    ast::ListArgument::Field(f) => self.field(&f, at)?,
                    ast::ListArgument::FieldTransformer(t) => self.transformer(&t, at)?,
                }),
            }
        }
        None
    }

    /// A transformer's quoted string or number, at the cursor.
    fn constant(&mut self, t: &SyntaxToken) -> Option<Expr> {
        match t.kind() {
            K::QuotedString => self.quoted(t),
            K::Number if is_number(t.text().as_bytes()) => {
                let start = self.pos;
                self.token(Some(t.clone()))?;
                Some(Expr::Value(t.text().to_owned(), self.span(start)))
            }
            _ => None,
        }
    }

    /// `parse_num_value_or_transformer`.
    fn number(&mut self, operand: &ast::Operand) -> Option<Expr> {
        self.blank();
        let start = self.pos;
        match operand {
            ast::Operand::BareString(b) => {
                let text = b.syntax().text().to_string();
                is_number(text.as_bytes()).then_some(())?;
                self.node(b)?;
                Some(Expr::Value(text, self.span(start)))
            }
            operand => self.value_transformers(operand, start),
        }
    }

    /// A transformer or `val(` on the right of an operator, at `start`.
    fn value_transformers(&mut self, operand: &ast::Operand, start: usize) -> Option<Expr> {
        match operand {
            ast::Operand::FieldTransformer(t) => self.transformer(t, start),
            ast::Operand::ValueTransformer(v) => self.value_transformer(v, start),
            _ => None,
        }
    }

    /// `parse_str_value_or_transformer`: a bare string or a transformer.
    fn string_value(&mut self, operand: &ast::Operand) -> Option<Expr> {
        self.blank();
        let start = self.pos;
        match operand {
            ast::Operand::BareString(b) => self.bare(b),
            operand => self.value_transformers(operand, start),
        }
    }

    /// `lex_quoted_str`, at the cursor.
    fn quoted(&mut self, t: &SyntaxToken) -> Option<Expr> {
        let start = self.pos;
        let value = unescaped(t)?;
        self.token(Some(t.clone()))?;
        Some(Expr::Value(value, self.span(start)))
    }

    /// `lex_bare_str`, at the cursor.
    fn bare(&mut self, b: &ast::BareString) -> Option<Expr> {
        let start = self.pos;
        let text = b.syntax().text().to_string();
        (bare_len(self.text.as_bytes().get(start..)?) == text.len()).then_some(())?;
        self.node(b)?;
        Some(Expr::Value(text, self.span(start)))
    }

    /// `parse_list_value_or_transformer` (`transformers`) or
    /// `parse_list_value`.
    fn list_value(&mut self, operand: &ast::Operand, transformers: bool) -> Option<Expr> {
        self.blank();
        let start = self.pos;
        match operand {
            ast::Operand::ValueList(list) => self.value_list(list),
            ast::Operand::ListReference(name) => {
                let name = self.token(name.identifier_token())?;
                Some(Expr::Value(name.text().to_owned(), self.span(start)))
            }
            operand if transformers => self.value_transformers(operand, start),
            _ => None,
        }
    }

    /// `try_parse_list_expr`, at its `(`.
    fn value_list(&mut self, list: &ast::ValueList) -> Option<Expr> {
        let start = self.pos;
        let mut values = Vec::new();
        self.token(list.l_paren_token())?;
        for e in kids(list.syntax()).skip(1) {
            self.blank();
            let item = match e {
                NodeOrToken::Token(t) if t.kind() == K::Comma => {
                    self.token(Some(t))?;
                    continue;
                }
                NodeOrToken::Token(t) if t.kind() == K::RParen => {
                    self.token(Some(t))?;
                    return Some(Expr::List(values, self.span(start)));
                }
                NodeOrToken::Token(t) if t.kind() == K::QuotedString => self.quoted(&t)?,
                NodeOrToken::Node(n) => self.bare(&ast::BareString::cast(n)?)?,
                NodeOrToken::Token(_) => return None,
            };
            if let Expr::Value(v, s) = item {
                values.push((v, s));
            }
        }
        None
    }
}

/// A quoted string's value, as libsinsp's `last()` reads it; `None` where
/// it refuses the escapes.
fn unescaped(t: &SyntaxToken) -> Option<String> {
    let bytes = unescape_str(t.text().as_bytes()).ok()?;
    Some(String::from_utf8_lossy(&bytes).into_owned())
}

/// `lex_bare_str`'s length: `[^()\"'[:space:]=,]+`.
fn bare_len(rest: &[u8]) -> usize {
    rest.iter()
        .take_while(|b| {
            !matches!(
                b,
                b'(' | b')' | b'"' | b'\'' | b'=' | b',' | b' ' | b'\t' | b'\n' | 11 | 12 | b'\r'
            )
        })
        .count()
}

/// `lex_field_arg_bare_str`'s length: `[^][\"'[:space:]]+`.
fn field_arg_len(rest: &[u8]) -> usize {
    rest.iter()
        .take_while(|b| {
            !matches!(
                b,
                b'[' | b']' | b'"' | b'\'' | b' ' | b'\t' | b'\n' | 11 | 12 | b'\r'
            )
        })
        .count()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A field argument is read only as far as libsinsp lexes it, even
    /// without [`lower`]'s control-byte guard: a vertical tab ends it there,
    /// not in the tree.
    #[test]
    fn a_field_argument_is_libsinsps_extent() {
        for text in ["evt.arg[a\x0bb] exists", "proc.aname[2\x0b] = x"] {
            assert_eq!(read(&crate::cst::parse(text), text), None, "{text:?}");
        }
        assert!(
            read(
                &crate::cst::parse("evt.arg[ab] exists"),
                "evt.arg[ab] exists"
            )
            .is_some()
        );
    }
}

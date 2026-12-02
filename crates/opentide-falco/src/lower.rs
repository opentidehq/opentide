//! libsinsp's AST read off the tree, through its typed AST (`falco.ungram`):
//! one parse of a condition serves its highlighting and its checks (#1612,
//! ADR 0014 §5a).
//!
//! [`lower`] gives what libsinsp's parser gives for the same text, spans and
//! values included: the AST, or the refusal the tree recorded (its message
//! and cursor, `cst::Refusal`). A tuning's fragment is read as libsinsp reads
//! it after the tuned rule's condition (`tuned_rule_condition and ...`), its
//! spans in that text.
//!
//! Each step stands for the function of libsinsp's `parser.cpp` it names and
//! moves the same cursor; a token that is not where the cursor is ends the
//! lowering. `tests/lowering.rs` holds the result to libsinsp's parser.

use crate::ast;
use crate::cst::{Parsed, is_number};
use crate::expr::{Expr, ParseError, Span, unescape_str};
use crate::loader::TUNED;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;

type Element = NodeOrToken<SyntaxNode, SyntaxToken>;

const NUM_OPS: [&str; 4] = ["<=", "<", ">=", ">"];

/// What libsinsp's parser makes of `text`: its AST, or its refusal. A text
/// that starts with `and` or `or` is a tuning's fragment (`cst::parse`).
pub(crate) fn parse(text: &str) -> Result<Expr, ParseError> {
    lower(&crate::cst::parse(text), text)
}

/// [`parse`], a fragment read as a condition of its own (a macro's, an
/// exception's), as libsinsp reads the text alone.
pub(crate) fn parse_plain(text: &str) -> Result<Expr, ParseError> {
    lower(&crate::cst::parse_plain(text), text)
}

/// libsinsp's AST of `text`, read off its tree `parsed`, or the refusal the
/// parse recorded. A tuning's fragment is the AST of `tuned_rule_condition
/// <text>`, its spans in that text.
pub(crate) fn lower(parsed: &Parsed, text: &str) -> Result<Expr, ParseError> {
    if let Some(refusal) = &parsed.2 {
        return Err(ParseError {
            message: refusal.message(text),
            offset: refusal.offset,
        });
    }
    read(parsed, text).ok_or_else(|| ParseError {
        message: UNREAD.to_owned(),
        offset: 0,
    })
}

/// The field or transformer libsinsp's formatter reads at the start of
/// `text` (`parse_field_or_transformer`, partially), and the bytes it read;
/// `None` where it reads none.
pub(crate) fn operand(text: &str) -> Option<(Expr, usize)> {
    let (root, parse, refusal) = crate::cst::parse_operand(text);
    if refusal.is_some() || !parse.errors.is_empty() {
        return None;
    }
    let mut lower = Lower {
        text,
        pos: 0,
        shift: 0,
    };
    let node = root.first_child()?;
    let expr = if let Some(field) = ast::Field::cast(node.clone()) {
        lower.field(&field, 0)?
    } else {
        lower.transformer(&ast::FieldTransformer::cast(node)?, 0)?
    };
    Some((expr, lower.pos))
}

/// What a text libsinsp accepts but the lowering could not read says: never
/// seen over the texts `tests/lowering.rs` reads.
const UNREAD: &str =
    "the condition could not be read (an engine bug: please report this condition)";

/// [`lower`] of a text libsinsp accepts.
fn read(parsed: &Parsed, text: &str) -> Option<Expr> {
    let (root, parse, _) = parsed;
    if !parse.errors.is_empty() {
        return None;
    }
    let file = ast::SourceFile::cast(root.clone())?;
    if let Some(fragment) = file.append_fragment() {
        let mut lower = Lower {
            text,
            pos: 0,
            shift: TUNED.len() + 1,
        };
        let expr = lower.fragment(&fragment)?;
        return (lower.pos == text.len()).then_some(expr);
    }
    let mut lower = Lower {
        text,
        pos: 0,
        shift: 0,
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

/// libsinsp's cursor over the text, and where the text starts in the one
/// libsinsp reads: after `tuned_rule_condition ` for a fragment.
struct Lower<'a> {
    text: &'a str,
    pos: usize,
    shift: usize,
}

impl Lower<'_> {
    /// `lex_blank`: whether it moved.
    fn blank(&mut self) -> bool {
        let from = self.pos;
        let bytes = self.text.as_bytes();
        while bytes
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | 8 | b'\r' | b'\n'))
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
            start: start + self.shift,
            end: self.pos + self.shift,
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

    /// A tuning's fragment, as libsinsp reads `tuned_rule_condition <text>`:
    /// the tuned rule's condition, then libsinsp's `and` loop over the `and`
    /// operands that follow an `and`, then its `or` loop.
    fn fragment(&mut self, f: &ast::AppendFragment) -> Option<Expr> {
        let tuned = Expr::Identifier(
            TUNED.to_owned(),
            Span {
                start: 0,
                end: TUNED.len(),
            },
        );
        let kw = f
            .syntax()
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .find(|t| matches!(t.kind(), K::AndKw | K::OrKw))?;
        let ors: Vec<ast::Expr> = match f.expr()? {
            ast::Expr::OrExpression(or) => or
                .or_operands()
                .filter_map(|o| ast::Expr::cast(o.syntax().clone()))
                .collect(),
            e => vec![e],
        };
        self.blank();
        let mut or_children = Vec::new();
        let mut rest = ors.iter();
        if kw.kind() == K::AndKw {
            let ands: Vec<ast::Expr> = match rest.next()? {
                ast::Expr::AndExpression(and) => and
                    .and_operands()
                    .filter_map(|o| ast::Expr::cast(o.syntax().clone()))
                    .collect(),
                e => vec![e.clone()],
            };
            let mut children = vec![tuned];
            for (i, e) in ands.iter().enumerate() {
                let at = if i == 0 {
                    Some(kw.clone())
                } else {
                    keyword_before(e.syntax()).filter(|t| t.kind() == K::AndKw)
                };
                self.keyword(at, e)?;
                children.push(self.not(e)?);
                self.blank();
            }
            or_children.push(Expr::And(children, self.span_from_origin()));
        } else {
            or_children.push(tuned);
            let first = rest.next()?;
            self.keyword(Some(kw), first)?;
            or_children.push(self.and(first)?);
            self.blank();
        }
        for e in rest {
            self.keyword(
                keyword_before(e.syntax()).filter(|t| t.kind() == K::OrKw),
                e,
            )?;
            or_children.push(self.and(e)?);
            self.blank();
        }
        Some(if or_children.len() > 1 {
            Expr::Or(or_children, self.span_from_origin())
        } else {
            or_children.pop()?
        })
    }

    /// The span from the start of the text libsinsp reads to the cursor.
    fn span_from_origin(&self) -> Span {
        Span {
            start: 0,
            end: self.pos + self.shift,
        }
    }

    /// The keyword `kw` of a chain, before its operand `e`: a blank after
    /// it, or the `(` of the parentheses libsinsp then reads alone.
    fn keyword(&mut self, kw: Option<SyntaxToken>, e: &ast::Expr) -> Option<()> {
        self.token(kw)?;
        (self.blank()
            || (self.byte() == b'(' && matches!(e, ast::Expr::ParenthesizedExpression(_))))
        .then_some(())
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
                // After `or(` libsinsp reads the parentheses alone
                // (`parse_embedded_remainder`): what follows them is not
                // part of the operand.
                self.keyword(keyword_before(e.syntax()).filter(|t| t.kind() == kw), e)?;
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
                // `lex_not_blank`: `not` and POSIX spaces, or `not(`.
                let from = self.pos;
                while self
                    .text
                    .as_bytes()
                    .get(self.pos)
                    .copied()
                    .is_some_and(posix_space)
                {
                    self.pos += 1;
                }
                if self.pos == from && self.byte() != b'(' {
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
                self.token(group.l_paren_token())?;
                // `parse_embedded_remainder`.
                self.blank();
                let inner = self.or(&group.expr()?)?;
                self.blank();
                self.token(group.r_paren_token())?;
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
                self.blank();
                let saved = self.pos;
                if let Some(modifier) = c.operator_modifier() {
                    // The tree reads a modifier only where libsinsp does
                    // (`cst::modifier_follows`).
                    let text = modifier.syntax().text().to_string();
                    self.node(&modifier)?;
                    self.blank();
                    let list = right?;
                    let op_span = Span {
                        start: op_start + self.shift,
                        end: saved + text.len() + self.shift,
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
        self.token(a.l_brack_token())?;
        let arg = match (a.quoted_string_token(), a.argument_value()) {
            (Some(quoted), None) => {
                self.token(Some(quoted.clone()))?;
                unescaped(&quoted)?
            }
            (None, Some(_)) => {
                // `lex_field_arg_bare_str` from the cursor: backspaces are
                // in it, which the tree holds as trivia.
                let n = field_arg_len(self.text.as_bytes().get(self.pos..)?);
                let value = self.text.get(self.pos..self.pos + n)?.to_owned();
                self.pos += n;
                value
            }
            _ => return None,
        };
        self.token(a.r_brack_token())?;
        Some(arg)
    }

    /// `parse_field_or_transformer_remainder`, for a transformer that
    /// starts at `start`.
    fn transformer(&mut self, t: &ast::FieldTransformer, start: usize) -> Option<Expr> {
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
                // The tree holds one number after a number operator.
                let text = b.syntax().text().to_string();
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

    /// `lex_bare_str`, at the cursor: backspaces are in it, which the tree
    /// holds as trivia.
    fn bare(&mut self, b: &ast::BareString) -> Option<Expr> {
        let start = self.pos;
        self.node(b)?;
        let n = bare_len(self.text.as_bytes().get(start..)?);
        (start + n >= self.pos).then_some(())?;
        self.pos = start + n;
        let text = self.text.get(start..self.pos)?.to_owned();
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
        for (i, e) in kids(list.syntax()).skip(1).enumerate() {
            self.blank();
            let item = match e {
                // libsinsp catches the first item's failure, past the string
                // `lex_quoted_str` read: the list is empty (the tree takes
                // this only with the `)` touching the string).
                NodeOrToken::Token(t)
                    if i == 0 && t.kind() == K::QuotedString && unescaped(&t).is_none() =>
                {
                    self.token(Some(t))?;
                    continue;
                }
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

/// POSIX `[[:space:]]`.
fn posix_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 11 | 12 | b'\r')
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

#[cfg(test)]
mod parse_tests {
    //! The cases of the port of libsinsp's parser (#1612), read off the tree.
    use super::*;

    fn s(input: &str) -> String {
        parse_plain(input).unwrap().as_string()
    }

    fn parse(input: &str) -> Result<Expr, ParseError> {
        parse_plain(input)
    }

    #[test]
    fn precedence_and_ast_strings() {
        assert_eq!(s("a and b or c"), "((a and b) or c)");
        assert_eq!(s("not not a"), "a");
        assert_eq!(s("not(a)"), "not a");
        assert_eq!(s("proc.name in (a, \"b c\")"), "proc.name in (a, \"b c\")");
        assert_eq!(
            s(r#"getopt(proc.args, "nt:")[t] = value"#),
            "getopt(proc.args,nt:)[t] = value"
        );
        assert_eq!(s("fd.name = anyof (a, b)"), "fd.name = anyof (a, b)");
        assert_eq!(s("fd.name contains allof x"), "fd.name contains allof x");
    }

    #[test]
    fn libs_quirks() {
        // Word operators need a blank after them; `in` does not.
        assert!(parse("proc.name contains(x)").is_err());
        assert!(parse("proc.name in(a)").is_ok());
        // A list's first element that fails to lex leaves the list empty.
        assert!(parse("proc.name in (\"\\q\")").is_ok());
        // Numbers: an exponent needs a sign; hex needs a digit.
        assert!(parse("proc.pid > 1e+5").is_ok());
        assert!(parse("proc.pid > abc").is_err());
        // `not` at the end of input is a macro name.
        assert_eq!(s("not"), "not");
        let err = parse("proc.name = a b").unwrap_err();
        assert_eq!(
            err.message,
            "unexpected token after 'a', expecting 'or', 'and'"
        );
    }

    #[test]
    fn depth_limit() {
        let err = parse(&"(".repeat(100_000)).unwrap_err();
        assert_eq!(err.message, "exceeded max depth limit of 100");
        assert!(parse("((((((((((a))))))))))").is_ok());
    }
}

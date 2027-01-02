//! What an expression's tree says, for the lowering to the detection MIR
//! (`opentide-lower`): a chain of one connective is one part, whatever its
//! parentheses, a name and a value are read, and a call has what it is called on
//! as its first argument.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;
use vstd::prelude::*;

use crate::ast;
use crate::catalog::Catalog;
use crate::hunt::Cx;
#[cfg(verus_keep_ghost)]
use crate::hunt::around_of;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};

/// How many levels of a module may be around a part: a module nests 64 at most, and a
/// comparison without parts of its own takes the rest. What each form costs is measured
/// on what the lowering writes (`any_filter_is_as_drafted`).
pub(crate) const MOST_LEVELS: u32 = 50;

verus! {

/// The least that a form costs, also where it writes fewer levels: a thread may have
/// 1 MB of stack, in a debug build too (`deep_queries_survive_a_small_stack`).
const LEAST_LEVELS: u32 = 4;

} // verus!

/// How many tests a comparison of several fields may become: each field with each value.
const MOST_TESTS: usize = 10_000;

/// A part of an expression, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What a part says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// `a and b`, `a && b`, `a b`.
    All(Vec<Part>),
    /// `a or b`, `a || b`.
    Any(Vec<Part>),
    /// `!a`, `not a`.
    Not(Box<Part>),
    /// `-a`, but for a number as written.
    Minus(Box<Part>),
    /// `a + b`: of `a + b + c`, the left side is `a + b`.
    Math(Box<Part>, Math, Box<Part>),
    /// `a = b`, `a contains ('x', 'y')`.
    Compare(Box<Part>, Sign, Against),
    /// `a ? b : c`.
    Choose(Box<Part>, Box<Part>, Box<Part>),
    /// `any(a, b)`, or with `true` `all(a, b)`, before a comparison.
    Each(bool, Vec<Part>),
    /// `f(a, b)`, `a.f(b)`: which function, and its name in lower case.
    Call(Function, String, Vec<Part>),
    /// `f(x).a.b`: what a value has under these keys.
    Path(Box<Part>, Vec<String>),
    /// A field: `a.b`, and for `a[*].b` too.
    Field(String),
    /// What the query writes as it is.
    Literal(Literal),
    /// `$"…"`.
    Pattern(String),
    /// `*`.
    Star,
    /// `#hash`.
    Shortcut,
    /// A name that SentinelOne refuses: between backticks, or with an index.
    Refused,
    /// A column that a command of a hunt made, and what the commands say of it.
    Column(String, Held),
    /// What the function of one element (`func(x) -> x + 1`) calls its element.
    Element(String),
    /// Two readings of a form, by the name of what no page says: the first or the second.
    Either(String, Box<Part>, Box<Part>),
    /// `array_map(list, func(x) -> …)`: the list, what the element is called, and what
    /// is asked of each.
    Over(Over, Box<Part>, String, Box<Part>),
    /// `(query | stage)` after `in`: the values of a column, which the hunt lists
    /// (`hunt::Hunt::within`).
    Found(usize),
    /// A form that a module does not say, by the name of its box.
    Other(Form),
}

/// What the commands of a hunt say of a column.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Held {
    /// What it holds, where it holds something.
    pub what: Option<What>,
    /// It is a copy of a field of the event, which a quoted number is converted for.
    pub own: bool,
}

/// What a column holds.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum What {
    /// A number, or the text `NaN`.
    Number,
    /// A text.
    Text,
    /// True or false.
    Bool,
    /// A time.
    Time,
}

/// What is asked of each element of an array.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Over {
    /// `map`: the list of what the function gives.
    Map,
    /// `filter`: the elements it is true of.
    Filter,
    /// `match_any`: whether it is true of one.
    Any,
    /// `match_all`: whether it is true of every one.
    All,
}

/// A form that a module does not say.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// More levels than a module may have.
    Deep,
    /// `any("a")`.
    Each,
    /// `func(x) -> x`.
    Lambda,
    /// `(query | stage)`.
    Subquery,
    /// A call with a `where`.
    Where,
    /// A method without a name.
    Method,
    /// A form that is not whole.
    Broken,
}

/// The functions of one row.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Function {
    /// `abs(x)`.
    Abs,
    /// `ceiling(x)`.
    Ceiling,
    /// `floor(x)`.
    Floor,
    /// `sqrt(x)`.
    Sqrt,
    /// `exp(x)`.
    Exp,
    /// `ln(x)`.
    Ln,
    /// `log(x)`, `log(x, base)`.
    Log,
    /// `pow(x, y)`.
    Pow,
    /// `min(x, y)`.
    Min,
    /// `max(x, y)`.
    Max,
    /// `len(x)`.
    Len,
    /// `lower(x)`.
    Lower,
    /// `upper(x)`.
    Upper,
    /// `trim(x)`, `trim(x, characters)`.
    Trim,
    /// `ltrim(x)`.
    TrimStart,
    /// `rtrim(x)`.
    TrimEnd,
    /// `substr(x, from)`, `substr(x, from, count)`.
    Substr,
    /// `replace(x, pattern, text)`.
    Replace,
    /// `string(x)`.
    Text,
    /// `number(x)`.
    Number,
    /// `bool(x)`.
    Bool,
    /// `isempty(x)`.
    IsEmpty,
    /// `isblank(x)`.
    IsBlank,
    /// Whether a value is a text, `NaN` too. No query writes it: a hunt asks it where no page
    /// says what comes of a text.
    IsText,
    /// `net_ip(x)`.
    IsIp,
    /// `net_ipv4(x)`.
    IsIpv4,
    /// `net_ipv6(x)`.
    IsIpv6,
    /// `net_ipsubnet(x, network)`.
    InSubnet,
    /// `net_rfc1918(x)`.
    IsRfc1918,
    /// `net_rfc4193(x)`.
    IsRfc4193,
    /// `timebucket(unit)`, `timebucket(time, unit)`.
    Bucket,
    /// What the geolocation database has for an address: `geo_ip_country(x)`.
    Located,
    /// `querystart()`, `querystart(unit)`.
    Start,
    /// `queryend()`, `queryend(unit)`.
    End,
    /// `queryspan()`, `queryspan(unit)`.
    Span,
    /// `percent_of_total(x)`, `running_percent(x)`, with what a window gives of the
    /// table: what part of a hundred the first is of the second.
    Percent,
    /// `array('a', 1)`.
    List,
    /// `len(list)`.
    Size,
    /// `distinct(list)`.
    Distinct,
    /// `sort(list)`.
    Sorted,
    /// `sum(list)`.
    ListSum,
    /// `mean(list)`.
    ListMean,
    /// `min(list)`.
    ListMin,
    /// `max(list)`.
    ListMax,
    /// `get(list, n)`.
    Get,
    /// `contains(list, x)`.
    Has,
    /// `concat(list, list)`.
    Concat,
    /// `intersect(list, list)`.
    Intersect,
    /// `to_string(list)`, `to_string(list, between)`.
    Join,
    /// `slice(list, from)`, `slice(list, from, to)`.
    Slice,
    /// `extract_matches(x, pattern)`, and with the most it gives. `true` where it
    /// compares letter case as written.
    Matches(bool),
    /// `split(x, between)`, and with the most it gives. `true` as for `Matches`.
    Split(bool),
    /// `array_from_json(x)`.
    FromJson,
    /// `array_to_json(list)`.
    ToJson,
    /// One that a module does not compute, and that its arguments alone decide.
    Computed,
    /// Another one of SentinelOne's.
    Listed,
    /// One that no page of SentinelOne's lists.
    Unlisted,
}

/// An operator of arithmetic.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Math {
    /// `+`.
    Plus,
    /// `-`.
    Minus,
    /// `*`.
    Times,
    /// `/`.
    Over,
    /// `%`.
    Rest,
}

/// An operator of a comparison. `true` where it compares letter case as written.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `=`, `==`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
    /// `in`, `in:anycase`.
    In(bool),
    /// `contains`, `contains:matchcase`.
    Contains(bool),
    /// `matches`, `matches:matchcase`.
    Matches(bool),
    /// `starts_with`, `starts_with:matchcase`.
    Prefix(bool),
    /// `ends_with`, `ends_with:matchcase`.
    Suffix(bool),
    /// `=:anycase`.
    EqAnycase,
    /// `not in` with one value.
    NotIn,
    /// Another operator after `not`.
    Not,
    /// An operator of S1QL 1.0: `ContainsCIS`.
    Legacy,
    /// A modifier the operator does not take.
    Modified,
}

/// What a comparison compares with.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Against {
    /// `('a', 'b')`: each, and where it is. None of them where a subquery is asked of a
    /// column that it matches nothing of.
    List(Vec<(Literal, ByteSpan)>),
    /// An expression.
    Part(Box<Part>),
}

/// What a query writes as it is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Literal {
    /// A string: the text it holds.
    Text(String),
    /// A number: its sign and digits, without a `_` between them.
    Number(String),
    /// `true`, `false`.
    Bool(bool),
    /// `null`.
    Null,
}

/// What the expression of a rule body says.
#[must_use]
pub fn read(of: &ast::Expr) -> Part {
    part(of, MOST_LEVELS, &mut Cx::rule())
}

/// Where a node is.
pub(crate) fn spanned(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The expression inside any parentheses.
pub(crate) fn strip(mut of: ast::Expr) -> ast::Expr {
    while let ast::Expr::ParenExpr(paren) = &of {
        let Some(inner) = paren.expr() else { break };
        of = inner;
    }
    of
}

/// The operands of a chain of one connective, whatever its parentheses, in the
/// order written.
fn chain(of: &ast::Expr) -> Vec<ast::Expr> {
    let kind = of.syntax().kind();
    let mut found = Vec::new();
    let mut open = vec![of.clone()];
    while let Some(next) = open.pop() {
        let next = strip(next);
        let parts: Vec<ast::Expr> = match &next {
            ast::Expr::AndExpr(all) if next.syntax().kind() == kind => all.exprs().collect(),
            ast::Expr::OrExpr(any) if next.syntax().kind() == kind => any.exprs().collect(),
            _ => {
                found.push(next);
                continue;
            }
        };
        open.extend(parts.into_iter().rev());
    }
    found
}

/// A part that so many levels of the module may still be made of.
// unproved(library): it reads a `rowan` tree or the catalogue
pub(crate) fn part(of: &ast::Expr, levels: u32, cx: &mut Cx) -> Part {
    let of = strip(of.clone());
    let at = spanned(of.syntax());
    // Only `and`, `or` and `not` keep what is in them a condition of a filter.
    let filter = cx.filter;
    cx.filter = filter && is_connective(&of);
    let says = says(&of, at, levels, cx, filter).unwrap_or(Says::Other(Form::Broken));
    cx.filter = filter;
    Part { at, says }
}

/// Whether an expression is an `and`, an `or` or a `not`.
// unproved(library): it reads a `rowan` tree or the catalogue
fn is_connective(of: &ast::Expr) -> bool {
    match of {
        ast::Expr::AndExpr(_) | ast::Expr::OrExpr(_) => true,
        ast::Expr::PrefixExpr(prefix) => prefix
            .operator()
            .is_some_and(|op| matches!(op.kind(), K::BANG | K::NOT_KW)),
        _ => false,
    }
}

/// `None` where the tree has not what the form has.
// unproved(library): it reads a `rowan` tree or the catalogue
fn says(of: &ast::Expr, at: ByteSpan, levels: u32, cx: &mut Cx, filter: bool) -> Option<Says> {
    // What is around a part, in levels of the module; a part that has none left is
    // deep.
    let below = |cost: u32| levels.checked_sub(cost);
    let boxed = |of: &ast::Expr, levels: u32, cx: &mut Cx| Box::new(part(of, levels, cx));
    let deep = Some(Says::Other(Form::Deep));
    Some(match of {
        ast::Expr::AndExpr(_) | ast::Expr::OrExpr(_) => {
            let and = matches!(of, ast::Expr::AndExpr(_));
            let parts = chain(of);
            let conditions = parts.iter().all(is_predicate);
            // As a value, `a || b` asks of each whether it is true.
            let cost = if and || conditions { LEAST_LEVELS } else { 9 };
            let Some(levels) = below(cost) else {
                return deep;
            };
            let parts: Vec<Part> = parts.iter().map(|of| part(of, levels, cx)).collect();
            // An `or` of conditions is one, which it would not be with a box for one.
            if conditions && !and {
                let boxed = parts
                    .iter()
                    .find(|part| matches!(part.says, Says::Other(_)));
                if let Some(boxed) = boxed {
                    return Some(boxed.says.clone());
                }
            }
            if and {
                Says::All(parts)
            } else {
                Says::Any(parts)
            }
        }
        ast::Expr::PrefixExpr(prefix) => {
            let operand = strip(prefix.operand()?);
            match prefix.operator()?.kind() {
                K::BANG | K::NOT_KW => {
                    let Some(levels) = below(LEAST_LEVELS) else {
                        return deep;
                    };
                    Says::Not(boxed(&operand, levels, cx))
                }
                K::MINUS => {
                    if let ast::Expr::Literal(lit) = &operand
                        && let Some(Literal::Number(digits)) = literal(lit)
                        && !digits.starts_with('-')
                    {
                        return Some(Says::Literal(Literal::Number(format!("-{digits}"))));
                    }
                    let Some(levels) = below(12) else { return deep };
                    Says::Minus(boxed(&operand, levels, cx))
                }
                // `+a` is `a`.
                K::PLUS => return Some(part(&operand, levels, cx).says),
                _ => return None,
            }
        }
        ast::Expr::AddExpr(_) | ast::Expr::MulExpr(_) => return math(of, at, levels, cx),
        ast::Expr::Comparison(of) => {
            let Some(levels) = below(compared(of)) else {
                return deep;
            };
            return compare(of, at, levels, cx, filter);
        }
        ast::Expr::TernaryExpr(of) => {
            let Some(levels) = below(LEAST_LEVELS) else {
                return deep;
            };
            Says::Choose(
                boxed(&of.condition()?, levels, cx),
                boxed(&of.then_branch()?, levels, cx),
                boxed(&of.else_branch()?, levels, cx),
            )
        }
        ast::Expr::FieldSet(of) => {
            let all = of.function()?.kind() == K::ALL_KW;
            let mut fields = Vec::new();
            for arg in of.field_args() {
                let ast::FieldArg::Field(field) = arg else {
                    return Some(Says::Other(Form::Each));
                };
                let at = spanned(field.syntax());
                fields.push(Part {
                    at,
                    says: field_says(&field, at, levels, cx),
                });
            }
            Says::Each(all, fields)
        }
        ast::Expr::Call(of) => return call(of, at, levels, cx),
        ast::Expr::MethodCall(of) => return method(of, at, levels, cx),
        ast::Expr::Field(of) => field_says(of, at, levels, cx),
        ast::Expr::Literal(of) => Says::Literal(literal(of)?),
        ast::Expr::RegexShorthand(of) => Says::Pattern(unquote(&of.regex_string_token()?)?),
        ast::Expr::AllFields(_) => Says::Star,
        ast::Expr::ShortcutField(_) => Says::Shortcut,
        ast::Expr::Lambda(_) => Says::Other(Form::Lambda),
        ast::Expr::Subquery(_) => Says::Other(Form::Subquery),
        ast::Expr::ParenExpr(_) => return None,
    })
}

/// Whether an expression is a predicate by itself, so that its value is true or
/// false.
fn is_predicate(of: &ast::Expr) -> bool {
    match strip(of.clone()) {
        ast::Expr::AndExpr(_) | ast::Expr::Comparison(_) | ast::Expr::RegexShorthand(_) => true,
        ast::Expr::PrefixExpr(prefix) => prefix
            .operator()
            .is_some_and(|op| matches!(op.kind(), K::BANG | K::NOT_KW)),
        _ => false,
    }
}

/// `a + b - c`, `a * b / c`, from the left.
// unproved(library): it reads a `rowan` tree or the catalogue
fn math(of: &ast::Expr, at: ByteSpan, levels: u32, cx: &mut Cx) -> Option<Says> {
    let parts: Vec<ast::Expr> = match of {
        ast::Expr::AddExpr(add) => add.exprs().collect(),
        ast::Expr::MulExpr(mul) => mul.exprs().collect(),
        _ => return None,
    };
    let mut signs = Vec::new();
    for child in of.syntax().children_with_tokens() {
        if let NodeOrToken::Token(token) = child {
            signs.push(match token.kind() {
                K::PLUS => Math::Plus,
                K::MINUS => Math::Minus,
                K::STAR => Math::Times,
                K::SLASH => Math::Over,
                K::PERCENT => Math::Rest,
                _ => continue,
            });
        }
    }
    let (first, rest) = parts.split_first()?;
    if rest.is_empty() || rest.len() != signs.len() {
        return None;
    }
    // Each operator is around what is before it, and a `+` of no known text reads that
    // twice.
    let text = |of: &ast::Expr| {
        matches!(strip(of.clone()), ast::Expr::Literal(of)
            if matches!(literal(&of), Some(Literal::Text(_))))
    };
    let mut joined = text(first);
    let mut around: u32 = if signs.contains(&Math::Over) {
        17
    } else if signs.contains(&Math::Plus) {
        4
    } else {
        10
    };
    for (sign, part) in signs.iter().zip(rest) {
        joined |= text(part);
        let cost = if *sign == Math::Plus && !joined { 8 } else { 1 };
        around = around.saturating_add(cost);
    }
    let Some(levels) = levels.checked_sub(around) else {
        return Some(Says::Other(Form::Deep));
    };
    let mut made = part(first, levels, cx);
    let from = at.start;
    for (sign, next) in signs.into_iter().zip(rest) {
        let next = part(next, levels, cx);
        made = Part {
            at: ByteSpan::new(from, next.at.end),
            says: Says::Math(Box::new(made), sign, Box::new(next)),
        };
    }
    Some(made.says)
}

/// How many levels of the module a comparison is around its sides: an equality of two
/// that are not known asks what each of them is.
fn compared(of: &ast::Comparison) -> u32 {
    let equality = of
        .operator()
        .is_some_and(|token| matches!(token.kind(), K::EQ | K::EQ_EQ | K::BANG_EQ));
    let unknown =
        |of: Option<ast::Expr>| of.is_some_and(|of| !matches!(strip(of), ast::Expr::Literal(_)));
    let right = match of.rhs() {
        Some(ast::Operand::Expr(right)) => Some(right),
        _ => None,
    };
    if equality && unknown(of.lhs()) && unknown(right) {
        10
    } else {
        LEAST_LEVELS
    }
}

// unproved(library): it reads a `rowan` tree or the catalogue
fn compare(
    of: &ast::Comparison,
    at: ByteSpan,
    levels: u32,
    cx: &mut Cx,
    filter: bool,
) -> Option<Says> {
    let (lhs, rhs) = (of.lhs()?, of.rhs()?);
    let token = of.operator()?;
    let sign = match (token.kind(), of.not_token().is_some()) {
        (K::LEGACY_OPERATOR, _) => Sign::Legacy,
        (K::EQ_ANYCASE, _) => Sign::EqAnycase,
        (K::IN_KW, true) if matches!(&rhs, ast::Operand::List(of) if of.literals().count() == 1) => {
            Sign::NotIn
        }
        (_, true) => Sign::Not,
        (_, false) => sign(&token),
    };
    let left = Box::new(compared_side(&lhs, &rhs, sign, levels, cx));
    let against = match rhs {
        ast::Operand::List(list) => {
            let mut values = Vec::new();
            for one in list.literals() {
                values.push((literal(&one)?, spanned(one.syntax())));
            }
            Against::List(values)
        }
        ast::Operand::Expr(of) => match strip(of) {
            ast::Expr::Subquery(query) if cx.hunt && matches!(sign, Sign::In(_)) => {
                cx.member(&left, &query, levels)
            }
            of => Against::Part(Box::new(part(&of, levels, cx))),
        },
    };
    if let Says::Each(_, fields) = &left.says {
        // Each field is compared by itself, so what it is compared with is written once
        // for each.
        let values = match &against {
            Against::List(values) => values.len().max(1),
            Against::Part(with) => match with.says {
                Says::Literal(_) | Says::Field(_) | Says::Column(..) | Says::Star => 1,
                _ => MOST_TESTS,
            },
        };
        if fields.len() > 1 && fields.len().saturating_mul(values) > MOST_TESTS {
            return Some(Says::Other(Form::Each));
        }
    }
    // `'443' = port` is `port = '443'`: what is compared with a field stands after it.
    let (left, sign, against) = match (&left.says, turned(sign), against) {
        (Says::Literal(_), Some(turned), Against::Part(field))
            if matches!(field.says, Says::Field(_) | Says::Column(..)) =>
        {
            (field, turned, Against::Part(left))
        }
        (_, _, against) => (left, sign, against),
    };
    // A table may have rows without a value, which a hunt asks for with `== null`.
    if cx.hunt
        && sign == Sign::Eq
        && (!filter || cx.scope_nulls() || matches!(left.says, Says::Each(..)))
        && let Against::Part(null) = &against
        && matches!(null.says, Says::Literal(Literal::Null))
    {
        return Some(Cx::absent(at, *left, (**null).clone()));
    }
    Some(Says::Compare(left, sign, against))
}

/// The left side of a comparison: in a hunt a shortcut is its fields, and the field of an
/// `in` is converted for as the event's own.
// unproved(library): it reads a `rowan` tree or the catalogue
fn compared_side(
    lhs: &ast::Expr,
    rhs: &ast::Operand,
    sign: Sign,
    levels: u32,
    cx: &mut Cx,
) -> Part {
    if cx.hunt
        && let ast::Expr::ShortcutField(shortcut) = strip(lhs.clone())
        && !matches!(
            sign,
            Sign::Legacy | Sign::EqAnycase | Sign::Not | Sign::NotIn | Sign::Modified
        )
    {
        let values = match rhs {
            ast::Operand::List(list) => Some(list.literals().count()),
            ast::Operand::Expr(of) => matches!(
                strip(of.clone()),
                ast::Expr::Literal(_) | ast::Expr::Field(_) | ast::Expr::AllFields(_)
            )
            .then_some(1),
        };
        if let Some(fields) = cx.shortcut(&shortcut, values, levels) {
            return fields;
        }
    }
    if cx.hunt && matches!(sign, Sign::In(_)) {
        return cx.listed(lhs, levels);
    }
    part(lhs, levels, cx)
}

/// The operator that says the same with its sides the other way round.
const fn turned(sign: Sign) -> Option<Sign> {
    match sign {
        Sign::Eq | Sign::Ne | Sign::EqAnycase => Some(sign),
        Sign::Lt => Some(Sign::Gt),
        Sign::Le => Some(Sign::Ge),
        Sign::Gt => Some(Sign::Lt),
        Sign::Ge => Some(Sign::Le),
        _ => None,
    }
}

fn sign(token: &SyntaxToken) -> Sign {
    let text = token.text().to_ascii_lowercase();
    let exact = text.ends_with(":matchcase");
    match token.kind() {
        K::EQ | K::EQ_EQ => Sign::Eq,
        K::BANG_EQ => Sign::Ne,
        K::LT => Sign::Lt,
        K::LT_EQ => Sign::Le,
        K::GT => Sign::Gt,
        K::GT_EQ => Sign::Ge,
        K::IN_KW => Sign::In(!text.ends_with(":anycase")),
        K::CONTAINS_KW => Sign::Contains(exact),
        K::MATCHES_KW => Sign::Matches(exact),
        K::STARTS_WITH_KW => Sign::Prefix(exact),
        K::ENDS_WITH_KW => Sign::Suffix(exact),
        _ => Sign::Modified,
    }
}

/// The function of a name in lower case.
pub(crate) fn function(name: &str) -> Function {
    match name {
        "abs" => Function::Abs,
        "ceiling" => Function::Ceiling,
        "floor" => Function::Floor,
        "sqrt" => Function::Sqrt,
        "exp" => Function::Exp,
        "ln" => Function::Ln,
        "log" => Function::Log,
        "pow" => Function::Pow,
        "min" => Function::Min,
        "max" => Function::Max,
        "len" => Function::Len,
        "lower" => Function::Lower,
        "upper" => Function::Upper,
        "trim" => Function::Trim,
        "ltrim" => Function::TrimStart,
        "rtrim" => Function::TrimEnd,
        "substr" => Function::Substr,
        "replace" => Function::Replace,
        "string" => Function::Text,
        "number" => Function::Number,
        "bool" => Function::Bool,
        "isempty" => Function::IsEmpty,
        "isblank" => Function::IsBlank,
        "net_ip" => Function::IsIp,
        "net_ipv4" => Function::IsIpv4,
        "net_ipv6" => Function::IsIpv6,
        "net_ipsubnet" => Function::InSubnet,
        "net_rfc1918" => Function::IsRfc1918,
        "net_rfc4193" => Function::IsRfc4193,
        "timebucket" => Function::Bucket,
        "geo_ip_city"
        | "geo_ip_state"
        | "geo_ip_state_iso"
        | "geo_ip_country"
        | "geo_ip_country_iso"
        | "geo_ip_continent"
        | "geo_ip_continent_code"
        | "geo_ip_location" => Function::Located,
        "type"
        | "pad_version"
        | "json_object_value"
        | "net_private"
        | "net_url_scheme"
        | "net_url_netloc"
        | "net_url_subdomain"
        | "net_url_domain"
        | "net_url_tld"
        | "net_url_port"
        | "net_url_path"
        | "net_url_query"
        | "net_url_fragment"
        | "net_url_userinfo"
        | "net_url_parts"
        | "geo_is_point"
        | "geo_distance"
        | "geo_point_within_polygon"
        | "simpledateformat"
        | "simpledateparse"
        | "strftime"
        | "strptime"
        | "format" => Function::Computed,
        _ if Catalog::cached().functions_named(name).next().is_some() => Function::Listed,
        _ => Function::Unlisted,
    }
}

/// How many levels of the module a function is around its argument.
#[verus_spec(r => ensures r == around_of(of))]
pub(crate) const fn around(of: Function) -> u32 {
    match of {
        Function::Min | Function::Max | Function::Number => 9,
        Function::Text => 6,
        Function::Bool => 5,
        _ => LEAST_LEVELS,
    }
}

// unproved(library): it reads a `rowan` tree or the catalogue
fn call(of: &ast::Call, at: ByteSpan, levels: u32, cx: &mut Cx) -> Option<Says> {
    let token = of.name()?;
    let written = token.text();
    let list = of.arg_list();
    if let Some(receiver) = of.receiver() {
        let name = written.trim_start_matches('.').to_ascii_lowercase();
        return called(name, at, list, levels, cx, true, |levels, cx| {
            Some(part(&ast::Expr::Call(receiver), levels, cx))
        });
    }
    if let Some((field, function)) = written.rsplit_once('.')
        && Catalog::cached().functions_named(function).next().is_some()
    {
        let from = usize::from(token.text_range().start());
        let span = ByteSpan::new(from, from + field.len());
        let name = function.to_ascii_lowercase();
        return called(name, at, list, levels, cx, true, |levels, cx| {
            let says = cx.name(unescape(field), span, levels);
            Some(Part { at: span, says })
        });
    }
    let name = written.to_ascii_lowercase();
    called(name, at, list, levels, cx, false, |_, _| None)
}

/// A call of a function: what it is called on is its first argument.
// unproved(library): it reads a `rowan` tree or the catalogue
fn called(
    name: String,
    at: ByteSpan,
    list: Option<ast::ArgList>,
    levels: u32,
    cx: &mut Cx,
    method: bool,
    on: impl FnOnce(u32, &mut Cx) -> Option<Part>,
) -> Option<Says> {
    if cx.hunt {
        return cx.call(name, at, list, levels, method, on);
    }
    let function = function(&name);
    let Some(levels) = levels.checked_sub(around(function)) else {
        return Some(Says::Other(Form::Deep));
    };
    let mut args: Vec<Part> = on(levels, cx).into_iter().collect();
    if let Some(list) = list {
        if list.where_clauses().next().is_some() {
            return Some(Says::Other(Form::Where));
        }
        args.extend(list.exprs().map(|of| part(&of, levels, cx)));
    }
    Some(Says::Call(function, name, args))
}

/// `receiver.name(…)`, or without arguments a path into the value.
// unproved(library): it reads a `rowan` tree or the catalogue
fn method(of: &ast::MethodCall, at: ByteSpan, levels: u32, cx: &mut Cx) -> Option<Says> {
    let (receiver, name) = (of.receiver()?, of.name()?);
    let written = name.text().trim_start_matches('.');
    if written.is_empty() || written.ends_with('.') {
        return Some(Says::Other(Form::Method));
    }
    let Some(list) = of.arg_list() else {
        let keys: Vec<String> = written.split('.').map(unescape).collect();
        let cost = u32::try_from(keys.len()).unwrap_or(u32::MAX);
        let Some(levels) = levels.checked_sub(cost) else {
            return Some(Says::Other(Form::Deep));
        };
        return Some(Says::Path(Box::new(part(&receiver, levels, cx)), keys));
    };
    // `tags[*].name.len()`: the path before the method is the field's.
    let Some((path, function)) = written.rsplit_once('.') else {
        let name = written.to_ascii_lowercase();
        return called(name, at, Some(list), levels, cx, true, |levels, cx| {
            Some(part(&receiver, levels, cx))
        });
    };
    let field = match strip(receiver) {
        ast::Expr::Field(field) => field_name(&field),
        _ => None,
    };
    let Some(field) = field else {
        return Some(Says::Other(Form::Method));
    };
    let span = ByteSpan::new(at.start, usize::from(name.text_range().end()));
    let field = format!("{field}.{}", unescape(path));
    let name = function.to_ascii_lowercase();
    called(name, at, Some(list), levels, cx, true, |levels, cx| {
        let says = cx.name(field, span, levels);
        Some(Part { at: span, says })
    })
}

// unproved(library): it reads a `rowan` tree or the catalogue
fn field_says(of: &ast::Field, at: ByteSpan, levels: u32, cx: &mut Cx) -> Says {
    field_name(of).map_or(Says::Refused, |name| cx.name(name, at, levels))
}

/// The column a field names: `resources[*].name` is `resources.name`. `None` for
/// what SentinelOne refuses: a backtick, an index or a key in brackets, and a
/// key in quotes.
pub(crate) fn field_name(of: &ast::Field) -> Option<String> {
    if of.name()?.kind() == K::BACKTICK_NAME {
        return None;
    }
    let mut name = String::new();
    for child in of.syntax().children_with_tokens() {
        match child {
            NodeOrToken::Token(token) if token.kind() == K::IDENT => {
                name.push_str(&unescape(token.text()));
            }
            NodeOrToken::Node(node) => {
                if let Some(accessor) = ast::Accessor::cast(node.clone()) {
                    if accessor.key()?.kind() != K::STAR {
                        return None;
                    }
                } else if ast::QuotedKey::cast(node).is_some() {
                    return None;
                }
            }
            NodeOrToken::Token(_) => {}
        }
    }
    // A rule body reads `obj."key"` as a name that ends in a dot and a text.
    (!name.is_empty() && !name.ends_with('.')).then_some(name)
}

/// A literal, with its sign.
pub(crate) fn literal(of: &ast::Literal) -> Option<Literal> {
    let token = of.value()?;
    Some(match token.kind() {
        K::STRING | K::RAW_STRING | K::TRIPLE_STRING => Literal::Text(unquote(&token)?),
        K::NUMBER => {
            let digits = token.text().chars().filter(|c| *c != '_');
            let sign = of.sign().map(|_| '-');
            Literal::Number(sign.into_iter().chain(digits).collect())
        }
        K::TRUE_KW => Literal::Bool(true),
        K::FALSE_KW => Literal::Bool(false),
        K::NULL_KW => Literal::Null,
        _ => return None,
    })
}

/// The text a string token holds. In a plain string `\\`, `\'` and `\"` are the
/// character and a backslash before anything else is dropped; a raw and a
/// triple-quoted string are as written.
pub(crate) fn unquote(token: &SyntaxToken) -> Option<String> {
    let text = token.text();
    let (open, close) = match token.kind() {
        K::STRING => (1, 1),
        K::RAW_STRING | K::REGEX_STRING => (2, 1),
        K::TRIPLE_STRING => (3, 3),
        _ => return None,
    };
    let inner = text.get(open..text.len().checked_sub(close)?)?;
    Some(if token.kind() == K::STRING {
        unescape(inner)
    } else {
        inner.to_owned()
    })
}

/// A backslash stands for the character after it.
pub(crate) fn unescape(of: &str) -> String {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// What a filter says, without its places: `(and a b)`.
    fn say(of: &Part) -> String {
        let all = |of: &[Part]| {
            of.iter()
                .fold(String::new(), |out, part| out + " " + &say(part))
        };
        match &of.says {
            Says::All(of) => format!("(and{})", all(of)),
            Says::Any(of) => format!("(or{})", all(of)),
            Says::Not(of) => format!("(not {})", say(of)),
            Says::Minus(of) => format!("(- {})", say(of)),
            Says::Math(a, op, b) => format!("({op:?} {} {})", say(a), say(b)),
            Says::Compare(of, sign, Against::Part(with)) => {
                format!("({sign:?} {} {})", say(of), say(with))
            }
            Says::Compare(of, sign, Against::List(with)) => {
                let with: Vec<_> = with.iter().map(|(of, _)| of).collect();
                format!("({sign:?} {} {with:?})", say(of))
            }
            Says::Choose(a, b, c) => format!("(? {} {} {})", say(a), say(b), say(c)),
            Says::Each(every, of) => format!("({}{})", if *every { "all" } else { "any" }, all(of)),
            Says::Call(f, name, of) => format!("({f:?}:{name}{})", all(of)),
            Says::Path(of, keys) => format!("(path {} {})", say(of), keys.join("/")),
            Says::Field(name) => name.clone(),
            Says::Literal(of) => format!("{of:?}"),
            Says::Pattern(of) => format!("(pattern {of})"),
            says => format!("{says:?}"),
        }
    }

    fn part_of(query: &str) -> Part {
        let (root, error) = crate::tree(query, true);
        assert!(error.is_none(), "{query}: {error:?}");
        read(&ast::Query::cast(root).unwrap().expr().unwrap())
    }

    #[test]
    fn a_filter_is_read_as_what_it_says() {
        for (query, says) in [
            // A chain is one part, whatever its parentheses, and two are two.
            ("(a and b) and ((c)) and (d or e)", "(and a b c (or d e))"),
            ("a or (b or c)", "(or a b c)"),
            ("not (a = 1)", r#"(not (Eq a Number("1")))"#),
            ("!a", "(not a)"),
            // Arithmetic is from the left.
            ("a - b + c * d", "(Plus (Minus a b) (Times c d))"),
            ("a / b % c", "(Rest (Over a b) c)"),
            // A sign is the number's, and of anything else it is counted with.
            ("a = -5", r#"(Eq a Number("-5"))"#),
            ("-a = 1", r#"(Eq (- a) Number("1"))"#),
            ("+a = 1_000", r#"(Eq a Number("1000"))"#),
            ("a ? 'x' : null", r#"(? a Text("x") Null)"#),
            // Whether an operator reads letter case as written.
            ("a contains 'x'", r#"(Contains(false) a Text("x"))"#),
            (
                "a contains:matchcase ('x', 'y')",
                r#"(Contains(true) a [Text("x"), Text("y")])"#,
            ),
            ("a in ('x')", r#"(In(true) a [Text("x")])"#),
            ("a in:anycase ('x')", r#"(In(false) a [Text("x")])"#),
            ("a matches 'x'", r#"(Matches(false) a Text("x"))"#),
            ("a = *", "(Eq a Star)"),
            ("* contains 'x'", r#"(Contains(false) Star Text("x"))"#),
            ("any(a, b) = 1", r#"(Eq (any a b) Number("1"))"#),
            ("all(a, b) = 1", r#"(Eq (all a b) Number("1"))"#),
            // What a method is called on is its first argument.
            ("len(a) > 2", r#"(Gt (Len:len a) Number("2"))"#),
            ("a.b.len() > 2", r#"(Gt (Len:len a.b) Number("2"))"#),
            ("LOWER(a) = 'x'", r#"(Eq (Lower:lower a) Text("x"))"#),
            ("zzq(a) = 1", r#"(Eq (Unlisted:zzq a) Number("1"))"#),
            (
                "geo_ip_city(a) = 'x'",
                r#"(Eq (Located:geo_ip_city a) Text("x"))"#,
            ),
            // What is compared with a field stands after it.
            ("5 < a", r#"(Gt a Number("5"))"#),
            ("5 >= a", r#"(Le a Number("5"))"#),
            ("'5' = a", r#"(Eq a Text("5"))"#),
            ("null != a", "(Ne a Null)"),
            ("5 = 6", r#"(Eq Number("5") Number("6"))"#),
            ("5 = a + 1", r#"(Eq Number("5") (Plus a Number("1")))"#),
            // `not in` is known of one value alone.
            ("a not in ('x')", r#"(NotIn a [Text("x")])"#),
            ("a not in ('x', 'y')", r#"(Not a [Text("x"), Text("y")])"#),
            // A path is read from the left.
            ("a[*].b.c.len() > 1", r#"(Gt (Len:len a.b.c) Number("1"))"#),
            (
                "json_object_value(a, 'b').c.d = 1",
                r#"(Eq (path (Computed:json_object_value a Text("b")) c/d) Number("1"))"#,
            ),
            (
                "geo_ip_state_iso(a) = 'x'",
                r#"(Eq (Located:geo_ip_state_iso a) Text("x"))"#,
            ),
            (r"a\.b = 1", r#"(Eq a.b Number("1"))"#),
            (r#"a = """x\n""""#, r#"(Eq a Text("x\\n"))"#),
            // `[*]` is no part of a name.
            ("a[*].b = 1", r#"(Eq a.b Number("1"))"#),
            ("a[0].b = 1", r#"(Eq Refused Number("1"))"#),
            (r#"$"a.*b""#, "(pattern a.*b)"),
            // A backslash stands for what is after it, but not in a raw string.
            (r"a = 'x\'\\y'", r#"(Eq a Text("x'\\y"))"#),
        ] {
            assert_eq!(say(&part_of(query)), says, "{query}");
        }
    }

    #[test]
    fn a_part_is_where_the_query_writes_it() {
        let query = "(a = 1) or b + c = 2";
        let of = part_of(query);
        let text = |of: &Part| {
            query
                .get(of.at.start..of.at.end)
                .unwrap_or_default()
                .to_owned()
        };
        assert_eq!(text(&of), query);
        let Says::Any(parts) = &of.says else {
            panic!("{of:?}");
        };
        assert_eq!(text(&parts[0]), "a = 1");
        let Says::Compare(sum, ..) = &parts[1].says else {
            panic!("{of:?}");
        };
        assert_eq!(text(sum), "b + c");
    }

    /// The levels around a part are counted, so that no module is too deep.
    #[test]
    fn what_is_too_deep_or_too_large_is_a_box() {
        let deep = |levels: usize| {
            let query = format!("{}a{}", "abs(".repeat(levels), ")".repeat(levels));
            format!("{:?}", part_of(&query)).contains("Other(Deep)")
        };
        assert!(!deep(12));
        assert!(deep(13));

        let fields = |of: usize| {
            let names: Vec<String> = (0..of).map(|n| format!("f{n}")).collect();
            let values = vec!["1"; 100].join(", ");
            part_of(&format!("any({}) in ({values})", names.join(", "))).says
        };
        assert!(matches!(fields(100), Says::Compare(..)));
        assert_eq!(fields(101), Says::Other(Form::Each));
        // An expression is written once.
        assert_eq!(say(&part_of("any(a, b) = c + 1")), "Other(Each)");
        assert_ne!(say(&part_of("any(a) = c + 1")), "Other(Each)");
    }
}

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
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};

/// How many levels of a module may be around a part. A debug build reads a module
/// with some 30 kB of stack for each, and a thread may have 1 MB.
const MOST_LEVELS: u32 = 20;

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
    /// A form that a module does not say, by the name of its box.
    Other(Form),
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
    /// `('a', 'b')`: each, and where it is.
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
    part(of, MOST_LEVELS)
}

/// Where a node is.
fn spanned(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The expression inside any parentheses.
fn strip(mut of: ast::Expr) -> ast::Expr {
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
fn part(of: &ast::Expr, levels: u32) -> Part {
    let of = strip(of.clone());
    let at = spanned(of.syntax());
    Part {
        at,
        says: says(&of, at, levels).unwrap_or(Says::Other(Form::Broken)),
    }
}

/// `None` where the tree has not what the form has.
fn says(of: &ast::Expr, at: ByteSpan, levels: u32) -> Option<Says> {
    // What is around a part, in levels of the module; a part that has none left is
    // deep.
    let below = |cost: u32| levels.checked_sub(cost);
    let boxed = |of: &ast::Expr, levels: u32| Box::new(part(of, levels));
    let deep = Some(Says::Other(Form::Deep));
    Some(match of {
        ast::Expr::AndExpr(_) | ast::Expr::OrExpr(_) => {
            let and = matches!(of, ast::Expr::AndExpr(_));
            let parts = chain(of);
            // As a value, `a || b` reads each twice.
            let cost = if and || parts.iter().all(is_predicate) {
                2
            } else {
                4
            };
            let Some(levels) = below(cost) else {
                return deep;
            };
            let parts = parts.iter().map(|of| part(of, levels)).collect();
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
                    let Some(levels) = below(2) else { return deep };
                    Says::Not(boxed(&operand, levels))
                }
                K::MINUS => {
                    if let ast::Expr::Literal(lit) = &operand
                        && let Some(Literal::Number(digits)) = literal(lit)
                        && !digits.starts_with('-')
                    {
                        return Some(Says::Literal(Literal::Number(format!("-{digits}"))));
                    }
                    let Some(levels) = below(5) else { return deep };
                    Says::Minus(boxed(&operand, levels))
                }
                _ => return None,
            }
        }
        ast::Expr::AddExpr(_) | ast::Expr::MulExpr(_) => return math(of, at, levels),
        ast::Expr::Comparison(of) => {
            let Some(levels) = below(2) else { return deep };
            return compare(of, levels);
        }
        ast::Expr::TernaryExpr(of) => {
            let Some(levels) = below(2) else { return deep };
            Says::Choose(
                boxed(&of.condition()?, levels),
                boxed(&of.then_branch()?, levels),
                boxed(&of.else_branch()?, levels),
            )
        }
        ast::Expr::FieldSet(of) => {
            let all = of.function()?.kind() == K::ALL_KW;
            let mut fields = Vec::new();
            for arg in of.field_args() {
                let ast::FieldArg::Field(field) = arg else {
                    return Some(Says::Other(Form::Each));
                };
                fields.push(Part {
                    at: spanned(field.syntax()),
                    says: field_says(&field),
                });
            }
            Says::Each(all, fields)
        }
        ast::Expr::Call(of) => return call(of, levels),
        ast::Expr::MethodCall(of) => return method(of, at, levels),
        ast::Expr::Field(of) => field_says(of),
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
fn math(of: &ast::Expr, at: ByteSpan, levels: u32) -> Option<Says> {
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
    // Each operator is around what is before it: a `+` of no known text four times,
    // since it reads that twice.
    let text = |of: &ast::Expr| {
        matches!(strip(of.clone()), ast::Expr::Literal(of)
            if matches!(literal(&of), Some(Literal::Text(_))))
    };
    let mut joined = text(first);
    let mut around: u32 = 6;
    for (sign, part) in signs.iter().zip(rest) {
        joined |= text(part);
        let cost = if *sign == Math::Plus && !joined { 4 } else { 1 };
        around = around.saturating_add(cost);
    }
    let Some(levels) = levels.checked_sub(around) else {
        return Some(Says::Other(Form::Deep));
    };
    let mut made = part(first, levels);
    let from = at.start;
    for (sign, next) in signs.into_iter().zip(rest) {
        let next = part(next, levels);
        made = Part {
            at: ByteSpan::new(from, next.at.end),
            says: Says::Math(Box::new(made), sign, Box::new(next)),
        };
    }
    Some(made.says)
}

fn compare(of: &ast::Comparison, levels: u32) -> Option<Says> {
    let left = Box::new(part(&of.lhs()?, levels));
    let against = match of.rhs()? {
        ast::Operand::List(list) => {
            let mut values = Vec::new();
            for one in list.literals() {
                values.push((literal(&one)?, spanned(one.syntax())));
            }
            Against::List(values)
        }
        ast::Operand::Expr(of) => Against::Part(Box::new(part(&of, levels))),
    };
    let token = of.operator()?;
    let sign = match (token.kind(), of.not_token().is_some()) {
        (K::LEGACY_OPERATOR, _) => Sign::Legacy,
        (K::EQ_ANYCASE, _) => Sign::EqAnycase,
        (K::IN_KW, true) if matches!(&against, Against::List(of) if of.len() == 1) => Sign::NotIn,
        (_, true) => Sign::Not,
        (_, false) => sign(&token),
    };
    Some(Says::Compare(left, sign, against))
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
fn function(name: &str) -> Function {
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
const fn around(of: Function) -> u32 {
    match of {
        Function::Min | Function::Max | Function::Number | Function::Bool => 4,
        Function::IsEmpty
        | Function::IsBlank
        | Function::IsIp
        | Function::IsIpv4
        | Function::IsIpv6
        | Function::InSubnet
        | Function::IsRfc1918
        | Function::IsRfc4193 => 3,
        _ => 1,
    }
}

fn call(of: &ast::Call, levels: u32) -> Option<Says> {
    let token = of.name()?;
    let written = token.text();
    let list = of.arg_list();
    if let Some(receiver) = of.receiver() {
        let name = written.trim_start_matches('.').to_ascii_lowercase();
        return called(name, list, levels, |levels| {
            Some(part(&ast::Expr::Call(receiver), levels))
        });
    }
    if let Some((field, function)) = written.rsplit_once('.')
        && Catalog::cached().functions_named(function).next().is_some()
    {
        let from = usize::from(token.text_range().start());
        let on = Part {
            at: ByteSpan::new(from, from + field.len()),
            says: Says::Field(unescape(field)),
        };
        return called(function.to_ascii_lowercase(), list, levels, |_| Some(on));
    }
    called(written.to_ascii_lowercase(), list, levels, |_| None)
}

/// A call of a function: what it is called on is its first argument.
fn called(
    name: String,
    list: Option<ast::ArgList>,
    levels: u32,
    on: impl FnOnce(u32) -> Option<Part>,
) -> Option<Says> {
    let function = function(&name);
    let Some(levels) = levels.checked_sub(around(function)) else {
        return Some(Says::Other(Form::Deep));
    };
    let mut args: Vec<Part> = on(levels).into_iter().collect();
    if let Some(list) = list {
        if list.where_clauses().next().is_some() {
            return Some(Says::Other(Form::Where));
        }
        args.extend(list.exprs().map(|of| part(&of, levels)));
    }
    Some(Says::Call(function, name, args))
}

/// `receiver.name(…)`, or without arguments a path into the value.
fn method(of: &ast::MethodCall, at: ByteSpan, levels: u32) -> Option<Says> {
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
        return Some(Says::Path(Box::new(part(&receiver, levels)), keys));
    };
    // `tags[*].name.len()`: the path before the method is the field's.
    let Some((path, function)) = written.rsplit_once('.') else {
        return called(written.to_ascii_lowercase(), Some(list), levels, |levels| {
            Some(part(&receiver, levels))
        });
    };
    let field = match strip(receiver) {
        ast::Expr::Field(field) => field_name(&field),
        _ => None,
    };
    let Some(field) = field else {
        return Some(Says::Other(Form::Method));
    };
    let on = Part {
        at: ByteSpan::new(at.start, usize::from(name.text_range().end())),
        says: Says::Field(format!("{field}.{}", unescape(path))),
    };
    called(function.to_ascii_lowercase(), Some(list), levels, |_| {
        Some(on)
    })
}

fn field_says(of: &ast::Field) -> Says {
    field_name(of).map_or(Says::Refused, Says::Field)
}

/// The column a field names: `resources[*].name` is `resources.name`. `None` for
/// what SentinelOne refuses: a backtick, an index or a key in brackets, and a
/// key in quotes.
fn field_name(of: &ast::Field) -> Option<String> {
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
fn literal(of: &ast::Literal) -> Option<Literal> {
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
fn unquote(token: &SyntaxToken) -> Option<String> {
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
fn unescape(of: &str) -> String {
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

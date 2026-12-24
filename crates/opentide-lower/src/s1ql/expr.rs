//! The filter's expressions: a predicate or a value of each node, the same for
//! a rule body and a hunt.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use std::collections::{HashMap, HashSet};

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, SyntaxNode, ast, catalog::Catalog};
use rowan::NodeOrToken;

use crate::form::{Argument, Boxed, Constant, Op, Predicate, Term, Why};
use crate::session::Session;
use crate::words::{Dir, Truth};

use super::call::Windows;
use super::group::Grouping;
use super::literal::{Lit, literal, unescape};

/// The levels of expression that are lowered; what is deeper is a box. It bounds
/// the recursion here.
pub(super) const DEEPEST_EXPR: u32 = 20;

/// The most parts of a module inside one another that an expression becomes;
/// what nests more is a box. A debug build reads a module with some 30 kB of
/// stack for each level, and a thread may have 1 MB.
const MOST_NESTED: usize = 22;

/// The largest value that is written a second time.
pub(super) const MOST_COPIED: usize = 48;

/// What arithmetic and an aggregate give where there is no number. The module
/// has no such number, and a null is something else: `NaN` is there, and is
/// counted.
pub(super) const NAN: &str = "NaN";

/// What an expression is read as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ctx {
    /// A filter: a bare field or literal searches `message` for its text.
    Filter,
    /// A value: a bare field is its value.
    Value,
}

/// What a value is known to be.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Number,
    Text,
    Bool,
    Time,
    List,
}

/// What the stages a pipeline has passed say of a name.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one fact of its own about the stages passed"
)]
pub(super) struct Scope {
    /// A stage made the columns: no name is an event's field any more.
    pub fresh: bool,
    /// The names a stage defined.
    pub defined: HashSet<String>,
    /// Those of them that a `let` only copied from a field of the event, which
    /// a quoted number is converted for as it is for the field.
    pub copied: HashSet<String>,
    /// A stage has passed: this is not the initial filter.
    pub piped: bool,
    /// `== null` is accepted here.
    pub nulls: bool,
    /// A `group`, `sort` or `limit` has passed.
    pub capped: bool,
    /// What a column that a stage made is known to hold.
    pub kinds: HashMap<String, Kind>,
    /// The order of the table: each key, whether it descends.
    pub order: Vec<(Term, Dir)>,
    /// A `sort` set that order.
    pub sorted: bool,
}

impl Scope {
    /// Whether a name is the event's own field.
    pub fn raw(&self, name: &str) -> bool {
        !self.fresh && !self.defined.contains(name)
    }
}

/// One lowering of a query's expressions.
pub(super) struct Lower<'q> {
    pub session: Session<'q>,
    pub query: &'q str,
    /// Whether the query is a hunt.
    pub search: bool,
    pub scope: Scope,
    pub depth: u32,
    /// How many pipelines this one is inside of.
    pub nesting: u32,
    /// The parameters of the function being lowered.
    pub params: Vec<String>,
    /// What the same `let` has assigned so far, by name.
    pub assigned: HashMap<String, Term>,
    /// The aggregates of the `group` whose value is being lowered.
    pub grouping: Option<Grouping>,
    /// The aggregates over the whole table of the stage being lowered.
    pub windows: Option<Windows>,
    /// Inside an aggregate's argument, where a quoted number stays a text.
    pub strict: bool,
    /// The query has `nolimit`, which raises the limits.
    pub nolimit: bool,
}

/// Where a node is.
pub(super) fn spanned(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The expression inside any parentheses.
pub(super) fn strip(mut of: ast::Expr) -> ast::Expr {
    while let ast::Expr::ParenExpr(paren) = &of {
        let Some(inner) = paren.expr() else { break };
        of = inner;
    }
    of
}

/// What the sum of two values is known to be: a text where one is, a number
/// where both are, a time being one.
fn plus(one: Option<Kind>, other: Option<Kind>) -> Option<Kind> {
    let number = |kind| matches!(kind, Some(Kind::Number | Kind::Time));
    if one == Some(Kind::Text) || other == Some(Kind::Text) {
        Some(Kind::Text)
    } else {
        (number(one) && number(other)).then_some(Kind::Number)
    }
}

/// Whether a prefix is `!` or `not`.
pub(super) fn negates(of: &ast::PrefixExpr) -> bool {
    of.operator()
        .is_some_and(|op| matches!(op.kind(), SyntaxKind::BANG | SyntaxKind::NOT_KW))
}

/// The operands of a chain of one connective, whatever its parentheses, in the
/// order written.
pub(super) fn operands(of: &ast::Expr) -> Vec<ast::Expr> {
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

/// Whether an expression is a predicate by itself, so that its value is true or
/// false.
pub(super) fn is_predicate(of: &ast::Expr) -> bool {
    match strip(of.clone()) {
        ast::Expr::AndExpr(_) | ast::Expr::Comparison(_) | ast::Expr::RegexShorthand(_) => true,
        ast::Expr::PrefixExpr(prefix) => negates(&prefix),
        _ => false,
    }
}

impl<'q> Lower<'q> {
    pub fn new(session: Session<'q>, query: &'q str, search: bool) -> Self {
        Self {
            session,
            query,
            search,
            scope: Scope::default(),
            depth: 0,
            nesting: 0,
            params: Vec::new(),
            assigned: HashMap::new(),
            grouping: None,
            windows: None,
            strict: false,
            nolimit: false,
        }
    }

    pub fn term_at(&self, of: Term, at: ByteSpan) -> Term {
        of.at(self.session.place(at), self.session.via())
    }

    pub fn pred_at(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.session.place(at), self.session.via())
    }

    pub fn text_of(&self, at: ByteSpan) -> &str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    /// A box for what is at a place: its only argument is the text.
    pub fn box_term(&mut self, name: &str, why: Why, at: ByteSpan) -> Term {
        let args = vec![Argument::Of(Term::text(self.text_of(at)))];
        self.term_at(Term::boxed(Boxed::new(name, why, args)), at)
    }

    pub fn box_pred(&mut self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let of = self.box_term(name, why, at);
        self.pred_at(Predicate::truth(of), at)
    }

    /// A constant predicate that stands for a part of the query, whose inner
    /// parts are then not in the module.
    pub fn never(&mut self, of: &SyntaxNode, because: &'static str) -> Predicate {
        let at = spanned(of);
        if of.descendants().skip(1).any(|inner| {
            matches!(
                inner.kind(),
                SyntaxKind::AND_EXPR | SyntaxKind::OR_EXPR | SyntaxKind::PREFIX_EXPR
            )
        }) {
            self.session.leave_out(at, because);
        }
        self.pred_at(Predicate::literal(Truth::False), at)
    }

    /// Whether a value can be `NaN`: it says so, or it is a column that a stage
    /// made and that is not known to be something else.
    pub fn maybe_nan(&self, of: &Term) -> bool {
        let mut open = vec![of.draft()];
        while let Some(next) = open.pop() {
            match &next.kind {
                opentide_mir::Kind::List(items) => open.extend(items),
                opentide_mir::Kind::Object(members) => {
                    for (key, value) in members {
                        match (key.as_str(), &value.kind) {
                            ("const", opentide_mir::Kind::Str(text)) if text == NAN => return true,
                            ("field", opentide_mir::Kind::Str(name)) => {
                                let kind = self.scope.kinds.get(name);
                                let number = matches!(kind, None | Some(Kind::Number));
                                if !self.scope.raw(name) && number {
                                    return true;
                                }
                            }
                            _ => open.push(value),
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// A value, or `NaN` where there is none.
    pub fn or_nan(&mut self, of: Term, at: ByteSpan) -> Term {
        if of.as_constant().is_some() {
            return of;
        }
        let nan = self.term_at(Term::text(NAN), at);
        self.term_at(Term::call("coalesce", vec![of, nan]), at)
    }

    /// A value read as a condition: null, false, 0, NaN and an empty text are
    /// not true.
    pub fn truthy(&mut self, of: Term, at: ByteSpan) -> Predicate {
        let mut falsy = vec![
            Constant::Text(String::new()),
            Constant::Int(0),
            Constant::Bool(false),
        ];
        if self.maybe_nan(&of) {
            falsy.push(Constant::Text(NAN.to_owned()));
        }
        let falsy = falsy
            .into_iter()
            .map(|of| self.term_at(Term::constant(of), at))
            .collect();
        let test = Predicate::test(of, Op::Eq(None), falsy, Truth::False).negated();
        self.pred_at(test, at)
    }

    /// An expression as a condition.
    pub fn pred(&mut self, of: &ast::Expr, ctx: Ctx) -> Predicate {
        let of = strip(of.clone());
        let at = spanned(of.syntax());
        if self.depth >= DEEPEST_EXPR {
            return self.box_pred("nesting", Why::Unsupported, at);
        }
        self.depth += 1;
        let made = match &of {
            ast::Expr::AndExpr(_) | ast::Expr::OrExpr(_) => self.connective(&of, ctx, at),
            ast::Expr::PrefixExpr(prefix) if negates(prefix) => self.negation(prefix, ctx, at),
            ast::Expr::Comparison(comparison) => self.compare(comparison, ctx, at),
            ast::Expr::Call(call) => self.call_pred(call, at),
            ast::Expr::Field(_) | ast::Expr::Literal(_) if ctx == Ctx::Filter => self.bare(&of, at),
            ast::Expr::RegexShorthand(regex) => self.shorthand(regex, at),
            ast::Expr::AllFields(_) => self.box_pred("*", Why::Closed, at),
            ast::Expr::ShortcutField(_) => {
                let name = self.text_of(at).to_owned();
                self.box_pred(&name, Why::Closed, at)
            }
            ast::Expr::FieldSet(_) => self.box_pred("any", Why::Closed, at),
            ast::Expr::Lambda(_) => self.box_pred("func", Why::Unsupported, at),
            ast::Expr::Subquery(_) => self.box_pred("subquery", Why::Unsupported, at),
            _ => {
                let value = self.value(&of);
                self.truthy(value, at)
            }
        };
        self.depth -= 1;
        if nested(made.draft()) > MOST_NESTED {
            return self.box_pred("nesting", Why::Unsupported, at);
        }
        made
    }

    fn connective(&mut self, of: &ast::Expr, ctx: Ctx, at: ByteSpan) -> Predicate {
        let parts = operands(of);
        let made = parts.iter().map(|part| self.pred(part, ctx)).collect();
        let made = if of.syntax().kind() == SyntaxKind::AND_EXPR {
            Predicate::all(made)
        } else {
            Predicate::some_of(made)
        };
        self.pred_at(made, at)
    }

    /// `not`, which is two-valued: of what is settled.
    fn negation(&mut self, of: &ast::PrefixExpr, ctx: Ctx, at: ByteSpan) -> Predicate {
        let Some(operand) = of.operand().map(strip) else {
            return self.box_pred("!", Why::Unsupported, at);
        };
        let below = spanned(operand.syntax());
        // A negation is two levels of the module.
        self.depth += 1;
        let inner = self.pred(&operand, ctx);
        self.depth -= 1;
        let settled = self.pred_at(Predicate::settle(inner), below);
        self.pred_at(Predicate::not(settled), at)
    }

    /// A field or a literal that stands alone in a filter: a search of
    /// `message` for its text.
    fn bare(&mut self, of: &ast::Expr, at: ByteSpan) -> Predicate {
        let text = match of {
            ast::Expr::Field(field) => field_name(field),
            ast::Expr::Literal(lit) => match literal(lit) {
                Some(Lit::Text(text)) => Some(text),
                Some(Lit::Int(_) | Lit::Real(_)) => Some(self.text_of(at).to_owned()),
                _ => None,
            },
            _ => None,
        };
        match text {
            Some(text) => self.search_message(&text, at),
            None => {
                let name = self.text_of(at).to_owned();
                self.box_pred(&name, Why::Closed, at)
            }
        }
    }

    /// An expression as a value. A time is a number of nanoseconds, as it is in
    /// SentinelOne.
    pub fn value(&mut self, of: &ast::Expr) -> Term {
        let time = self.kind_of(of) == Some(Kind::Time);
        let made = self.kept(of);
        if time {
            self.nanoseconds(made, spanned(of.syntax()))
        } else {
            made
        }
    }

    /// A time as the number SentinelOne has for it.
    pub fn nanoseconds(&mut self, of: Term, at: ByteSpan) -> Term {
        let number = Term::call("cast", vec![of])
            .with("to", "int")
            .with("unit", "1ns");
        self.term_at(number, at)
    }

    /// An expression as a value that keeps a time a time: what only copies it,
    /// orders by it, or compares it with another time.
    pub fn kept(&mut self, of: &ast::Expr) -> Term {
        let of = strip(of.clone());
        let at = spanned(of.syntax());
        if self.depth >= DEEPEST_EXPR {
            return self.box_term("nesting", Why::Unsupported, at);
        }
        if is_predicate(&of) {
            let made = self.pred(&of, Ctx::Value);
            return self.term_at(Term::bool(made), at);
        }
        self.depth += 1;
        let made = match &of {
            ast::Expr::OrExpr(_) => self.first_truthy(&of, at),
            ast::Expr::PrefixExpr(prefix) => self.signed(prefix, at),
            ast::Expr::Field(field) => self.column(field, at),
            ast::Expr::Literal(lit) => self.constant(lit, at),
            ast::Expr::Call(call) => self.call_value(call, at),
            ast::Expr::MethodCall(call) => self.method_value(call, at),
            ast::Expr::TernaryExpr(ternary) => self.ternary(ternary, at),
            ast::Expr::AddExpr(_) | ast::Expr::MulExpr(_) => self.arithmetic(&of, at),
            ast::Expr::AllFields(_) => self.box_term("*", Why::Closed, at),
            ast::Expr::ShortcutField(_) | ast::Expr::FieldSet(_) => {
                let name = self.text_of(at).to_owned();
                self.box_term(&name, Why::Closed, at)
            }
            _ => self.box_term("expression", Why::Unsupported, at),
        };
        self.depth -= 1;
        if nested(made.draft()) > MOST_NESTED {
            return self.box_term("nesting", Why::Unsupported, at);
        }
        made
    }

    /// `a || b` as a value: the first that is true, else the last.
    fn first_truthy(&mut self, of: &ast::Expr, at: ByteSpan) -> Term {
        let parts = operands(of);
        if parts.iter().all(is_predicate) {
            let made = self.connective(of, Ctx::Value, at);
            return self.term_at(Term::bool(made), at);
        }
        let mut conditions = Vec::new();
        let mut values = Vec::new();
        for part in &parts {
            let below = spanned(part.syntax());
            if is_predicate(part) {
                let condition = self.pred(part, Ctx::Value);
                // It is written three times.
                if size(condition.draft()) > MOST_COPIED {
                    return self.box_term("||", Why::Unsupported, at);
                }
                values.push(self.term_at(Term::bool(condition.again()), below));
                conditions.push(condition);
            } else {
                let value = self.value(part);
                // The value is written twice, and one of these may hold another.
                if size(value.draft()) > MOST_COPIED {
                    return self.box_term("||", Why::Unsupported, at);
                }
                conditions.push(self.truthy(value.again(), below));
                values.push(value);
            }
        }
        let last = values.pop();
        let cases = conditions
            .iter()
            .zip(values)
            .map(|(when, then)| (when.again(), then))
            .collect();
        let chosen = Term::choose(cases, last.as_ref().map(Term::again));
        let chosen = self.term_at(chosen, at);
        let any = self.pred_at(Predicate::some_of(conditions), at);
        let made = Term::choose(vec![(any, chosen)], last);
        self.term_at(made, at)
    }

    /// `-x`, `+x`.
    fn signed(&mut self, of: &ast::PrefixExpr, at: ByteSpan) -> Term {
        let Some(operand) = of.operand().map(strip) else {
            return self.box_term("-", Why::Unsupported, at);
        };
        if of
            .operator()
            .is_some_and(|op| op.kind() == SyntaxKind::PLUS)
        {
            return self.value(&operand);
        }
        if let ast::Expr::Literal(lit) = &operand {
            match literal(lit) {
                Some(Lit::Int(n)) => {
                    if let Some(n) = n.checked_neg() {
                        return self.term_at(Term::constant(Constant::Int(n)), at);
                    }
                }
                Some(Lit::Real(x)) => {
                    return self.term_at(Term::constant(Constant::Real(-x)), at);
                }
                _ => {}
            }
        }
        let zero = self.term_at(Term::constant(Constant::Int(0)), at);
        let kind = self.number_kind(&operand);
        let value = self.number(&operand);
        let Some(value) = self.only_number(value, kind, at) else {
            return self.box_term("-", Why::Unsupported, at);
        };
        let made = self.term_at(Term::call("subtract", vec![zero, value]), at);
        self.or_nan(made, at)
    }

    /// The column a field reads, or the parameter of a function it names.
    pub fn column(&mut self, of: &ast::Field, at: ByteSpan) -> Term {
        let Some(name) = field_name(of) else {
            let text = self.text_of(at).to_owned();
            return self.box_term(&text, Why::Closed, at);
        };
        if self.params.contains(&name) {
            return self.term_at(Term::element(&name), at);
        }
        let column = self.column_name(&name);
        let mut read = self.term_at(Term::field(&column, None), at);
        let assigned = self.assigned.get(&name).map(Term::again);
        if assigned.is_some() && self.held(&name) == Some(Kind::Time) {
            read = self.nanoseconds(read, at);
        }
        match assigned {
            // No page says whether a `let` reads what it has just assigned.
            Some(assigned) if size(assigned.draft()) <= MOST_COPIED => {
                let why = self.session.profile.unknown("same-command-name");
                self.term_at(Term::open(&why, read, assigned), at)
            }
            Some(_) => self.box_term(&name, Why::Unsupported, at),
            None => read,
        }
    }

    /// The column a name reads: an event's `timestamp` is its time.
    pub fn column_name(&self, name: &str) -> String {
        if name == "timestamp" && self.scope.raw(name) {
            "$time".to_owned()
        } else {
            name.to_owned()
        }
    }

    pub fn constant(&mut self, of: &ast::Literal, at: ByteSpan) -> Term {
        match literal(of) {
            Some(lit) => self.term_at(Term::constant(lit.constant()), at),
            None => self.box_term("number", Why::Unsupported, at),
        }
    }

    fn ternary(&mut self, of: &ast::TernaryExpr, at: ByteSpan) -> Term {
        let (Some(condition), Some(then), Some(otherwise)) =
            (of.condition(), of.then_branch(), of.else_branch())
        else {
            return self.box_term("?", Why::Unsupported, at);
        };
        let condition = self.pred(&condition, Ctx::Value);
        let then = self.value(&then);
        let otherwise = self.value(&otherwise);
        self.term_at(Term::choose(vec![(condition, then)], Some(otherwise)), at)
    }

    /// What a column or an event's field is known to hold.
    pub fn held(&self, name: &str) -> Option<Kind> {
        if !self.scope.raw(name) {
            return self.scope.kinds.get(name).copied();
        }
        match Catalog::cached().field(name)?.ty.as_str() {
            "number" => Some(Kind::Number),
            "string" => Some(Kind::Text),
            "boolean" => Some(Kind::Bool),
            "timestamp" if name == "timestamp" => Some(Kind::Time),
            _ => None,
        }
    }

    /// What an expression is known to give.
    pub fn kind_of(&self, of: &ast::Expr) -> Option<Kind> {
        self.kind_within(of, DEEPEST_EXPR)
    }

    /// The same, of an expression that so many more levels are read of.
    pub fn kind_within(&self, of: &ast::Expr, levels: u32) -> Option<Kind> {
        let levels = levels.checked_sub(1)?;
        let of = strip(of.clone());
        if is_predicate(&of) {
            return Some(Kind::Bool);
        }
        match &of {
            ast::Expr::Literal(lit) => match literal(lit)? {
                Lit::Text(_) => Some(Kind::Text),
                Lit::Int(_) | Lit::Real(_) => Some(Kind::Number),
                Lit::Bool(_) => Some(Kind::Bool),
                Lit::Null => None,
            },
            ast::Expr::Field(field) => {
                let name = field_name(field)?;
                if self.params.contains(&name) {
                    return None;
                }
                if self.assigned.contains_key(&name) {
                    return None;
                }
                self.held(&name)
            }
            ast::Expr::MulExpr(_) => Some(Kind::Number),
            ast::Expr::AddExpr(add) => {
                let minus = |of: &SyntaxNode| {
                    let mut tokens = of.children_with_tokens();
                    tokens.any(|token| token.kind() == SyntaxKind::MINUS)
                };
                let mut kinds = add.exprs().map(|of| self.kind_within(&of, levels));
                if minus(add.syntax()) {
                    // What a text and a number give after a `-` is not looked at.
                    let number = |kind| matches!(kind, Some(Kind::Number | Kind::Time));
                    return kinds.all(number).then_some(Kind::Number);
                }
                kinds.reduce(plus)?
            }
            ast::Expr::Call(call) => self.kind_of_called(call, levels),
            ast::Expr::MethodCall(call) => super::call::kind_of_method(call),
            _ => None,
        }
    }
}

/// How many objects are inside one another at the deepest.
fn nested(of: &crate::form::Json) -> usize {
    let mut most = 0;
    let mut open = vec![(of, 0)];
    while let Some((next, above)) = open.pop() {
        match &next.kind {
            opentide_mir::Kind::List(items) => open.extend(items.iter().map(|v| (v, above))),
            opentide_mir::Kind::Object(members) => {
                most = most.max(above + 1);
                open.extend(members.iter().map(|(_, v)| (v, above + 1)));
            }
            _ => {}
        }
    }
    most
}

/// How many values a value holds.
pub(super) fn size(of: &crate::form::Json) -> usize {
    let mut count = 0;
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        count += 1;
        match &next.kind {
            opentide_mir::Kind::List(items) => open.extend(items),
            opentide_mir::Kind::Object(members) => open.extend(members.iter().map(|(_, v)| v)),
            _ => {}
        }
    }
    count
}

/// The column a field names: `resources[*].name` is `resources.name`. `None` for
/// what SentinelOne refuses: a backtick, an index or a key in brackets, and a
/// key in quotes.
pub(super) fn field_name(of: &ast::Field) -> Option<String> {
    if of.name()?.kind() == SyntaxKind::BACKTICK_NAME {
        return None;
    }
    let mut name = String::new();
    for child in of.syntax().children_with_tokens() {
        match child {
            NodeOrToken::Token(token) if token.kind() == SyntaxKind::IDENT => {
                name.push_str(&unescape(token.text()));
            }
            NodeOrToken::Node(node) => {
                if let Some(accessor) = ast::Accessor::cast(node.clone()) {
                    if accessor.key()?.kind() != SyntaxKind::STAR {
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
    (!name.ends_with('.')).then_some(name)
}

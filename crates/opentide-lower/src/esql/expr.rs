//! ES|QL's expressions and conditions.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

use std::collections::HashMap;
use std::net::Ipv4Addr;

use opentide_core::ByteSpan;
use opentide_esql::reading::{name, string_value};
use opentide_esql::{Catalog, SyntaxKind as K, SyntaxNode};
use opentide_mir::Kind as Is;

use super::value::{
    DAY, Length, Ty, Val, address, digits_of, java_format, length, length_of, network, number,
    stored, versioned,
};
use crate::form::{
    Aggregate, Argument, Boxed, Constant, Duration, Json, Op, Predicate, Term, Unknown, Why, copy,
    list, under,
};
use crate::profile::{Given, Lowers, Signature, asks};
use crate::seal::Connective;
use crate::session::Session;
use crate::texts::address::every_ipv4;
use crate::texts::time::instant;
use crate::words::{
    Case, Depends, Dialect, Elements, OnFailure, Repeats, Span, Truth, Wildcards, WordPart,
};
use crate::{kuery, lucene};

/// A column of the query: the module's name for it, and what is known of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Column {
    /// Its name in the module's rows.
    pub stored: String,
    /// Its type.
    pub ty: Ty,
    /// Whether it never holds a list.
    pub one: bool,
}

impl Column {
    /// One that the query made, under its own name.
    pub fn made(name: &str, ty: Ty, one: bool) -> Self {
        Self {
            stored: stored(name),
            ty,
            one,
        }
    }
}

/// The columns at one point of a pipeline.
#[derive(Debug, Clone, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one thing the engine knows, and all mix"
)]
pub struct Env {
    /// Those with a name the query has given or read.
    pub columns: HashMap<String, Column>,
    /// Whether the index may have others.
    pub open: bool,
    /// Whether these are fields of ECS.
    pub ecs: bool,
    /// Whether `@timestamp` is still the event's.
    pub clock: bool,
    /// Whether the rows are those of time series, not aggregated yet.
    pub series: bool,
}

impl Env {
    /// A column.
    pub fn column(&self, name: &str) -> Column {
        if let Some(column) = self.columns.get(name) {
            return column.clone();
        }
        if self.clock && name == "@timestamp" {
            return Column {
                stored: "$time".to_owned(),
                ty: Ty::Time,
                one: true,
            };
        }
        let known = (self.open && self.ecs)
            .then(|| opentide_ecs::field(name))
            .flatten();
        Column::made(
            name,
            known.map_or(Ty::Unknown, |field| Ty::mapped(&field.type_name)),
            false,
        )
    }
}

/// How the values of a column are ranked.
pub enum Rank {
    /// By their own order.
    Own,
    /// As addresses or versions, which no node does.
    Other,
    /// One or the other: the index mapping says which.
    Open(Unknown),
}

impl Rank {
    /// What goes by the values' own order, or the box that stands for it.
    pub fn choose(&self, own: Term, boxed: Term) -> Term {
        match self {
            Self::Own => own,
            Self::Other => boxed,
            Self::Open(why) => Term::open(why, own, boxed),
        }
    }
}

/// The aggregates of one `STATS`, while its expressions are read.
pub struct Aggs {
    /// Those found so far.
    pub made: Vec<Aggregate>,
    /// The columns they read; an expression around them reads the keys.
    pub env: Env,
    /// The condition of the one being read.
    pub only: Option<Predicate>,
    /// The keys: the text of each, its name and what is known of it.
    pub keys: Vec<(String, Column)>,
}

/// One lowering of an ES|QL query.
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one thing the engine knows, and all mix"
)]
pub struct Lower<'q> {
    /// The draft.
    pub s: Session<'q>,
    /// The query.
    pub text: &'q str,
    /// The columns here.
    pub env: Env,
    /// Where aggregates go.
    pub aggs: Option<Box<Aggs>>,
    /// A number for each name of the module's own.
    pub named: usize,
    /// Whether it computes with numbers of 32 bits, or may.
    pub narrow: bool,
    /// The columns of the module's own that later stages read.
    pub carried: Vec<String>,
    /// The most rows the end of a query without a `LIMIT` keeps.
    pub last_cut: u32,
    /// Whether it reads a condition that chooses rows.
    pub choosing: bool,
    /// Whether the comparison it reads is one of several of one operand, which
    /// the engine reads as one `IN`.
    pub several: bool,
    /// Whether the condition it reads next stands right under a `NOT`.
    pub under_not: bool,
}

/// Where a node is, without the space around it.
pub fn at(node: &SyntaxNode) -> ByteSpan {
    let of = node.text_range();
    ByteSpan::new(usize::from(of.start()), usize::from(of.end()))
}

/// The nodes in a node.
pub fn inside(node: &SyntaxNode) -> Vec<SyntaxNode> {
    node.children().collect()
}

/// Whether a node has a token of a kind.
pub fn has(node: &SyntaxNode, kind: K) -> bool {
    node.children_with_tokens().any(|c| c.kind() == kind)
}

/// What parentheses hold.
pub fn bare(node: &SyntaxNode) -> SyntaxNode {
    let mut node = node.clone();
    // A `+` before a value is that value.
    while node.kind() == K::PARENTHESIZED_EXPRESSION
        || node.kind() == K::UNARY_EXPRESSION && !has(&node, K::MINUS)
    {
        match node.children().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

/// The parts of a chain of one connective, whatever its parentheses.
pub fn chain(node: &SyntaxNode, kind: K) -> Vec<SyntaxNode> {
    let mut out = Vec::new();
    let mut stack: Vec<SyntaxNode> = inside(node);
    stack.reverse();
    while let Some(part) = stack.pop() {
        let part = bare(&part);
        if part.kind() == kind {
            stack.extend(inside(&part).into_iter().rev());
        } else {
            out.push(part);
        }
    }
    out
}

/// Tells the session of every connective in a tree.
pub fn connectives(s: &mut Session<'_>, root: &SyntaxNode) {
    for node in root.descendants() {
        let what = match node.kind() {
            K::AND_EXPRESSION => Connective::All,
            K::OR_EXPRESSION => Connective::Any,
            K::NOT_EXPRESSION => {
                let of: Vec<_> = inside(&node).iter().map(|n| at(&bare(n))).collect();
                s.connective(at(&node), Connective::Not, &of);
                continue;
            }
            _ => continue,
        };
        let mut above = node.parent();
        while let Some(parent) = &above {
            if parent.kind() != K::PARENTHESIZED_EXPRESSION {
                break;
            }
            above = parent.parent();
        }
        if above.is_some_and(|parent| parent.kind() == node.kind()) {
            continue;
        }
        let of: Vec<_> = chain(&node, node.kind()).iter().map(at).collect();
        s.connective(at(&node), what, &of);
    }
}

fn constant(of: Constant, ty: Ty) -> Val {
    Val::one(Term::constant(of), ty)
}

fn whole(n: i64) -> Term {
    Term::constant(Constant::Int(n))
}

fn chars(name: &str, args: Vec<Term>) -> Term {
    Term::call(name, args).with("unit", "char")
}

/// A box of a call that nothing but its arguments decides.
pub fn pure(name: &str, args: Vec<Term>) -> Boxed {
    let mut of = Boxed::new(
        name,
        Why::Unsupported,
        args.into_iter().map(Argument::Of).collect(),
    );
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    of
}

/// The predicate a term is, where it is one.
fn unwrapped(term: &Term) -> Option<Predicate> {
    under(term.draft(), "bool").map(|p| Predicate::from_json(copy(p)))
}

/// Whether `LIKE` of this pattern asks only for a value.
fn any_text(pattern: &str) -> bool {
    !pattern.is_empty() && pattern.bytes().all(|b| b == b'*')
}

/// The text of an expression, whatever its spaces and letter case.
pub fn plainly(of: &str) -> String {
    of.split_whitespace().collect::<String>().to_lowercase()
}

/// The range that two whole numbers of 32 bits are the ends of.
pub fn in_32_bits(of: &Term) -> Predicate {
    let than =
        |op: Op, n: i32| Predicate::test(of.again(), op, vec![whole(i64::from(n))], Truth::False);
    Predicate::all(vec![than(Op::Ge, i32::MIN), than(Op::Le, i32::MAX)])
}

impl Lower<'_> {
    /// The text of a node.
    pub fn of(&self, node: &SyntaxNode) -> String {
        let at = at(node);
        self.text
            .get(at.start..at.end)
            .unwrap_or_default()
            .to_owned()
    }

    /// Why a value is open, for one field where the answer goes by it.
    pub fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.s.profile.unknown(name);
        if let Some(field) = field {
            of.id = format!("{}:{field}", of.id);
        }
        of
    }

    /// The value of a string node.
    pub fn string(&self, node: &SyntaxNode) -> Option<String> {
        let node = bare(node);
        (node.kind() == K::STRING)
            .then(|| string_value(&self.of(&node)))
            .flatten()
    }

    /// An expression as a value.
    pub fn value(&mut self, node: &SyntaxNode) -> Val {
        let node = bare(node);
        let key = self.key(&node);
        let mut of = match key {
            Some(key) => key,
            None => self.value_of(&node),
        };
        of.term = of.term.at(self.s.place(at(&node)), self.s.via());
        of
    }

    /// The key of a `STATS` that an expression beside its aggregates repeats.
    fn key(&self, node: &SyntaxNode) -> Option<Val> {
        let aggs = self.aggs.as_ref()?;
        if matches!(node.kind(), K::QUALIFIED_NAME) {
            return None;
        }
        let says = plainly(&self.of(node));
        let (_, key) = aggs.keys.iter().find(|(text, _)| *text == says)?;
        Some(Val {
            term: Term::field(&key.stored, None),
            ty: key.ty,
            one: key.one,
        })
    }

    fn value_of(&mut self, node: &SyntaxNode) -> Val {
        match node.kind() {
            K::NULL => constant(Constant::Missing, Ty::Null),
            K::BOOLEAN => constant(
                Constant::Bool(self.of(node).eq_ignore_ascii_case("true")),
                Ty::Bool,
            ),
            K::NUMBER => match number(&self.of(node)) {
                Some((of, ty)) => constant(of, ty),
                None => self.opaque(node),
            },
            K::STRING => match self.string(node) {
                Some(of) => constant(Constant::Text(of), Ty::Text),
                None => self.opaque(node),
            },
            K::QUALIFIED_INTERVAL => match self.span(node).and_then(Length::fixed) {
                Some(of) => constant(Constant::Duration(Duration(of)), Ty::Span),
                _ => self.opaque(node),
            },
            K::ARRAY => self.array(node),
            K::QUALIFIED_NAME => match name(node, self.text) {
                // Beside aggregates only the keys are columns.
                Some(name) if self.aggs.is_some() && !self.env.columns.contains_key(&name) => {
                    self.opaque(node)
                }
                Some(name) => {
                    let of = self.env.column(&name);
                    Val {
                        term: Term::field(&of.stored, None),
                        ty: of.ty,
                        one: of.one,
                    }
                }
                None => self.opaque(node),
            },
            K::UNARY_EXPRESSION => self.unary(node),
            K::BINARY_EXPRESSION => self.binary(node),
            K::INLINE_CAST => self.cast(node),
            K::FUNCTION_CALL => self.call(node),
            K::COMPARISON
            | K::AND_EXPRESSION
            | K::OR_EXPRESSION
            | K::NOT_EXPRESSION
            | K::IN_EXPRESSION
            | K::IS_NULL_EXPRESSION
            | K::LIKE_EXPRESSION
            | K::MATCH_EXPRESSION => Val::one(Term::bool(self.condition(node)), Ty::Bool),
            _ => self.opaque(node),
        }
    }

    /// Something whose value the query's text does not give: a parameter.
    fn opaque(&self, node: &SyntaxNode) -> Val {
        let why = if node.kind() == K::PARAMETER
            || node.descendants().any(|n| n.kind() == K::PARAMETER)
        {
            Why::Unresolved
        } else {
            Why::Unsupported
        };
        let of = Boxed::new(&self.of(node), why, Vec::new());
        Val {
            term: Term::boxed(of),
            ty: Ty::Unknown,
            one: false,
        }
    }

    fn array(&mut self, node: &SyntaxNode) -> Val {
        let mut minus = false;
        let (mut items, mut ty) = (Vec::new(), Ty::Unknown);
        for part in node.children_with_tokens() {
            match part.kind() {
                K::MINUS => minus = true,
                K::COMMA => minus = false,
                _ => {
                    let Some(part) = part.as_node() else { continue };
                    let raw = self.of(part);
                    let raw = if minus { format!("-{raw}") } else { raw };
                    let of = match part.kind() {
                        K::NUMBER => number(&raw),
                        _ => {
                            let of = self.value(part);
                            match of.term.as_constant() {
                                Some((json, None)) => Some((Constant::Json(copy(json)), of.ty)),
                                _ => None,
                            }
                        }
                    };
                    let Some((of, of_ty)) = of else {
                        return self.opaque(node);
                    };
                    let of = Term::constant(of);
                    let Some((json, _)) = of.as_constant() else {
                        return self.opaque(node);
                    };
                    items.push(copy(json));
                    ty = if ty == Ty::Unknown {
                        of_ty
                    } else {
                        ty.with(of_ty)
                    };
                }
            }
        }
        let ty = match items.first().map(|j| &j.kind) {
            Some(Is::Str(_)) => Ty::Text,
            Some(Is::Bool(_)) => Ty::Bool,
            _ => ty,
        };
        Val {
            term: Term::constant(Constant::Json(list(items))),
            ty,
            one: false,
        }
    }

    /// The span a query writes, as an interval or in a text.
    pub fn span(&self, node: &SyntaxNode) -> Option<Length> {
        let node = bare(node);
        match node.kind() {
            K::QUALIFIED_INTERVAL => {
                let mut parts = node.children();
                let count = self.of(&parts.next()?);
                length(&count, &self.of(&parts.next()?))
            }
            K::STRING => length_of(&self.string(&node)?),
            _ => None,
        }
    }

    fn unary(&mut self, node: &SyntaxNode) -> Val {
        let Some(operand) = node.children().next() else {
            return self.opaque(node);
        };
        if !has(node, K::MINUS) {
            return self.value(&operand);
        }
        let operand = bare(&operand);
        if operand.kind() == K::NUMBER
            && let Some((of, ty)) = number(&format!("-{}", self.of(&operand)))
        {
            return constant(of, ty);
        }
        if let Some(of) = self.span(&operand).and_then(Length::fixed)
            && let Some(of) = of.checked_neg()
        {
            return constant(Constant::Duration(Duration(of)), Ty::Span);
        }
        let of = self.value(&operand);
        self.narrow |= matches!(of.ty, Ty::Int | Ty::Unknown);
        let (ty, one) = (of.ty, of.one);
        Val {
            ty,
            one,
            ..self.filled("operator", "neg", "-", vec![of])
        }
    }

    fn binary(&mut self, node: &SyntaxNode) -> Val {
        let mut left: Option<Val> = None;
        let mut operator = K::PLUS;
        for part in node.children_with_tokens() {
            let Some(part) = part.as_node() else {
                if matches!(
                    part.kind(),
                    K::PLUS | K::MINUS | K::STAR_TOKEN | K::SLASH | K::PERCENT
                ) {
                    operator = part.kind();
                }
                continue;
            };
            left = Some(match left {
                None => self.value(part),
                Some(left) => self.computed(left, operator, part),
            });
        }
        left.unwrap_or_else(|| self.opaque(node))
    }

    fn computed(&mut self, left: Val, operator: K, right: &SyntaxNode) -> Val {
        // A month has no fixed length, and neither has a date plus one.
        let months = matches!(self.span(right), Some(Length::Months(_)));
        if months
            || matches!(
                left.ty,
                Ty::Other | Ty::Ip | Ty::Version | Ty::Vector | Ty::Summary
            )
        {
            let sign = if operator == K::PLUS { "+" } else { "-" };
            // A text that names a column would say that every row has one answer.
            let right = if months {
                Term::text(&self.of(right))
            } else {
                self.value(right).term
            };
            let args = vec![left.term, right];
            let of = pure(sign, args);
            return Val::one(Term::boxed(of), if months { Ty::Time } else { Ty::Unknown });
        }
        let right = self.value(right);
        let ty = if right.ty == Ty::Span && left.ty == Ty::Unknown {
            Ty::Time
        } else {
            left.ty.with(right.ty)
        };
        self.narrow |= matches!(ty, Ty::Int | Ty::Unknown) && !(left.literal() && right.literal());
        let args = |left: Val, right: Val| vec![left.term, right.term];
        let term = match operator {
            K::MINUS => Term::call("subtract", args(left, right)),
            K::STAR_TOKEN => Term::call("multiply", args(left, right)),
            K::PERCENT => {
                return Val::one(
                    self.filled("operator", "mod", "%", vec![left, right]).term,
                    ty,
                );
            }
            K::SLASH => {
                let divided = |result: &str| {
                    Term::call("divide", vec![left.term.again(), right.term.again()])
                        .with("result", result)
                };
                match ty {
                    Ty::Int | Ty::Long => divided("truncate"),
                    Ty::Double => divided("real"),
                    _ => {
                        // One answer for each pair of fields that decide it.
                        let of: Vec<&str> = [&left, &right]
                            .into_iter()
                            .filter(|side| side.ty == Ty::Unknown)
                            .map(|side| side.column().unwrap_or("?"))
                            .collect();
                        let whole = self.unknown("whole_numbers", Some(&of.join("/")));
                        Term::open(&whole, divided("truncate"), divided("real"))
                    }
                }
            }
            _ => Term::call("add", args(left, right)),
        };
        Val::one(term, ty)
    }

    fn cast(&mut self, node: &SyntaxNode) -> Val {
        let parts = inside(node);
        let [value, to] = parts.as_slice() else {
            return self.opaque(node);
        };
        let row = Catalog::cached().cast_type(&self.of(to).trim_matches('`').to_ascii_lowercase());
        let Some(function) = row.map(|row| row.function.clone()) else {
            return self.opaque(node);
        };
        self.function(&function, std::slice::from_ref(value), node)
    }

    /// A call of a function by its row.
    fn call(&mut self, node: &SyntaxNode) -> Val {
        let mut parts = inside(node);
        if parts.is_empty() {
            return self.opaque(node);
        }
        let called = self.of(&parts.remove(0)).to_ascii_lowercase();
        let Some(row) = Catalog::cached().function(&called) else {
            let args = parts.iter().map(|n| self.argument(n)).collect();
            let of = Boxed::new(&called.to_ascii_uppercase(), Why::Unresolved, args);
            return Val {
                term: Term::boxed(of),
                ty: Ty::Unknown,
                one: false,
            };
        };
        let function = row.name.clone();
        if row.kind == "agg" && self.aggs.is_some() {
            return self.aggregated(&function, &parts, node);
        }
        self.function(&function, &parts, node)
    }

    /// An argument of a box.
    fn argument(&mut self, node: &SyntaxNode) -> Argument {
        match node.kind() {
            K::STAR | K::MAP_EXPRESSION => Argument::Of(Term::text(&self.of(node))),
            _ => Argument::Of(self.value(node).term),
        }
    }

    /// A box of a call, with what its row says of it.
    pub fn boxed(&mut self, function: &str, args: &[SyntaxNode], says: Option<&Signature>) -> Val {
        let name = function.to_ascii_uppercase();
        let args = args.iter().map(|n| self.argument(n)).collect();
        let of = match says {
            Some(says) => says.of(&name, args),
            None => Boxed::new(&name, Why::Unsupported, args),
        };
        Val {
            term: Term::boxed(of),
            ty: Ty::Unknown,
            one: false,
        }
    }

    fn function(&mut self, function: &str, args: &[SyntaxNode], node: &SyntaxNode) -> Val {
        let profile = self.s.profile;
        let Some(row) = profile.row("function", function) else {
            return self.boxed(function, args, None);
        };
        let options = args.iter().any(|n| n.kind() == K::MAP_EXPRESSION);
        let gives = row.gives.as_deref().unwrap_or_default();
        match &row.lowers {
            Lowers::Box(says) => {
                let of = self.boxed(function, args, Some(says));
                Val {
                    ty: Ty::read(gives.trim_end_matches(['*', '[', ']'])),
                    one: !gives.is_empty() && !gives.ends_with(['*', ']']),
                    ..of
                }
            }
            Lowers::Code(_) if !options => self.coded(function, args, node).unwrap_or_else(|| {
                let of = self.boxed(function, args, None);
                // What is not read here is still a function of its arguments.
                let term = of
                    .term
                    .with("reads", "args")
                    .with("same_answer", "always")
                    .with("on_failure", "missing");
                Val { term, ..of }
            }),
            Lowers::Test(_) if function == "cidr_match" => self
                .in_networks(args)
                .unwrap_or_else(|| self.boxed(function, args, None)),
            Lowers::Term(_) if function == "exp" => self
                .power_of_e(args)
                .unwrap_or_else(|| self.boxed(function, args, None)),
            // A call of nothing is no term.
            Lowers::Term(_) | Lowers::Test(_)
                if !(options || args.is_empty() && function == "coalesce") =>
            {
                let values = args.iter().map(|n| self.value(n)).collect();
                self.filled("function", function, function, values)
            }
            _ => self.boxed(function, args, None),
        }
    }

    /// A row's expression over these arguments, or a box where they do not fit.
    fn filled(&mut self, of: &str, name: &str, called: &str, mut args: Vec<Val>) -> Val {
        let profile = self.s.profile;
        let Some(row) = profile.row(of, name) else {
            return Val::one(Term::any(&self.unknown("mapping", None)), Ty::Unknown);
        };
        for (n, arg) in args.iter_mut().enumerate() {
            let takes = row.takes.get(n).or(row.takes.last());
            if let Some(takes) = takes {
                *arg = converted(arg, Ty::read(takes));
            }
        }
        let gives = row.gives.as_deref().unwrap_or_default();
        let boxed = |args: Vec<Val>| {
            let args = args.into_iter().map(|a| a.term).collect();
            Term::boxed(pure(&called.to_ascii_uppercase(), args))
        };
        if let ("ceil" | "floor", [of]) = (name, args.as_slice())
            && let Some(as_it_is) = self.already_whole(of)
        {
            return as_it_is;
        }
        if matches!(name, "mv_min" | "mv_max")
            && let [of] = args.as_slice()
            && let Some(plain) = row.fill(&[Given {
                term: of.term.again(),
                test: None,
            }])
        {
            let (rank, ty) = (self.rank(of), of.ty);
            return Val::one(rank.choose(Term::from_json(plain), boxed(args)), ty);
        }
        let ty = match gives.trim_end_matches(['*', '[', ']']) {
            "same" => args
                .iter()
                .map(|arg| arg.ty)
                .find(|ty| *ty != Ty::Null)
                .unwrap_or(Ty::Null),
            word => Ty::read(word),
        };
        let one = !gives.ends_with("[]") && (!gives.ends_with('*') || args.iter().all(|a| a.one));
        let holes: Vec<Given> = args
            .iter()
            .map(|arg| Given {
                term: arg.term.again(),
                test: None,
            })
            .collect();
        if let ("to_long" | "to_double", [of]) = (name, args.as_slice())
            && of.ty == Ty::Time
        {
            return since_1970(of, name == "to_long");
        }
        let term = match (&row.lowers, row.fill(&holes)) {
            (Lowers::Test(_), Some(of)) => Term::bool(Predicate::from_json(of)),
            (Lowers::Term(template), Some(of))
                if asks(template).rest || asks(template).least == holes.len() =>
            {
                Term::from_json(of)
            }
            _ => boxed(args),
        };
        // A conversion that fails gives no element, and an empty list is null.
        let term = match &row.lowers {
            Lowers::Term(_) if one && maps(&term) => Term::call("get", vec![term, whole(0)]),
            Lowers::Term(_) if maps(&term) => some_of_it(term, ty).term,
            _ => term,
        };
        let ty = if matches!(row.lowers, Lowers::Test(_)) {
            Ty::Bool
        } else {
            ty
        };
        Val { term, ty, one }
    }

    /// A value that `CEIL`, `FLOOR` and `ROUND` leave as it is: a whole number,
    /// or a list of them.
    fn already_whole(&self, of: &Val) -> Option<Val> {
        match of.ty {
            Ty::Int | Ty::Long => Some(of.again()),
            _ => None,
        }
    }

    /// How the values of a column are ranked.
    pub fn rank(&self, of: &Val) -> Rank {
        match of.ty {
            Ty::Ip | Ty::Version => Rank::Other,
            Ty::Unknown => Rank::Open(self.unknown("mapping", of.column())),
            _ => Rank::Own,
        }
    }

    /// `CIDR_MATCH`. An IPv4 address is the IPv6 one it maps to, and a null
    /// network leaves the answer unknown.
    fn in_networks(&mut self, args: &[SyntaxNode]) -> Option<Val> {
        let (of, blocks) = args.split_first()?;
        let of = self.value(of);
        let mut networks = Vec::new();
        for block in blocks {
            let block = self.value(block);
            if block.ty == Ty::Null {
                for unread in args {
                    self.s
                        .leave_out(super::at(unread), "the answer is null whatever it says");
                }
                return Some(constant(Constant::Missing, Ty::Null));
            }
            if block.text().is_some_and(every_ipv4) {
                networks.push(constant(Constant::Text("0.0.0.0/0".to_owned()), Ty::Text));
            }
            networks.push(block);
        }
        let mut given = vec![of];
        given.extend(networks);
        Some(self.filled("function", "cidr_match", "cidr_match", given))
    }

    /// `EXP`.
    fn power_of_e(&mut self, args: &[SyntaxNode]) -> Option<Val> {
        let [of] = args else { return None };
        let of = self.value(of);
        // Past this it is infinite, which no number of a module is.
        let most = vec![Term::constant(Constant::Real(709.0))];
        let fits = Predicate::test(of.term.again(), Op::Le, most, Truth::False);
        let large = Term::boxed(pure("EXP", vec![of.term.again()]));
        let there = Predicate::present(of.term.again());
        let single = Term::call("size", vec![of.term.again()]);
        let single = Predicate::test(single, Op::Gt, vec![whole(1)], Truth::False);
        let is_large = Predicate::all(vec![there, Predicate::not(single)]);
        let term = Term::call("exp", vec![of.term]);
        Some(Val::one(
            Term::choose(vec![(fits, term), (is_large, large)], None),
            Ty::Double,
        ))
    }

    /// `ROUND`, which the engine computes with numbers of the type it is given.
    fn rounded(&mut self, args: &[SyntaxNode]) -> Option<Val> {
        let of = self.value(args.first()?);
        let digits = match args.get(1) {
            Some(digits) => self.value(digits).int()?,
            None => 0,
        };
        if digits >= 0
            && let Some(as_it_is) = self.already_whole(&of)
        {
            return Some(as_it_is);
        }
        let digits = u32::try_from(digits).ok().filter(|n| *n <= 15)?;
        let near = |of: Term| Term::call("round", vec![of]).with("half", "away");
        let term = if digits == 0 {
            near(of.term)
        } else {
            let scale = || whole(10_i64.pow(digits));
            let real = Term::call("cast", vec![of.term]).with("to", "real");
            let scaled = near(Term::call("multiply", vec![real, scale()]));
            Term::call("divide", vec![scaled, scale()]).with("result", "real")
        };
        Some(Val::one(term, of.ty))
    }

    /// `KQL("…")` and `QSTR("…")`, whose query reads the fields of the index. The
    /// engine takes them only where nothing has changed those yet.
    fn held(&mut self, function: &str, args: &[SyntaxNode], node: &SyntaxNode) -> Option<Val> {
        let [held] = args else { return None };
        if !self.env.open || held.kind() != K::STRING {
            return None;
        }
        let raw = self.of(held);
        let quotes = if raw.starts_with("\"\"\"") { 3 } else { 1 };
        let says = string_value(&raw)?;
        let from = at(held).start + quotes;
        let written = self.text.get(from..from + says.len()) == Some(says.as_str());
        let (from, ecs) = (written.then_some(from), self.env.ecs);
        let of = if function == "kql" {
            kuery::held(&mut self.s, &says, at(node), from, ecs)?
        } else {
            lucene::held(&mut self.s, &says, at(node), from, ecs)?
        };
        Some(Val::one(Term::bool(of), Ty::Bool))
    }

    /// The functions whose lowering goes by what the query writes. `None` where
    /// it does not write what one needs: a box.
    #[expect(clippy::too_many_lines, reason = "one arm for each row")]
    fn coded(&mut self, function: &str, args: &[SyntaxNode], node: &SyntaxNode) -> Option<Val> {
        let of = match function {
            "case" if args.len() > 1 => self.case(args),
            "case" => self.boxed(function, args, None),
            "match" | "match_phrase" => {
                let [field, query] = args else { return None };
                let of = self.matches(field, query, function == "match_phrase");
                Val::one(Term::bool(of), Ty::Bool)
            }
            "kql" | "qstr" => self.held(function, args, node)?,
            "greatest" | "least" => {
                let given: Vec<Val> = args.iter().map(|n| self.value(n)).collect();
                let there = given
                    .iter()
                    .map(|v| Predicate::present(v.term.again()))
                    .collect();
                let ty = given.iter().skip(1).fold(given.first()?.ty, |ty, v| {
                    if ty == v.ty { ty } else { ty.with(v.ty) }
                });
                let boxed: Vec<Term> = given.iter().map(|v| v.term.again()).collect();
                let boxed = Term::boxed(pure(&function.to_ascii_uppercase(), boxed));
                let rank = given
                    .iter()
                    .filter(|v| !v.literal())
                    .map(|v| self.rank(v))
                    .find(|rank| !matches!(rank, Rank::Own))
                    .unwrap_or(Rank::Own);
                let all = given.into_iter().map(|v| v.term).collect();
                let sorted = Term::call("list_sort", vec![Term::call("list_concat", all)]);
                let end = whole(if function == "least" { 0 } else { -1 });
                let of = Term::call("get", vec![sorted, end]);
                let of = Term::choose(vec![(Predicate::all(there), of)], None);
                Val::one(rank.choose(of, boxed), ty)
            }
            "log" => match args {
                [of] => Val::one(Term::call("log", vec![self.value(of).term]), Ty::Double),
                [base, of] => {
                    let base = self.value(base);
                    let n = base
                        .number()
                        .filter(|n| *n > 0.0 && (*n - 1.0).abs() > 0.0)?;
                    let base = base.int().map_or_else(|| Constant::Real(n), Constant::Int);
                    let base = copy(Term::constant(base).as_constant()?.0);
                    let of = self.value(of).term;
                    Val::one(Term::call("log", vec![of]).with("base", base), Ty::Double)
                }
                _ => return None,
            },
            "round" if args.len() < 3 => self.rounded(args)?,
            "substring" if args.len() < 4 => {
                let of = self.value(args.first()?).term;
                let start = self.value(args.get(1)?).int()?;
                let from = if start >= 0 {
                    whole((start - 1).max(0))
                } else {
                    let end = chars("length", vec![of.again()]);
                    let from = Term::call("add", vec![end, whole(start)]);
                    Term::call("greatest", vec![whole(0), from])
                };
                let mut given = vec![of, from];
                if let Some(count) = args.get(2) {
                    given.push(self.value(count).term);
                }
                Val::one(chars("substring", given), Ty::Text)
            }
            "locate" => {
                let [of, what] = args else { return None };
                let (of, what) = (self.value(of), self.value(what));
                let single = |v: &Val| {
                    // A list has no place in it that a text would have.
                    if v.one {
                        Predicate::present(v.term.again())
                    } else {
                        let size = Term::call("size", vec![v.term.again()]);
                        Predicate::test(size, Op::Eq(None), vec![whole(1)], Truth::False)
                    }
                };
                let there = Predicate::all(vec![single(&of), single(&what)]);
                let found = Term::call("index_of", vec![of.term, what.term]);
                let found = Term::call("add", vec![found, whole(1)]);
                let found = Term::call("coalesce", vec![found, whole(0)]);
                Val::one(Term::choose(vec![(there, found)], None), Ty::Int)
            }
            "replace" => {
                let [of, what, new] = args else { return None };
                let (what, new) = (self.string(what)?, self.value(new));
                // `$1` is a group, and any other `$` an error.
                let group = |rest: &str| rest.starts_with(|c: char| c.is_ascii_digit());
                if new
                    .text()
                    .is_none_or(|new| new.contains('\\') || !new.split('$').skip(1).all(group))
                {
                    return None;
                }
                let (what, case) = match what.strip_prefix("(?i)") {
                    Some(what) => (what, Case::Ascii),
                    None => (what.as_str(), Case::Exact),
                };
                let of = self.value(of).term;
                let term = Term::call("replace", vec![of, Term::text(what), new.term])
                    .with("dialect", Dialect::Java)
                    .with("case", case);
                Val::one(term, Ty::Text)
            }
            "hash" => {
                let [algorithm, of] = args else { return None };
                let algorithm = self
                    .string(algorithm)?
                    .to_ascii_lowercase()
                    .replace('-', "");
                if !["md5", "sha1", "sha256", "sha512"].contains(&algorithm.as_str()) {
                    return None;
                }
                let of = self.value(of).term;
                let term = Term::call("hash", vec![of]).with("algorithm", algorithm.as_str());
                Val::one(term, Ty::Text)
            }
            "field_extract" => {
                let [field, key] = args else { return None };
                let key = self.string(key)?;
                let field = self.value(field);
                let column = field.column().filter(|_| !field.one)?;
                // The index holds each value of a `flattened` field as a text,
                // whatever the event had, and an object is no value. A fraction
                // keeps the text of the event (`1.0`, `1.50`, `1e-05`), which
                // its value does not say.
                let v = || Term::element("v");
                let is = |ty: &str| {
                    let of = Term::call("type_of", vec![v()]);
                    Predicate::test(of, Op::Eq(None), vec![Term::text(ty)], Truth::False)
                };
                let column = Term::field(&format!("{column}.{key}"), None);
                let values = Term::call("list_filter", vec![column])
                    .with("as", "v")
                    .with("where", Predicate::not(is("map")));
                let text = || Term::call("cast", vec![v()]).with("to", "string");
                let written = vec![Argument::Of(v())];
                let written = Boxed::new("FIELD_EXTRACT", Why::Unsupported, written);
                let odd = vec![(is("real"), Term::boxed(written))];
                let text = Term::choose(odd, Some(text()));
                let all = Term::call("list_map", vec![values])
                    .with("as", "v")
                    .with("do", text);
                some_of_it(all, Ty::Text)
            }
            "mv_union" => {
                let given = args.iter().map(|n| self.value(n)).collect::<Vec<_>>();
                let ty = given.first()?.ty;
                let all = Term::call("list_concat", given.into_iter().map(|v| v.term).collect());
                some_of_it(Term::call("list_distinct", vec![all]), ty)
            }
            "mv_sort" => {
                let descending = args.get(1).map(|order| self.string(order));
                match descending {
                    None => {}
                    Some(Some(order)) if order.eq_ignore_ascii_case("asc") => {}
                    Some(_) => return None,
                }
                let of = self.value(args.first()?);
                let sorted = Term::call("list_sort", vec![of.term.again()]);
                let boxed = Term::boxed(pure("MV_SORT", vec![of.term.again()]));
                let term = self.rank(&of).choose(sorted, boxed);
                Val { term, ..of }
            }
            "mv_slice" if args.len() < 4 => {
                let start = self.value(args.get(1)?).int()?;
                let end = self.value(args.get(2)?).int()?;
                if start < 0 || end < start {
                    return None;
                }
                let of = self.value(args.first()?);
                let count = whole(end - start + 1);
                some_of_it(
                    Term::call("slice", vec![of.term, whole(start), count]),
                    of.ty,
                )
            }
            "date_diff" => self.date_diff(args)?,
            "date_extract" => {
                let [part, of] = args else { return None };
                let part = match self.string(part)?.to_ascii_lowercase().as_str() {
                    "year" => "year",
                    "month_of_year" => "month",
                    "day_of_month" => "day",
                    "hour_of_day" => "hour",
                    "minute_of_hour" => "minute",
                    "second_of_minute" => "second",
                    "day_of_week" => "weekday",
                    "day_of_year" => "yearday",
                    _ => return None,
                };
                let of = converted(&self.value(of), Ty::Time).term;
                Val::one(
                    Term::call("date_part", vec![of]).with("part", part),
                    Ty::Long,
                )
            }
            "date_format" => {
                let (format, of) = match args {
                    [of] => ("%Y-%m-%dT%H:%M:%S.%3fZ".to_owned(), of),
                    [format, of] => (java_format(&self.string(format)?)?, of),
                    _ => return None,
                };
                self.formatted(&format, of)?
            }
            "day_name" | "month_name" => {
                let [of] = args else { return None };
                self.formatted(if function == "day_name" { "%A" } else { "%B" }, of)?
            }
            "date_parse" => {
                let [format, of] = args else { return None };
                let format = java_format(&self.string(format)?)?;
                // Without a year it is 1970, and a module has no word for that.
                if !format.contains("%Y") {
                    return None;
                }
                let of = self.value(of).term;
                // Java reads as many digits as the format has letters.
                let digits = Op::Regex(Case::Exact.into(), Dialect::Re2, "", Span::Whole);
                let digits = Predicate::test(
                    of.again(),
                    digits,
                    vec![Term::text(&digits_of(&format))],
                    Truth::False,
                );
                let term = Term::call("parse_time", vec![of]).with("format", format.as_str());
                Val::one(Term::choose(vec![(digits, term)], None), Ty::Time)
            }
            "date_trunc" => {
                let [span, of] = args else { return None };
                self.truncated(span, of)?
            }
            "bucket" => {
                let [of, span] = args else { return None };
                self.truncated(span, of)?
            }
            "tbucket" => {
                let [span] = args else { return None };
                let of = self.env.column("@timestamp");
                self.binned(span, Val::one(Term::field(&of.stored, None), Ty::Time))?
            }
            "to_dateperiod" | "to_timeduration" => {
                let [of] = args else { return None };
                let of = self.span(of)?.fixed()?;
                constant(Constant::Duration(Duration(of)), Ty::Span)
            }
            _ => return None,
        };
        let _ = node;
        Some(of)
    }

    /// A format of no letters has no word in a module.
    fn formatted(&mut self, format: &str, of: &SyntaxNode) -> Option<Val> {
        if format.is_empty() {
            return None;
        }
        let of = converted(&self.value(of), Ty::Time).term;
        let term = Term::call("format_time", vec![of]).with("format", format);
        Some(Val::one(term, Ty::Text))
    }

    fn truncated(&mut self, span: &SyntaxNode, of: &SyntaxNode) -> Option<Val> {
        let of = converted(&self.value(of), Ty::Time);
        self.binned(span, of)
    }

    /// The start of the span a value is in.
    fn binned(&mut self, span: &SyntaxNode, of: Val) -> Option<Val> {
        match self.span(span) {
            Some(span) if span.fixed().is_some_and(|width| width > 0) => {
                let width = span.fixed()?;
                let term = Term::call("bin", vec![of.term]).with("width", Duration(width));
                let term = if span == Length::Days(7) {
                    // 1970-01-05 was a Monday.
                    term.with("origin", Term::constant(Constant::Time(4 * DAY)))
                } else {
                    term
                };
                Some(Val::one(term, Ty::Time))
            }
            Some(Length::Months(months)) => {
                let format = match months {
                    1 => "%Y-%m-01T00:00:00Z",
                    12 => "%Y-01-01T00:00:00Z",
                    _ => return None,
                };
                let first = Term::call("format_time", vec![of.term]).with("format", format);
                let term = Term::call("cast", vec![first]).with("to", "time");
                Some(Val::one(term, Ty::Time))
            }
            Some(_) => None,
            None => {
                let width = self.value(span);
                width.number().filter(|n| *n > 0.0)?;
                let width = copy(width.term.as_constant()?.0);
                let term = Term::call("bin", vec![of.term]).with("width", width);
                Some(Val::one(term.again(), Ty::Double)).map(|val| Val {
                    term: Term::call("cast", vec![val.term]).with("to", "real"),
                    ..val
                })
            }
        }
    }

    fn date_diff(&mut self, args: &[SyntaxNode]) -> Option<Val> {
        let [unit, from, to] = args else { return None };
        let unit = self.string(unit)?.to_ascii_lowercase();
        let from = converted(&self.value(from), Ty::Time).term;
        let to = converted(&self.value(to), Ty::Time).term;
        let passed = |unit: &str, from: Term, to: Term| {
            Term::call("date_diff", vec![from, to])
                .with("unit", unit)
                .with("count", "elapsed")
        };
        let shorter = |of: i64, from: Term, to: Term| {
            let between = Term::call("subtract", vec![to, from]);
            let one = Term::constant(Constant::Duration(Duration(of)));
            Term::call("divide", vec![between, one]).with("result", "truncate")
        };
        let (term, large) = match unit.as_str() {
            "nanosecond" | "nanoseconds" | "ns" => (shorter(1, from, to), true),
            "microsecond" | "microseconds" | "mcs" => (shorter(1_000, from, to), true),
            "millisecond" | "milliseconds" | "ms" => (shorter(1_000_000, from, to), true),
            "second" | "seconds" | "ss" | "s" => (passed("second", from, to), true),
            "minute" | "minutes" | "mi" | "n" => (passed("minute", from, to), false),
            "hour" | "hours" | "hh" => (passed("hour", from, to), false),
            "day" | "days" | "dd" | "d" => (passed("day", from, to), false),
            "week" | "weeks" | "wk" | "ww" => (passed("week", from, to), false),
            "month" | "months" | "mm" | "m" => (passed("month", from, to), false),
            "year" | "years" | "yyyy" | "yy" => (passed("year", from, to), false),
            "quarter" | "quarters" | "qq" | "q" => {
                let months = passed("month", from, to);
                let of = Term::call("divide", vec![months, whole(3)]);
                (of.with("result", "truncate"), false)
            }
            _ => return None,
        };
        // It gives an `integer`, and nothing where that has no room.
        let term = if large {
            let fits = in_32_bits(&term);
            Term::choose(vec![(fits, term)], None)
        } else {
            term
        };
        Some(Val::one(term, Ty::Int))
    }

    fn case(&mut self, args: &[SyntaxNode]) -> Val {
        let mut cases = Vec::new();
        let (mut ty, mut one) = (Ty::Null, true);
        let mut seen = |of: &Val| {
            if ty == Ty::Null {
                ty = of.ty;
            } else if of.ty != Ty::Null && of.ty != ty {
                ty = ty.with(of.ty);
            }
            one &= of.one;
        };
        let (pairs, last) = args.as_chunks::<2>();
        for [when, then] in pairs {
            let when = self.condition(when);
            let then = self.value(then);
            seen(&then);
            cases.push((when, then.term));
        }
        let otherwise = last.first().map(|last| self.value(last));
        if let Some(last) = &otherwise {
            seen(last);
        }
        let otherwise = otherwise.map(|v| v.term);
        let term = match (cases.is_empty(), otherwise) {
            (true, Some(only)) => only,
            (_, otherwise) => Term::choose(cases, otherwise),
        };
        Val { term, ty, one }
    }

    /// An expression as a condition.
    pub fn condition(&mut self, node: &SyntaxNode) -> Predicate {
        let node = bare(node);
        let under_not = std::mem::take(&mut self.under_not);
        let of = match node.kind() {
            K::AND_EXPRESSION | K::OR_EXPRESSION => {
                let parts = chain(&node, node.kind());
                let and = node.kind() == K::AND_EXPRESSION;
                let before = self.several;
                let mut read = Vec::new();
                for part in &parts {
                    self.several = !and && self.shares(part, &parts);
                    read.push(self.condition(part));
                }
                self.several = before;
                if and {
                    let null = parts.iter().any(|part| part.kind() == K::NULL);
                    let null = null && self.choosing;
                    let all = Predicate::all(read).at(self.s.place(at(&node)), self.s.via());
                    if null {
                        // The engine takes this for null, whatever the others are.
                        let either = Predicate::some_of(vec![all, Predicate::literal(Truth::True)]);
                        Predicate::all(vec![either, Predicate::literal(Truth::Unknown)])
                    } else if self.contradict(&parts) {
                        // Also where an operand is missing.
                        Predicate::all(vec![all, Predicate::literal(Truth::False)])
                    } else {
                        all
                    }
                } else {
                    Predicate::some_of(read)
                }
            }
            K::NOT_EXPRESSION => match node.children().next() {
                Some(part) => self.negated(&bare(&part)),
                None => Predicate::truth(self.opaque(&node).term),
            },
            K::COMPARISON => self.comparison(&node, under_not),
            K::IN_EXPRESSION => self.one_of(&node, under_not),
            K::IS_NULL_EXPRESSION => {
                let of = match node.children().next() {
                    Some(operand) => self.value(&operand),
                    None => self.opaque(&node),
                };
                let there = Predicate::present(of.term);
                if has(&node, K::NOT_KW) {
                    there
                } else {
                    Predicate::not(there)
                }
            }
            K::LIKE_EXPRESSION => self.like(&node, under_not),
            K::MATCH_EXPRESSION => {
                let parts = inside(&node);
                match parts.as_slice() {
                    [field, query] => self.matches(field, query, false),
                    _ => Predicate::truth(self.opaque(&node).term),
                }
            }
            _ => {
                let of = self.value(&node);
                self.as_condition(of)
            }
        };
        of.at(self.s.place(at(&node)), self.s.via())
    }

    /// `NOT` of a condition. The engine turns `NOT a == b` into `a != b` first.
    fn negated(&mut self, of: &SyntaxNode) -> Predicate {
        self.under_not = true;
        let asked = self.condition(of);
        Predicate::not(asked)
    }

    /// The operand, the operator and the literal of a comparison with one.
    fn against(&self, node: &SyntaxNode) -> Option<(SyntaxNode, K, SyntaxNode)> {
        if node.kind() != K::COMPARISON {
            return None;
        }
        let parts = inside(node);
        let [left, right] = parts.as_slice() else {
            return None;
        };
        let operator = compares(node);
        let (left, right) = (bare(left), bare(right));
        let literal = |n: &SyntaxNode| {
            matches!(
                n.kind(),
                K::STRING | K::NUMBER | K::BOOLEAN | K::UNARY_EXPRESSION
            ) && !n.descendants().any(|n| n.kind() == K::QUALIFIED_NAME)
        };
        match (literal(&left), literal(&right)) {
            (false, true) => Some((left, operator, right)),
            (true, false) => Some((right, turned(operator), left)),
            _ => None,
        }
    }

    /// Whether another part of an `OR` compares the same operand with a literal.
    fn shares(&self, part: &SyntaxNode, parts: &[SyntaxNode]) -> bool {
        let of = |part: &SyntaxNode| {
            self.against(part)
                .filter(|(_, operator, _)| *operator == K::EQ_EQ)
                .map(|(of, _, _)| plainly(&self.of(&of)))
        };
        let Some(own) = of(part) else { return false };
        parts
            .iter()
            .filter(|p| of(p).as_ref() == Some(&own))
            .count()
            > 1
    }

    /// Whether the parts of an `AND` ask one operand for two values, or for one
    /// that another part rules out. The engine sees that without reading a row,
    /// so a missing operand gives false too.
    fn contradict(&self, parts: &[SyntaxNode]) -> bool {
        let mut asked: Vec<(String, K, Written)> = Vec::new();
        for part in parts {
            let Some((of, operator, says)) = self.against(part) else {
                continue;
            };
            let says = match (self.string(&says), says.kind()) {
                (Some(text), _) => Written::Text(text),
                (None, K::BOOLEAN) => Written::Text(self.of(&says).to_ascii_lowercase()),
                _ => match self
                    .of(&says)
                    .split_whitespace()
                    .collect::<String>()
                    .parse()
                {
                    Ok(n) => Written::Number(n),
                    Err(_) => continue,
                },
            };
            asked.push((plainly(&self.of(&of)), operator, says));
        }
        asked.iter().any(|(of, operator, value)| {
            *operator == K::EQ_EQ
                && asked.iter().any(|(other, operator, limit)| {
                    let order = value.partial_cmp(limit);
                    of == other
                        && order.is_some_and(|order| match operator {
                            K::EQ_EQ => order.is_ne(),
                            K::LT => order.is_ge(),
                            K::LT_EQ => order.is_gt(),
                            K::GT => order.is_le(),
                            K::GT_EQ => order.is_lt(),
                            _ => false,
                        })
                })
        })
    }

    /// A value as a condition: only `true` is one.
    #[expect(clippy::unused_self, reason = "one of the conditions")]
    fn as_condition(&self, of: Val) -> Predicate {
        if let Some(of) = unwrapped(&of.term) {
            return of;
        }
        if let Some((json, None)) = of.term.as_constant() {
            return Predicate::literal(match json.kind {
                Is::Bool(true) => Truth::True,
                Is::Bool(false) => Truth::False,
                _ => Truth::Unknown,
            });
        }
        if of.one {
            return Predicate::truth(of.term);
        }
        let yes = Term::constant(Constant::Bool(true));
        Predicate::test(of.term, Op::Eq(None), vec![yes], Truth::Unknown).elements(Elements::Single)
    }

    fn comparison(&mut self, node: &SyntaxNode, under_not: bool) -> Predicate {
        let parts = inside(node);
        let [left, right] = parts.as_slice() else {
            return Predicate::truth(self.opaque(node).term);
        };
        let operator = compares(node);
        if let Some(as_one) = self.recased(node, under_not) {
            return as_one;
        }
        let (left, right) = (self.value(left), self.value(right));
        let (left, right, operator) = if left.literal() && !right.literal() {
            (right, left, turned(operator))
        } else {
            (left, right, operator)
        };
        let op = match operator {
            K::EQ_EQ => return equal(left, vec![right]),
            K::NOT_EQ => return equal(left, vec![right]).negated(),
            K::LT => || Op::Lt,
            K::LT_EQ => || Op::Le,
            K::GT => || Op::Gt,
            _ => || Op::Ge,
        };
        self.ordered(left, op, right)
    }

    /// What `TO_LOWER` or `TO_UPPER` reads, where a node is a call of one.
    fn cased(&self, of: &SyntaxNode) -> Option<(SyntaxNode, bool)> {
        let of = bare(of);
        if of.kind() != K::FUNCTION_CALL {
            return None;
        }
        let parts = inside(&of);
        let [called, read] = parts.as_slice() else {
            return None;
        };
        match self.of(called).to_ascii_lowercase().as_str() {
            "to_lower" => Some((read.clone(), true)),
            "to_upper" => Some((read.clone(), false)),
            _ => None,
        }
    }

    /// `TO_LOWER(x) == "a"`, which the engine does not compute: it compares
    /// `x` and ignores the letter case of ASCII, and where the text is in the
    /// other case it answers without a comparison: `==` is false, and `!=`, which
    /// it makes of a `NOT` before that, asks whether `x` has a value.
    fn recased(&mut self, node: &SyntaxNode, under_not: bool) -> Option<Predicate> {
        let operator = compares(node);
        if self.several || !matches!(operator, K::EQ_EQ | K::NOT_EQ) {
            return None;
        }
        let parts = inside(node);
        let [left, right] = parts.as_slice() else {
            return None;
        };
        let (read, lower, says) = match (self.cased(left), self.cased(right)) {
            (Some((read, lower)), None) => (read, lower, bare(right)),
            (None, Some((read, lower))) => (read, lower, bare(left)),
            _ => return None,
        };
        let differ = operator == K::NOT_EQ;
        let of = match self.string(&says) {
            Some(says) => self.equal_in_case(&read, lower, &says, differ, under_not),
            // One it computes first, from no column.
            None if says.kind() != K::NULL
                && !says.descendants().any(|n| n.kind() == K::QUALIFIED_NAME) =>
            {
                let args = vec![self.value(left).term, self.value(right).term];
                Predicate::truth(Term::boxed(pure(if differ { "!=" } else { "==" }, args)))
            }
            None => return None,
        };
        Some(of.at(self.s.place(at(node)), self.s.via()))
    }

    fn equal_in_case(
        &mut self,
        read: &SyntaxNode,
        lower: bool,
        says: &str,
        differ: bool,
        under_not: bool,
    ) -> Predicate {
        let place = at(read);
        let read = self.value(read);
        if !in_case(says, lower) {
            // What `under_not` gives stands under a `not`.
            return match (differ, under_not) {
                (true, false) => Predicate::present(read.term),
                (false, true) => Predicate::not(Predicate::present(read.term)),
                (differ, _) => {
                    let because = "no text in one letter case is equal to one in the other";
                    self.s.leave_out(place, because);
                    Predicate::literal(if differ { Truth::True } else { Truth::False })
                }
            };
        }
        let of = if says.is_ascii() {
            let says = constant(Constant::Text(says.to_owned()), Ty::Text);
            test(read, Op::Eq(Some(Case::Ascii.into())), vec![says])
        } else {
            let args = vec![read.term, Term::text(says)];
            Predicate::truth(Term::boxed(pure("equal in any case", args)))
        };
        match (differ, says.is_ascii()) {
            (false, _) => of,
            (true, true) => of.negated(),
            // Only a test has a flag for it.
            (true, false) => Predicate::not(of),
        }
    }

    /// Which of two comes first.
    fn ordered(&mut self, left: Val, op: fn() -> Op, right: Val) -> Predicate {
        let version = |left: &Val, right: &Val| {
            let name = match op() {
                Op::Lt => "<",
                Op::Le => "<=",
                Op::Gt => ">",
                _ => ">=",
            };
            let args = vec![left.term.again(), right.term.again()];
            Predicate::truth(Term::boxed(pure(name, args)))
        };
        if left.ty == Ty::Version || right.ty == Ty::Version {
            return version(&left, &right);
        }
        let right = converted(&right, left.ty);
        let left = converted(&left, right.ty);
        // The engine orders an IPv4 address as the IPv6 one it maps to.
        let addresses = |left: Val, right: Val| -> Predicate {
            let low = |of: &Val| {
                test(
                    of.again(),
                    Op::Cidr,
                    vec![Val::one(Term::text("::/80"), Ty::Text)],
                )
            };
            let four = matches!(right.term.as_constant(), Some((text, _))
                if matches!(&text.kind, Is::Str(text) if text.parse::<Ipv4Addr>().is_ok()));
            let (when, then) = if four {
                let before = matches!(op(), Op::Lt | Op::Le);
                let before = if before { Truth::True } else { Truth::False };
                (low(&left), Term::bool(Predicate::literal(before)))
            } else {
                let either = Predicate::some_of(vec![low(&left), low(&right)]);
                (either, Term::bool(version(&left, &right)))
            };
            let plain = Term::bool(test(left, op(), vec![right]));
            Predicate::truth(Term::choose(vec![(when, then)], Some(plain)))
        };
        if left.ty == Ty::Ip && right.ty == Ty::Ip {
            return addresses(left, right);
        }
        if left.ty != Ty::Unknown || left.literal() {
            return test(left, op(), vec![right]);
        }
        let Some(says) = right.text() else {
            if right.literal() || right.ty != Ty::Unknown {
                return test(left, op(), vec![right]);
            }
            // Two addresses, or two versions, have an order of their own.
            let why = self.unknown("mapping", left.column());
            let boxed = version(&left, &right);
            return Predicate::open(&why, test(left, op(), vec![right]), boxed);
        };
        // The text is a date or an address where the field is one.
        if finer(&right) {
            return version(&left, &right);
        }
        if instant(says).is_some() || address(says).is_some() {
            let (word, ty) = if instant(says).is_some() {
                ("time", Ty::Time)
            } else {
                ("ip", Ty::Ip)
            };
            let kind = Term::call("type_of", vec![left.term.again()]);
            let is = Predicate::test(kind, Op::Eq(None), vec![Term::text(word)], Truth::False);
            let typed = converted(&right, ty);
            let typed = if ty == Ty::Ip {
                addresses(left.again(), typed)
            } else {
                test(left.again(), op(), vec![typed])
            };
            let typed = Term::bool(typed);
            let plain = Term::bool(test(left, op(), vec![right]));
            return Predicate::truth(Term::choose(vec![(is, typed)], Some(plain)));
        }
        if versioned(says) {
            let why = self.unknown("mapping", left.column());
            let boxed = version(&left, &right);
            return Predicate::open(&why, test(left, op(), vec![right]), boxed);
        }
        test(left, op(), vec![right])
    }

    fn one_of(&mut self, node: &SyntaxNode, under_not: bool) -> Predicate {
        let mut parts = inside(node);
        if parts.is_empty() {
            return Predicate::truth(self.opaque(node).term);
        }
        let left = parts.remove(0);
        let negated = has(node, K::NOT_KW);
        let sub = parts.first().filter(|n| n.kind() == K::SOURCE_SUBQUERY);
        if left.kind() == K::IN_TUPLE || parts.iter().any(|n| n.kind() == K::IN_TUPLE) {
            let left: Vec<_> = inside(&left).iter().map(|n| self.value(n).term).collect();
            let of = Boxed::new(
                "IN",
                Why::Unsupported,
                left.into_iter().map(Argument::Of).collect(),
            );
            let place = self.s.place(at(node));
            let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
            return if negated { Predicate::not(of) } else { of };
        }
        if let ([only], None, false, Some((read, lower))) =
            (parts.as_slice(), sub, self.several, self.cased(&left))
            && let Some(says) = self.string(only)
        {
            // One of one text is `==`.
            return self.equal_in_case(&read, lower, &says, negated, under_not);
        }
        let left = self.value(&left);
        if let Some(sub) = sub {
            let of = self.in_subquery(left, sub);
            return if negated { Predicate::not(of) } else { of };
        }
        let values = parts.iter().map(|n| self.value(n)).collect();
        let of = equal(left, values);
        if negated { of.negated() } else { of }
    }

    fn like(&mut self, node: &SyntaxNode, under_not: bool) -> Predicate {
        let mut parts = inside(node);
        if parts.is_empty() {
            return Predicate::truth(self.opaque(node).term);
        }
        let read = parts.remove(0);
        let negated = has(node, K::NOT_KW);
        let regex = has(node, K::RLIKE_KW);
        let patterns: Option<Vec<String>> = parts.iter().map(|n| self.string(n)).collect();
        if let (Some(patterns), Some((read, lower))) = (&patterns, self.cased(&read))
            && let Some(of) = self.like_in_case(&read, lower, patterns, regex, (negated, under_not))
        {
            return of;
        }
        let of = self.value(&read);
        let Some(patterns) = patterns else {
            let mut args = vec![of.term];
            args.extend(parts.iter().map(|n| self.value(n).term));
            let of = pure(if regex { "RLIKE" } else { "LIKE" }, args);
            let place = self.s.place(at(node));
            let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
            return if negated { Predicate::not(of) } else { of };
        };
        let every = patterns.iter().map(|p| {
            if regex {
                opentide_lucene::regexp::matches_everything(p)
            } else {
                Some(any_text(p))
            }
        });
        let every = every.reduce(|a, b| match (a, b) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        });
        let every = every.unwrap_or(Some(false));
        if every.is_none() {
            let mut args = vec![of.term];
            args.extend(patterns.iter().map(|p| Term::text(p)));
            let of = Predicate::truth(Term::boxed(pure("RLIKE", args)));
            return if negated { Predicate::not(of) } else { of };
        }
        if every == Some(true) {
            let there = Predicate::present(of.term);
            return if negated {
                Predicate::not(there)
            } else {
                there
            };
        }
        let op = if regex {
            Op::Regex(Case::Exact.into(), Dialect::Lucene, "s", Span::Whole)
        } else {
            Op::Glob(Case::Exact.into(), Wildcards::StarMark)
        };
        let values = patterns
            .into_iter()
            .map(|p| constant(Constant::Text(p), Ty::Text))
            .collect();
        let of = test(of, op, values);
        if negated { of.negated() } else { of }
    }

    /// `LIKE` and `RLIKE` of a `TO_LOWER` or a `TO_UPPER`. `None` where the
    /// engine computes the call.
    fn like_in_case(
        &mut self,
        read: &SyntaxNode,
        lower: bool,
        patterns: &[String],
        regex: bool,
        (negated, under_not): (bool, bool),
    ) -> Option<Predicate> {
        if patterns.iter().all(|p| !in_case(p, lower)) {
            let special: &[char] = if regex {
                &[
                    '.', '?', '+', '*', '|', '{', '}', '[', ']', '(', ')', '"', '\\', '#', '@',
                    '&', '<', '>', '~',
                ]
            } else {
                &['*', '?', '\\']
            };
            // A pattern of plain characters is `==`.
            if let [only] = patterns
                && !only.contains(special)
            {
                return Some(self.equal_in_case(read, lower, only, negated, under_not));
            }
            let none = Predicate::literal(Truth::False);
            return Some(if negated { Predicate::not(none) } else { none });
        }
        let [only] = patterns else { return None };
        if any_text(only)
            || regex && opentide_lucene::regexp::matches_everything(only) != Some(false)
        {
            return None;
        }
        let read = self.value(read);
        let of = if only.is_ascii() {
            let op = if regex {
                Op::Regex(Case::Simple.into(), Dialect::Lucene, "s", Span::Whole)
            } else {
                Op::Glob(Case::Ascii.into(), Wildcards::StarMark)
            };
            test(
                read,
                op,
                vec![constant(Constant::Text(only.clone()), Ty::Text)],
            )
        } else {
            let name = if regex { "RLIKE" } else { "LIKE" };
            let args = vec![read.term, Term::text(only)];
            let of = Boxed::new(
                name,
                Why::Unsupported,
                args.into_iter().map(Argument::Of).collect(),
            );
            Predicate::truth(Term::boxed(of))
        };
        Some(if negated { of.negated() } else { of })
    }

    /// The operator `:`, `MATCH` and `MATCH_PHRASE`: whether any value of a field
    /// matches, by the field's mapping.
    fn matches(&mut self, field: &SyntaxNode, query: &SyntaxNode, phrase: bool) -> Predicate {
        let field = bare(field);
        let field = match field.kind() {
            // `field::type` reads the same field.
            K::INLINE_CAST => field.children().next().unwrap_or(field),
            _ => field,
        };
        let mapped = name(&field, self.text)
            .filter(|_| self.env.open && self.env.ecs)
            .and_then(|name| opentide_ecs::field(&name))
            .map(|field| field.type_name.as_str());
        let (of, query) = (self.value(&field), self.value(query));
        let called = if phrase { "MATCH_PHRASE" } else { "MATCH" };
        let boxed = |of: &Val, query: &Val| {
            let args = vec![of.term.again(), query.term.again()];
            Predicate::truth(Term::boxed(pure(called, args)))
        };
        if !query.literal() {
            return boxed(&of, &query);
        }
        let Some(says) = query.text().map(str::to_owned) else {
            return Predicate::test(of.term, Op::Eq(None), vec![query.term], Truth::False);
        };
        let any = |of: &Val, op: Op, values: Vec<Term>| {
            Predicate::test(of.term.again(), op, values, Truth::False)
        };
        let words = |of: &Val, query: &Val| {
            let plain = says
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b" _".contains(&b));
            if !plain || says.trim().is_empty() {
                return boxed(of, query);
            }
            let (part, values) = if phrase {
                (WordPart::Phrase, vec![Term::text(&says)])
            } else {
                let each = says.split_ascii_whitespace().map(Term::text).collect();
                (WordPart::Whole, each)
            };
            any(
                of,
                Op::Word(Case::Simple.into(), "uax29".into(), part),
                values,
            )
        };
        match (mapped, of.ty) {
            (Some("text" | "match_only_text"), _) => words(&of, &query),
            (_, Ty::Text) => any(&of, Op::Eq(None), vec![query.term]),
            (_, Ty::Ip) if network(&says) => any(&of, Op::Cidr, vec![query.term]),
            (_, Ty::Ip) if address(&says).is_some() => {
                any(&of, Op::Eq(None), vec![converted(&query, Ty::Ip).term])
            }
            // The engine finds the whole second, minute or day it names.
            (_, Ty::Time) if says.contains(['.', ',']) && instant(&says).is_some() => {
                any(&of, Op::Eq(None), vec![converted(&query, Ty::Time).term])
            }
            (_, Ty::Int | Ty::Long | Ty::Double) => match number(&says) {
                Some((n, _)) => any(&of, Op::Eq(None), vec![Term::constant(n)]),
                None => boxed(&of, &query),
            },
            (_, Ty::Unknown) if !network(&says) && instant(&says).is_none() => {
                let mut readings = readings(&query);
                if let Some((n, _)) = number(&says) {
                    readings.push(Term::constant(n));
                }
                Predicate::open(
                    &self.unknown("mapping", of.column()),
                    any(&of, Op::Eq(None), readings),
                    words(&of, &query),
                )
            }
            _ => boxed(&of, &query),
        }
    }
}

/// A list, or nothing where it is empty.
pub fn some_of_it(of: Term, ty: Ty) -> Val {
    let size = Term::call("size", vec![of.again()]);
    let there = Predicate::test(size, Op::Gt, vec![whole(0)], Truth::False);
    Val {
        term: Term::choose(vec![(there, of)], None),
        ty,
        one: false,
    }
}

/// A text the query writes, as the type of what it stands beside.
fn converted(of: &Val, to: Ty) -> Val {
    if let (Ty::Time, Some(says)) = (to, of.text())
        && instant(says).is_none()
    {
        // A date in a form that is not read here.
        let of = pure("TO_DATETIME", vec![of.term.again()]);
        return Val::one(Term::boxed(of), Ty::Time);
    }
    let typed = of.text().and_then(|says| match to {
        // A `date` has milliseconds, and the engine drops what is past them.
        Ty::Time => instant(says)
            .map(|at| Constant::Time(at.div_euclid(1_000_000).saturating_mul(1_000_000))),
        Ty::Bool => Some(Constant::Bool(says.eq_ignore_ascii_case("true"))),
        Ty::Ip => address(says).map(Constant::Ip),
        _ => None,
    });
    match typed {
        Some(typed) => constant(typed, to),
        None => of.again(),
    }
}

/// Every value a text may stand for beside a field whose type nobody gave.
fn readings(of: &Val) -> Vec<Term> {
    let mut out = vec![of.term.again()];
    if let Some(says) = of.text() {
        out.extend(instant(says).map(|at| Term::constant(Constant::Time(at))));
        out.extend(address(says).map(|at| Term::constant(Constant::Ip(at))));
        let bool = says.to_ascii_lowercase().parse::<bool>().ok();
        out.extend(bool.map(|of| Term::constant(Constant::Bool(of))));
    }
    out
}

/// Whether a text is a date with more than milliseconds, which a `date` and a
/// `date_nanos` read as two.
fn finer(of: &Val) -> bool {
    of.text()
        .and_then(instant)
        .is_some_and(|at| at.rem_euclid(1_000_000) != 0)
}

/// Whether a text is in lower case, or in upper case.
fn in_case(says: &str, lower: bool) -> bool {
    if lower {
        says.to_lowercase() == says
    } else {
        says.to_uppercase() == says
    }
}

/// A literal, as far as one follows another.
#[derive(PartialEq, PartialOrd)]
enum Written {
    Text(String),
    Number(f64),
}

/// The operator of a comparison.
fn compares(node: &SyntaxNode) -> K {
    node.children_with_tokens()
        .map(|t| t.kind())
        .find(|kind| {
            matches!(
                kind,
                K::EQ_EQ | K::NOT_EQ | K::LT | K::LT_EQ | K::GT | K::GT_EQ
            )
        })
        .unwrap_or(K::EQ_EQ)
}

/// The operator of the same comparison from the other side.
fn turned(operator: K) -> K {
    match operator {
        K::LT => K::GT,
        K::LT_EQ => K::GT_EQ,
        K::GT => K::LT,
        K::GT_EQ => K::LT_EQ,
        same => same,
    }
}

/// A test that is unknown on a missing value and on a list.
fn test(of: Val, op: Op, values: Vec<Val>) -> Predicate {
    let single = !of.one || values.iter().any(|v| !v.one);
    let values = values.into_iter().map(|v| v.term).collect();
    let made = Predicate::test(of.term, op, values, Truth::Unknown);
    if single {
        made.elements(Elements::Single)
    } else {
        made
    }
}

/// Whether a value is one of some others.
fn equal(of: Val, values: Vec<Val>) -> Predicate {
    let ty = match of.ty {
        Ty::Text if of.literal() => values.first().map_or(Ty::Text, |v| v.ty),
        ty => ty,
    };
    let of = converted(&of, ty);
    // A vector is compared whole, where a list of anything else has no answer.
    let vector = ty == Ty::Vector || values.iter().any(|v| v.ty == Ty::Vector);
    if vector || (ty == Ty::Unknown && values.iter().any(finer)) {
        let mut args = vec![of.term];
        args.extend(values.into_iter().map(|v| v.term));
        // A test of what the box gives, so that `!=` can negate it.
        let same = Term::boxed(pure("==", args));
        let yes = vec![Term::constant(Constant::Bool(true))];
        return Predicate::test(same, Op::Eq(None), yes, Truth::Unknown);
    }
    let mut each = Vec::new();
    for value in values {
        if ty == Ty::Unknown && value.text().is_some() {
            each.extend(readings(&value).into_iter().map(|t| Val::one(t, Ty::Text)));
        } else {
            each.push(converted(&value, ty));
        }
    }
    test(of, Op::Eq(None), each)
}

/// Whether a term converts each element of a list.
fn maps(of: &Term) -> bool {
    matches!(under(of.draft(), "call").map(|c| &c.kind), Some(Is::Str(call)) if call == "list_map")
}

/// A date as its milliseconds. A time with more than those is a `date_nanos`,
/// which counts in nanoseconds.
fn since_1970(of: &Val, whole: bool) -> Val {
    let (to, name, ty) = if whole {
        ("int", "TO_LONG", Ty::Long)
    } else {
        ("real", "TO_DOUBLE", Ty::Double)
    };
    let v = || Term::element("v");
    let says = Term::call("cast", vec![v()]).with("to", "string");
    let date = Op::Regex(Case::Exact.into(), Dialect::Re2, "", Span::Whole);
    let date = Predicate::test(
        says,
        date,
        vec![Term::text("[^.]*([.][0-9]{1,3})?Z")],
        Truth::False,
    );
    let count = Term::call("cast", vec![v()])
        .with("to", to)
        .with("unit", "1ms");
    let count = if whole {
        count.with("fraction", "floor")
    } else {
        count
    };
    let each = Term::choose(
        vec![(date, count)],
        Some(Term::boxed(pure(name, vec![v()]))),
    );
    let all = Term::call("list_map", vec![of.term.again()])
        .with("as", "v")
        .with("do", each);
    Val {
        term: if of.one {
            Term::call("get", vec![all, Term::constant(Constant::Int(0))])
        } else {
            some_of_it(all, ty).term
        },
        ty,
        one: of.one,
    }
}

/// The names of the columns something reads.
pub fn read_by(of: &Json, out: &mut Vec<String>) {
    match &of.kind {
        Is::List(items) => items.iter().for_each(|item| read_by(item, out)),
        Is::Object(members) => {
            for (key, value) in members {
                match (key.as_str(), &value.kind) {
                    ("const", _) => {}
                    ("field", Is::Str(name)) => out.push(name.clone()),
                    _ => read_by(value, out),
                }
            }
        }
        _ => {}
    }
}

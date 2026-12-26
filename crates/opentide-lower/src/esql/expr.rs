//! ES|QL's expressions and conditions.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::Catalog;
use opentide_esql::reading::{Expr, Says};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::arithmetic::negated_number;
#[cfg(verus_keep_ghost)]
use super::fits::{
    casts, gives_column, gives_each, gives_expr, gives_opaque, gives_some, keeps, spans,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::same::same;
use super::value::{Length, Ty, Val, length, length_of, number, stored};
use crate::form::{
    Aggregate, Argument, Boxed, Constant, Duration, Json, Op, Predicate, Term, Unknown, Why, copy,
    list,
};
use crate::session::Session;
use crate::words::{Depends, OnFailure, Repeats, Truth};

/// A column of the query: the module's name for it, and what is known of it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one thing the engine knows, and all mix"
)]
pub struct Env {
    /// Those with a name the query has given or read.
    pub columns: Columns,
    /// Whether the index may have others.
    pub open: bool,
    /// Whether these are fields of ECS.
    pub ecs: bool,
    /// Whether `@timestamp` is still the event's.
    pub clock: bool,
    /// Whether the rows are those of time series, not aggregated yet.
    pub series: bool,
}

/// The columns the query has named, each name once.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub struct Columns(pub(super) Vec<(String, Column)>);

#[verus_verify]
impl Columns {
    /// Where a name is.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn find(&self, name: &str) -> Option<usize> {
        let mut i = 0;
        while i < self.0.len() {
            if self.0[i].0.as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// The column of a name.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn get(&self, name: &str) -> Option<&Column> {
        match self.find(name) {
            Some(i) => Some(&self.0[i].1),
            None => None,
        }
    }

    /// Whether a name is one of them.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn has(&self, name: &str) -> bool {
        self.find(name).is_some()
    }

    /// Sets the column of a name.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn insert(&mut self, name: String, column: Column) {
        match self.find(&name) {
            Some(i) => self.0[i].1 = column,
            None => self.0.push((name, column)),
        }
    }

    /// Takes a name away.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn remove(&mut self, name: &str) {
        if let Some(i) = self.find(name) {
            self.0.remove(i);
        }
    }

    /// Every name with its column, in no order that means anything.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn list(&self) -> &[(String, Column)] {
        &self.0
    }

    /// Leaves every name and nothing else that is known of its column.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn forget(&mut self) {
        let mut i = 0;
        while i < self.0.len() {
            self.0[i].1.ty = Ty::Unknown;
            self.0[i].1.one = false;
            i += 1;
        }
    }
}

#[verus_verify]
impl Env {
    /// A column.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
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
        let ty = match ecs_type(name) {
            Some(type_name) if self.open && self.ecs => Ty::mapped(type_name),
            _ => Ty::Unknown,
        };
        Column::made(name, ty, false)
    }
}

/// How the values of a column are ranked.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub struct Aggs {
    /// Those found so far.
    pub made: Vec<Aggregate>,
    /// The columns they read; an expression around them reads the keys.
    pub env: Env,
    /// The condition of the one being read.
    pub only: Option<Predicate>,
    /// The keys: the expression of each, its name and what is known of it.
    pub keys: Vec<(Expr, Column)>,
}

/// One lowering of an ES|QL query.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub struct Lower<'q> {
    /// The draft.
    pub s: Session<'q>,
    /// The query.
    pub text: &'q str,
    /// Each name it writes ([`opentide_esql::reading::Query::names`]).
    pub names: &'q [String],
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
}

/// Where a part stands, as far as the engine reads it by that.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default)]
pub struct Stands {
    /// Whether it is in a condition that chooses rows.
    pub choosing: bool,
    /// Whether it is in one of several comparisons of one operand, which the
    /// engine reads as one `IN`.
    pub several: bool,
    /// Whether it is a condition right under a `NOT`.
    pub under_not: bool,
}

/// A literal as a value.
pub fn constant(of: Constant, ty: Ty) -> Val {
    Val::one(Term::constant(of), ty)
}

/// A whole number as a term.
pub fn whole(n: i64) -> Term {
    Term::constant(Constant::Int(n))
}

/// A box of a call that nothing but its arguments decides.
// unproved(pending #5242)
pub fn pure(name: &str, args: Vec<Term>) -> Boxed {
    let mut given = Vec::with_capacity(args.len());
    for arg in args {
        given.push(Argument::Of(arg));
    }
    pure_of(name, given)
}

/// A box of a call that nothing but its arguments decides, each already said.
// unproved(pending #5242)
pub fn pure_of(name: &str, args: Vec<Argument>) -> Boxed {
    let mut of = Boxed::new(name, Why::Unsupported, args);
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    of
}

/// The values of some expressions, each in turn.
// unproved(pending #5242)
pub fn terms(of: Vec<Val>) -> Vec<Term> {
    let mut terms = Vec::with_capacity(of.len());
    for one in of {
        terms.push(one.term);
    }
    terms
}

/// A text with its ASCII letters in lower case.
pub fn lowercase(of: &str) -> String {
    of.to_ascii_lowercase()
}

/// A text with its ASCII letters in upper case, as a box is called.
pub fn uppercase(of: &str) -> String {
    of.to_ascii_uppercase()
}

/// The type that ECS gives a field.
// unproved(pending #5242)
pub fn ecs_type(name: &str) -> Option<&'static str> {
    opentide_ecs::field(name).map(|field| field.type_name.as_str())
}

/// Whether an expression stands by itself, with no parentheses and no `+`
/// around it.
// unproved(pending #5242)
pub fn is_bare(expr: &Expr) -> bool {
    expr.at.start == expr.outer.start && expr.at.end == expr.outer.end
}

/// The range that two whole numbers of 32 bits are the ends of.
pub fn in_32_bits(of: &Term) -> Predicate {
    let least = vec![whole(i64::from(i32::MIN))];
    let least = Predicate::test(of.again(), Op::Ge, least, Truth::False);
    let most = vec![whole(i64::from(i32::MAX))];
    let most = Predicate::test(of.again(), Op::Le, most, Truth::False);
    Predicate::all(vec![least, most])
}

#[verus_verify]
impl Lower<'_> {
    /// The text of a part of the query.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn of(&self, at: ByteSpan) -> String {
        self.text
            .get(at.start..at.end)
            .unwrap_or_default()
            .to_owned()
    }

    /// Why a value is open, for one field where the answer goes by it.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.s.profile.unknown(name);
        if let Some(field) = field {
            of.id = joined(&of.id, ':', field);
        }
        of
    }

    /// The value of a string.
    // unproved(pending #5242)
    #[expect(clippy::unused_self, reason = "one of the readers of an expression")]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            match r {
                    Some(s) => meaning::text_literal(*expr) == Some(s@),
                    None => meaning::text_literal(*expr) is None,
                },
    )]
    pub(super) fn string(&self, expr: &Expr) -> Option<String> {
        match &expr.says {
            Says::Text(of) => of.clone(),
            _ => None,
        }
    }

    /// The values of some expressions, in order.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            gives_each(*old(self), r@, of@, stands),
    )]
    pub(super) fn values(&mut self, of: &[Expr], stands: Stands) -> Vec<Val> {
        let mut values = Vec::with_capacity(of.len());
        let mut i = 0;
        while i < of.len() {
            values.push(self.value(&of[i], stands));
            i += 1;
        }
        values
    }

    /// An expression as a value.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            gives_expr(*old(self), r, *expr, stands),
    )]
    pub(super) fn value(&mut self, expr: &Expr, stands: Stands) -> Val {
        let key = self.key(expr);
        let mut of = match key {
            Some(key) => key,
            None => self.value_of(expr, stands),
        };
        of.term = of.term.at(self.s.place(expr.at), self.s.via());
        of
    }

    /// The key of a `STATS` that an expression beside its aggregates repeats.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            self.aggs is None ==> r is None,
    )]
    fn key(&self, expr: &Expr) -> Option<Val> {
        let aggs = self.aggs.as_ref()?;
        if matches!(expr.says, Says::Name(_)) {
            return None;
        }
        let mut i = 0;
        while i < aggs.keys.len() {
            let (asked, key) = &aggs.keys[i];
            if same(asked, expr) {
                return Some(column_value(key));
            }
            i += 1;
        }
        None
    }

    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            gives_expr(*old(self), r, *expr, stands),
    )]
    fn value_of(&mut self, expr: &Expr, stands: Stands) -> Val {
        match &expr.says {
            Says::Null => constant(Constant::Missing, Ty::Null),
            Says::Bool(of) => constant(Constant::Bool(*of), Ty::Bool),
            Says::Number(written) => match number(written) {
                Some((of, ty)) => constant(of, ty),
                None => self.opaque(expr),
            },
            Says::Text(Some(of)) => constant(Constant::Text(of.clone()), Ty::Text),
            Says::Interval(..) => match self.fixed_span(expr) {
                Some(of) => constant(Constant::Duration(Duration(of)), Ty::Span),
                None => self.opaque(expr),
            },
            Says::List(items) => self.array(expr, items, stands),
            // Beside aggregates only the keys are columns.
            Says::Name(Some(name)) if self.aggs.is_some() && !self.env.columns.has(name) => {
                self.opaque(expr)
            }
            Says::Name(Some(name)) => column_value(&self.env.column(name)),
            Says::Minus(of) => self.negative(of, stands),
            Says::Chain(first, rest) => {
                let mut left = self.value(first, stands);
                let mut i = 0;
                while i < rest.len() {
                    left = self.computed(left, rest[i].0, &rest[i].1, stands);
                    i += 1;
                }
                left
            }
            Says::Cast(of, to) => self.cast(expr, of, to, stands),
            Says::Call(call) => self.call(call, expr.at, stands),
            Says::Compare(..)
            | Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::In(..)
            | Says::InQuery(..)
            | Says::InTuples(..)
            | Says::IsNull(..)
            | Says::Like(_)
            | Says::Match(..) => Val::one(Term::bool(self.condition(expr, stands)), Ty::Bool),
            Says::Text(None)
            | Says::Name(None)
            | Says::Parameter
            | Says::Star
            | Says::Options
            | Says::Deep
            | Says::Broken => self.opaque(expr),
        }
    }

    /// `::` and the conversions it stands for.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            casts(*expr, *of, to@) ==> gives_expr(*old(self), r, *expr, stands),
    )]
    pub(super) fn cast(&mut self, expr: &Expr, of: &Expr, to: &str, stands: Stands) -> Val {
        let Some(function) = cast_function(to) else {
            return self.opaque(expr);
        };
        self.function(&function, alone(of), expr.at, stands)
    }

    /// Something whose value the query's text does not give: a parameter, a
    /// part that is too deep, a name or a text that does not read. A box of its
    /// text, which takes the event's row where it may read a column.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            gives_opaque(*self, r, *expr),
    )]
    pub(super) fn opaque(&self, expr: &Expr) -> Val {
        let mut args = Vec::new();
        if expr.has_name || matches!(expr.says, Says::Name(_) | Says::Deep) {
            args.push(Argument::Row);
        }
        let mut of = pure_of(&self.of(expr.at), args);
        if expr.has_parameter {
            of.why = Why::Unresolved;
        }
        Val {
            term: Term::boxed(of),
            ty: Ty::Unknown,
            one: false,
        }
    }

    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            expr.says matches Says::List(items) && items@ == parts@ ==> gives_expr(*old(self), r, *expr, stands),
    )]
    fn array(&mut self, expr: &Expr, parts: &[(bool, Expr)], stands: Stands) -> Val {
        let (mut items, mut ty) = (Vec::new(), Ty::Unknown);
        let mut i = 0;
        while i < parts.len() {
            let (minus, part) = &parts[i];
            let of = match &part.says {
                Says::Number(written) if *minus => number(&negated_number(written)),
                Says::Number(written) => number(written),
                _ => {
                    let of = self.value(part, stands);
                    match of.term.as_constant() {
                        Some((json, None)) => Some((Constant::Json(copy(json)), of.ty)),
                        _ => None,
                    }
                }
            };
            let Some((of, of_ty)) = of else {
                return self.opaque(expr);
            };
            let of = Term::constant(of);
            let Some((json, _)) = of.as_constant() else {
                return self.opaque(expr);
            };
            items.push(copy(json));
            ty = if matches!(ty, Ty::Unknown) {
                of_ty
            } else {
                ty.with(of_ty)
            };
            i += 1;
        }
        let ty = type_of_items(&items, ty);
        Val {
            term: Term::constant(Constant::Json(list(items))),
            ty,
            one: false,
        }
    }

    /// The nanoseconds of a span a query writes, where it always has as many.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(n) ==> expr.says is Interval || expr.says is Text,
            r matches Some(n) ==> (expr.says is Interval ==> meaning::interval_value(*expr)
                    == Value::Duration(n as int)),
    )]
    pub(super) fn fixed_span(&self, expr: &Expr) -> Option<i64> {
        match self.span(expr) {
            Some(of) => of.fixed(),
            None => None,
        }
    }

    /// The span a query writes, as an interval or in a text.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            spans(*expr, r),
    )]
    pub(super) fn span(&self, expr: &Expr) -> Option<Length> {
        match &expr.says {
            Says::Interval(count, unit) => length(count, unit),
            Says::Text(_) => length_of(&self.string(expr)?),
            _ => None,
        }
    }

    /// How the values of a column are ranked.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn rank(&self, of: &Val) -> Rank {
        match of.ty {
            Ty::Ip | Ty::Version => Rank::Other,
            Ty::Unknown => Rank::Open(self.unknown("mapping", of.column())),
            _ => Rank::Own,
        }
    }
}

/// The function that a conversion's type stands for.
// unproved(pending #5242)
fn cast_function(to: &str) -> Option<String> {
    Catalog::cached()
        .cast_type(to)
        .map(|row| row.function.clone())
}

/// One expression as a call's arguments.
fn alone(of: &Expr) -> &[Expr] {
    std::slice::from_ref(of)
}

/// A list, or nothing where it is empty.
// unproved(pending #5242)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.ty == ty && !r.one,
        gives_some(of, r),
)]
pub(super) fn some_of_it(of: Term, ty: Ty) -> Val {
    let size = Term::call("size", vec![of.again()]);
    let there = Predicate::test(size, Op::Gt, vec![whole(0)], Truth::False);
    Val {
        term: Term::choose(vec![(there, of)], None),
        ty,
        one: false,
    }
}

/// The names of the columns something reads.
// unproved(pending #5242)
pub fn read_by(of: &Json, out: &mut Vec<String>) {
    match &of.kind {
        Is::List(items) => {
            let mut i = 0;
            while i < items.len() {
                read_by(&items[i], out);
                i += 1;
            }
        }
        Is::Object(members) => {
            let mut i = 0;
            while i < members.len() {
                let (key, value) = &members[i];
                if key == "field"
                    && let Is::Str(name) = &value.kind
                {
                    out.push(name.clone());
                } else if key != "const" {
                    read_by(value, out);
                }
                i += 1;
            }
        }
        _ => {}
    }
}

/// Two texts with a mark between them.
// unproved(pending #5242)
pub fn joined(of: &str, by: char, more: &str) -> String {
    let mut joined = String::from(of);
    joined.push(by);
    joined.push_str(more);
    joined
}

/// A column as a value.
// unproved(pending #5242)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        gives_column(r, *of),
)]
fn column_value(of: &Column) -> Val {
    Val {
        term: Term::field(&of.stored, None),
        ty: of.ty,
        one: of.one,
    }
}

/// The type of a list's elements: that of a text or a truth value where the
/// first is one.
// unproved(pending #5242)
fn type_of_items(items: &[Json], ty: Ty) -> Ty {
    if items.is_empty() {
        return ty;
    }
    match &items[0].kind {
        Is::Str(_) => Ty::Text,
        Is::Bool(_) => Ty::Bool,
        _ => ty,
    }
}

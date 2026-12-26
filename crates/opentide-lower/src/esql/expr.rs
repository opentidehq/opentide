//! ES|QL's expressions and conditions.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::Catalog;
use opentide_esql::reading::{Call, Expr, Kind, Says, Sign};
use opentide_mir::Kind as Is;

use super::compared::converted;
use super::value::{
    DAY, Length, Ty, Val, digits_of, has_every_ipv4, java_format, length, length_of, number, stored,
};
use crate::form::{
    Aggregate, Argument, Boxed, Constant, Duration, Json, Op, Predicate, Term, Unknown, Why, copy,
    list, under,
};
use crate::profile::{Given, Lowers, Signature, asks};
use crate::session::Session;
use crate::words::{Case, Depends, Dialect, OnFailure, Repeats, Span, Truth};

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
#[derive(Debug, Clone, Default)]
pub struct Columns(Vec<(String, Column)>);

impl Columns {
    /// Where a name is.
    // unproved(pending #5242)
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
    pub fn get(&self, name: &str) -> Option<&Column> {
        match self.find(name) {
            Some(i) => Some(&self.0[i].1),
            None => None,
        }
    }

    /// Whether a name is one of them.
    // unproved(pending #5242)
    pub fn has(&self, name: &str) -> bool {
        self.find(name).is_some()
    }

    /// Sets the column of a name.
    // unproved(pending #5242)
    pub fn insert(&mut self, name: String, column: Column) {
        match self.find(&name) {
            Some(i) => self.0[i].1 = column,
            None => self.0.push((name, column)),
        }
    }

    /// Takes a name away.
    // unproved(pending #5242)
    pub fn remove(&mut self, name: &str) {
        if let Some(i) = self.find(name) {
            self.0.remove(i);
        }
    }

    /// Every name with its column, in no order that means anything.
    pub fn list(&self) -> &[(String, Column)] {
        &self.0
    }

    /// Leaves every name and nothing else that is known of its column.
    // unproved(pending #5242)
    pub fn forget(&mut self) {
        let mut i = 0;
        while i < self.0.len() {
            self.0[i].1.ty = Ty::Unknown;
            self.0[i].1.one = false;
            i += 1;
        }
    }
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
        let ty = match ecs_type(name) {
            Some(type_name) if self.open && self.ecs => Ty::mapped(type_name),
            _ => Ty::Unknown,
        };
        Column::made(name, ty, false)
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

pub fn constant(of: Constant, ty: Ty) -> Val {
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

/// The text of an expression, whatever its spaces and letter case.
pub fn plainly(of: &str) -> String {
    of.split_whitespace().collect::<String>().to_lowercase()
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
// unproved(pending #5242)
pub fn lowercase(of: &str) -> String {
    of.to_ascii_lowercase()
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
    let than =
        |op: Op, n: i32| Predicate::test(of.again(), op, vec![whole(i64::from(n))], Truth::False);
    Predicate::all(vec![than(Op::Ge, i32::MIN), than(Op::Le, i32::MAX)])
}

impl Lower<'_> {
    /// The text of a part of the query.
    pub fn of(&self, at: ByteSpan) -> String {
        self.text
            .get(at.start..at.end)
            .unwrap_or_default()
            .to_owned()
    }

    /// Why a value is open, for one field where the answer goes by it.
    // unproved(pending #5242)
    pub fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.s.profile.unknown(name);
        if let Some(field) = field {
            of.id = format!("{}:{field}", of.id);
        }
        of
    }

    /// The value of a string.
    // unproved(pending #5242)
    #[expect(clippy::unused_self, reason = "one of the readers of an expression")]
    pub fn string(&self, expr: &Expr) -> Option<String> {
        match &expr.says {
            Says::Text(of) => of.clone(),
            _ => None,
        }
    }

    /// The values of some expressions, in order.
    // unproved(pending #5242)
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
    pub fn value(&mut self, expr: &Expr, stands: Stands) -> Val {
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
    fn key(&self, expr: &Expr) -> Option<Val> {
        let aggs = self.aggs.as_ref()?;
        if matches!(expr.says, Says::Name(_)) {
            return None;
        }
        let says = plainly(&self.of(expr.at));
        let (_, key) = aggs.keys.iter().find(|(text, _)| *text == says)?;
        Some(Val {
            term: Term::field(&key.stored, None),
            ty: key.ty,
            one: key.one,
        })
    }

    // unproved(pending #5242)
    fn value_of(&mut self, expr: &Expr, stands: Stands) -> Val {
        match &expr.says {
            Says::Null => constant(Constant::Missing, Ty::Null),
            Says::Bool(of) => constant(Constant::Bool(*of), Ty::Bool),
            Says::Number(written) => match number(written) {
                Some((of, ty)) => constant(of, ty),
                None => self.opaque(expr),
            },
            Says::Text(Some(of)) => constant(Constant::Text(of.clone()), Ty::Text),
            Says::Interval(..) => match self.span(expr).and_then(Length::fixed) {
                Some(of) => constant(Constant::Duration(Duration(of)), Ty::Span),
                _ => self.opaque(expr),
            },
            Says::List(items) => self.array(expr, items, stands),
            // Beside aggregates only the keys are columns.
            Says::Name(Some(name)) if self.aggs.is_some() && !self.env.columns.has(name) => {
                self.opaque(expr)
            }
            Says::Name(Some(name)) => {
                let of = self.env.column(name);
                Val {
                    term: Term::field(&of.stored, None),
                    ty: of.ty,
                    one: of.one,
                }
            }
            Says::Minus(of) => self.negative(of, stands),
            Says::Chain(first, rest) => {
                let mut left = self.value(first, stands);
                for (sign, right) in rest {
                    left = self.computed(left, *sign, right, stands);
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

    /// Something whose value the query's text does not give: a parameter.
    // unproved(pending #5242)
    fn opaque(&self, expr: &Expr) -> Val {
        let why = if expr.has_parameter {
            Why::Unresolved
        } else {
            Why::Unsupported
        };
        let of = Boxed::new(&self.of(expr.at), why, Vec::new());
        Val {
            term: Term::boxed(of),
            ty: Ty::Unknown,
            one: false,
        }
    }

    // unproved(pending #5242)
    fn array(&mut self, expr: &Expr, parts: &[(bool, Expr)], stands: Stands) -> Val {
        let (mut items, mut ty) = (Vec::new(), Ty::Unknown);
        for (minus, part) in parts {
            let of = match &part.says {
                Says::Number(written) if *minus => number(&format!("-{written}")),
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
            ty = if ty == Ty::Unknown {
                of_ty
            } else {
                ty.with(of_ty)
            };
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
    // unproved(pending #5242)
    pub fn span(&self, expr: &Expr) -> Option<Length> {
        match &expr.says {
            Says::Interval(count, unit) => length(count, unit),
            Says::Text(_) => length_of(&self.string(expr)?),
            _ => None,
        }
    }

    /// `-a`.
    // unproved(pending #5242)
    fn negative(&mut self, operand: &Expr, stands: Stands) -> Val {
        if let Says::Number(written) = &operand.says
            && let Some((of, ty)) = number(&format!("-{written}"))
        {
            return constant(of, ty);
        }
        if let Some(of) = self.span(operand).and_then(Length::fixed)
            && let Some(of) = of.checked_neg()
        {
            return constant(Constant::Duration(Duration(of)), Ty::Span);
        }
        let of = self.value(operand, stands);
        self.narrow |= matches!(of.ty, Ty::Int | Ty::Unknown);
        let (ty, one) = (of.ty, of.one);
        Val {
            ty,
            one,
            ..self.filled("operator", "neg", "-", vec![of])
        }
    }

    // unproved(pending #5242)
    fn computed(&mut self, left: Val, operator: Sign, right: &Expr, stands: Stands) -> Val {
        // A month has no fixed length, and neither has a date plus one.
        let months = matches!(self.span(right), Some(Length::Months(_)));
        if months
            || matches!(
                left.ty,
                Ty::Other | Ty::Ip | Ty::Version | Ty::Vector | Ty::Summary
            )
        {
            let sign = if operator == Sign::Plus { "+" } else { "-" };
            // A text that names a column would say that every row has one answer.
            let right = if months {
                Term::text(&self.of(right.outer))
            } else {
                self.value(right, stands).term
            };
            let args = vec![left.term, right];
            let of = pure(sign, args);
            return Val::one(Term::boxed(of), if months { Ty::Time } else { Ty::Unknown });
        }
        let right = self.value(right, stands);
        let ty = if right.ty == Ty::Span && left.ty == Ty::Unknown {
            Ty::Time
        } else {
            left.ty.with(right.ty)
        };
        self.narrow |= matches!(ty, Ty::Int | Ty::Unknown) && !(left.literal() && right.literal());
        let args = |left: Val, right: Val| vec![left.term, right.term];
        let term = match operator {
            Sign::Minus => Term::call("subtract", args(left, right)),
            Sign::Times => Term::call("multiply", args(left, right)),
            Sign::Modulo => {
                return Val::one(
                    self.filled("operator", "mod", "%", vec![left, right]).term,
                    ty,
                );
            }
            Sign::Over => {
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
            Sign::Plus => Term::call("add", args(left, right)),
        };
        Val::one(term, ty)
    }

    // unproved(pending #5242)
    fn cast(&mut self, expr: &Expr, of: &Expr, to: &str, stands: Stands) -> Val {
        let row = Catalog::cached().cast_type(to);
        let Some(function) = row.map(|row| row.function.clone()) else {
            return self.opaque(expr);
        };
        self.function(&function, std::slice::from_ref(of), expr.at, stands)
    }

    /// A call of a function by its row.
    // unproved(pending #5242)
    fn call(&mut self, call: &Call, at: ByteSpan, stands: Stands) -> Val {
        if call.kind == Kind::Unknown {
            let args = call.args.iter().map(|n| self.argument(n, stands)).collect();
            let of = Boxed::new(&call.name.to_ascii_uppercase(), Why::Unresolved, args);
            return Val {
                term: Term::boxed(of),
                ty: Ty::Unknown,
                one: false,
            };
        }
        if call.kind == Kind::Aggregate && self.aggs.is_some() {
            return self.aggregated(&call.name, &call.args, at, stands);
        }
        self.function(&call.name, &call.args, at, stands)
    }

    /// An argument of a box.
    // unproved(pending #5242)
    fn argument(&mut self, expr: &Expr, stands: Stands) -> Argument {
        match expr.says {
            Says::Star | Says::Options => Argument::Of(Term::text(&self.of(expr.at))),
            _ => Argument::Of(self.value(expr, stands).term),
        }
    }

    /// A box of a call, with what its row says of it.
    // unproved(pending #5242)
    pub fn boxed(
        &mut self,
        function: &str,
        args: &[Expr],
        says: Option<&Signature>,
        stands: Stands,
    ) -> Val {
        let name = function.to_ascii_uppercase();
        let args = args.iter().map(|n| self.argument(n, stands)).collect();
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

    // unproved(pending #5242)
    fn function(&mut self, function: &str, args: &[Expr], at: ByteSpan, stands: Stands) -> Val {
        let profile = self.s.profile;
        let Some(row) = profile.row("function", function) else {
            return self.boxed(function, args, None, stands);
        };
        let options = args.iter().any(|n| n.says == Says::Options);
        let gives = row.gives.as_deref().unwrap_or_default();
        match &row.lowers {
            Lowers::Box(says) => {
                let of = self.boxed(function, args, Some(says), stands);
                Val {
                    ty: Ty::read(gives.trim_end_matches(['*', '[', ']'])),
                    one: !gives.is_empty() && !gives.ends_with(['*', ']']),
                    ..of
                }
            }
            Lowers::Code(_) if !options => {
                self.coded(function, args, at, stands).unwrap_or_else(|| {
                    let of = self.boxed(function, args, None, stands);
                    // What is not read here is still a function of its arguments.
                    let term = of
                        .term
                        .with("reads", "args")
                        .with("same_answer", "always")
                        .with("on_failure", "missing");
                    Val { term, ..of }
                })
            }
            Lowers::Test(_) if function == "cidr_match" => self
                .in_networks(args, stands)
                .unwrap_or_else(|| self.boxed(function, args, None, stands)),
            Lowers::Term(_) if function == "exp" => self
                .power_of_e(args, stands)
                .unwrap_or_else(|| self.boxed(function, args, None, stands)),
            // A call of nothing is no term.
            Lowers::Term(_) | Lowers::Test(_)
                if !(options || args.is_empty() && function == "coalesce") =>
            {
                let values = args.iter().map(|n| self.value(n, stands)).collect();
                self.filled("function", function, function, values)
            }
            _ => self.boxed(function, args, None, stands),
        }
    }

    /// A row's expression over these arguments, or a box where they do not fit.
    // unproved(pending #5242)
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
        // A template that leaves an argument out does not stand for the call.
        let takes_all = |template| {
            let asks = asks(template);
            asks.rest || asks.least == holes.len()
        };
        let term = match (&row.lowers, row.fill(&holes)) {
            (Lowers::Test(template), Some(of)) if takes_all(template) => {
                Term::bool(Predicate::from_json(of))
            }
            (Lowers::Term(template), Some(of)) if takes_all(template) => Term::from_json(of),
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
    // unproved(pending #5242)
    pub fn rank(&self, of: &Val) -> Rank {
        match of.ty {
            Ty::Ip | Ty::Version => Rank::Other,
            Ty::Unknown => Rank::Open(self.unknown("mapping", of.column())),
            _ => Rank::Own,
        }
    }

    /// `CIDR_MATCH`. An IPv4 address is the IPv6 one it maps to, and a null
    /// network leaves the answer unknown.
    // unproved(pending #5242)
    fn in_networks(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        let (of, blocks) = args.split_first()?;
        let of = self.value(of, stands);
        let mut networks = Vec::new();
        for block in blocks {
            let block = self.value(block, stands);
            if block.ty == Ty::Null {
                for unread in args {
                    self.s
                        .leave_out(unread.outer, "the answer is null whatever it says");
                }
                return Some(constant(Constant::Missing, Ty::Null));
            }
            if block.text().is_some_and(has_every_ipv4) {
                networks.push(constant(Constant::Text("0.0.0.0/0".to_owned()), Ty::Text));
            }
            networks.push(block);
        }
        let mut given = vec![of];
        given.extend(networks);
        Some(self.filled("function", "cidr_match", "cidr_match", given))
    }

    /// `EXP`.
    // unproved(pending #5242)
    fn power_of_e(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        let [of] = args else { return None };
        let of = self.value(of, stands);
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
    // unproved(pending #5242)
    fn rounded(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        let of = self.value(args.first()?, stands);
        let digits = match args.get(1) {
            Some(digits) => self.value(digits, stands).int()?,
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

    /// The functions whose lowering goes by what the query writes. `None` where
    /// it does not write what one needs: a box.
    // unproved(pending #5242)
    #[expect(clippy::too_many_lines, reason = "one arm for each row")]
    fn coded(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Option<Val> {
        let of = match function {
            "case" if args.len() > 1 => self.case(args, stands),
            "case" => self.boxed(function, args, None, stands),
            "match" | "match_phrase" => {
                let [field, query] = args else { return None };
                let of = self.matches(field, query, function == "match_phrase", stands);
                Val::one(Term::bool(of), Ty::Bool)
            }
            "kql" | "qstr" => self.held(function, args, at)?,
            "greatest" | "least" => {
                let given: Vec<Val> = args.iter().map(|n| self.value(n, stands)).collect();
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
                [of] => Val::one(
                    Term::call("log", vec![self.value(of, stands).term]),
                    Ty::Double,
                ),
                [base, of] => {
                    let base = self.value(base, stands);
                    let n = base
                        .number()
                        .filter(|n| *n > 0.0 && (*n - 1.0).abs() > 0.0)?;
                    let base = base.int().map_or_else(|| Constant::Real(n), Constant::Int);
                    let base = copy(Term::constant(base).as_constant()?.0);
                    let of = self.value(of, stands).term;
                    Val::one(Term::call("log", vec![of]).with("base", base), Ty::Double)
                }
                _ => return None,
            },
            "round" if args.len() < 3 => self.rounded(args, stands)?,
            "substring" if args.len() < 4 => {
                let of = self.value(args.first()?, stands).term;
                let start = self.value(args.get(1)?, stands).int()?;
                let from = if start >= 0 {
                    whole((start - 1).max(0))
                } else {
                    let end = chars("length", vec![of.again()]);
                    let from = Term::call("add", vec![end, whole(start)]);
                    Term::call("greatest", vec![whole(0), from])
                };
                let mut given = vec![of, from];
                if let Some(count) = args.get(2) {
                    given.push(self.value(count, stands).term);
                }
                Val::one(chars("substring", given), Ty::Text)
            }
            "locate" => {
                let [of, what] = args else { return None };
                let (of, what) = (self.value(of, stands), self.value(what, stands));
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
                let (what, new) = (self.string(what)?, self.value(new, stands));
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
                let of = self.value(of, stands).term;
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
                let of = self.value(of, stands).term;
                let term = Term::call("hash", vec![of]).with("algorithm", algorithm.as_str());
                Val::one(term, Ty::Text)
            }
            "field_extract" => {
                let [field, key] = args else { return None };
                let key = self.string(key)?;
                let field = self.value(field, stands);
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
                let given = args
                    .iter()
                    .map(|n| self.value(n, stands))
                    .collect::<Vec<_>>();
                let ty = given.first()?.ty;
                let all = Term::call("list_concat", given.into_iter().map(|v| v.term).collect());
                some_of_it(Term::call("list_distinct", vec![all]), ty)
            }
            "mv_sort" if args.len() < 3 => {
                let descending = args.get(1).map(|order| self.string(order));
                match descending {
                    None => {}
                    Some(Some(order)) if order.eq_ignore_ascii_case("asc") => {}
                    Some(_) => return None,
                }
                let of = self.value(args.first()?, stands);
                let sorted = Term::call("list_sort", vec![of.term.again()]);
                let boxed = Term::boxed(pure("MV_SORT", vec![of.term.again()]));
                let term = self.rank(&of).choose(sorted, boxed);
                Val { term, ..of }
            }
            "mv_slice" if args.len() < 4 => {
                let start = self.value(args.get(1)?, stands).int()?;
                let end = self.value(args.get(2)?, stands).int()?;
                if start < 0 || end < start {
                    return None;
                }
                let of = self.value(args.first()?, stands);
                let count = whole(end - start + 1);
                some_of_it(
                    Term::call("slice", vec![of.term, whole(start), count]),
                    of.ty,
                )
            }
            "date_diff" => self.date_diff(args, stands)?,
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
                let of = converted(&self.value(of, stands), Ty::Time).term;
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
                self.formatted(&format, of, stands)?
            }
            "day_name" | "month_name" => {
                let [of] = args else { return None };
                self.formatted(if function == "day_name" { "%A" } else { "%B" }, of, stands)?
            }
            "date_parse" => {
                let [format, of] = args else { return None };
                let format = java_format(&self.string(format)?)?;
                // Without a year it is 1970, and a module has no word for that.
                if !format.contains("%Y") {
                    return None;
                }
                let of = self.value(of, stands).term;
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
                self.truncated(span, of, stands)?
            }
            "bucket" => {
                let [of, span] = args else { return None };
                self.truncated(span, of, stands)?
            }
            "tbucket" => {
                let [span] = args else { return None };
                let of = self.env.column("@timestamp");
                self.binned(
                    span,
                    Val::one(Term::field(&of.stored, None), Ty::Time),
                    stands,
                )?
            }
            "to_dateperiod" | "to_timeduration" => {
                let [of] = args else { return None };
                let of = self.span(of)?.fixed()?;
                constant(Constant::Duration(Duration(of)), Ty::Span)
            }
            _ => return None,
        };
        Some(of)
    }

    /// A format of no letters has no word in a module.
    // unproved(pending #5242)
    fn formatted(&mut self, format: &str, of: &Expr, stands: Stands) -> Option<Val> {
        if format.is_empty() {
            return None;
        }
        let of = converted(&self.value(of, stands), Ty::Time).term;
        let term = Term::call("format_time", vec![of]).with("format", format);
        Some(Val::one(term, Ty::Text))
    }

    // unproved(pending #5242)
    fn truncated(&mut self, span: &Expr, of: &Expr, stands: Stands) -> Option<Val> {
        let of = converted(&self.value(of, stands), Ty::Time);
        self.binned(span, of, stands)
    }

    /// The start of the span a value is in.
    // unproved(pending #5242)
    fn binned(&mut self, span: &Expr, of: Val, stands: Stands) -> Option<Val> {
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
                let width = self.value(span, stands);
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

    // unproved(pending #5242)
    fn date_diff(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        let [unit, from, to] = args else { return None };
        let unit = self.string(unit)?.to_ascii_lowercase();
        let from = converted(&self.value(from, stands), Ty::Time).term;
        let to = converted(&self.value(to, stands), Ty::Time).term;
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

    // unproved(pending #5242)
    fn case(&mut self, args: &[Expr], stands: Stands) -> Val {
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
            let when = self.condition(when, stands);
            let then = self.value(then, stands);
            seen(&then);
            cases.push((when, then.term));
        }
        let otherwise = last.first().map(|last| self.value(last, stands));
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

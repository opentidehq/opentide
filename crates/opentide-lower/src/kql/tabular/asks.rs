//! What an aggregate that is covered asks of its rows, and the aggregate of a module that says
//! it (#5243). What the proof is said of is in `kql::grouped::asked`.
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::Via;
use crate::form::{
    Agg, Aggregate, Choice, Constant, Duration, From, Json, Limit, Plan, Term, under,
};
use crate::kql::aggregate::made_of;
use crate::kql::calls::unless_empty;
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    Beside, Made, argument_at, collects, fits_type, is_base, is_most, is_percentile, limit_at,
    most_held, percent_at, reads_from, rest_of, result_type, said, which_of,
};
#[cfg(verus_keep_ghost)]
use crate::kql::tabular::after::{finishes, lemma_finishes_at};
use crate::kql::tabular::after::{unless_nothing, unless_null};
use crate::kql::tree::{Argument, Call, Expr, Of, Says, Stands};
use crate::kql::types::Type;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, is_node, lemma_count};
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, put_in};
use crate::profile::Profile;
use crate::words::{Dir, Method, OfOne, Over, Place};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form as means_form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;

/// What an aggregate gives of the values it reads.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::kql) enum Which {
    /// How many rows there are.
    Rows,
    /// How many different values.
    Distinct,
    /// The same, as an estimate: `dcount`.
    Near,
    /// The values, each time.
    List,
    /// The different values.
    Set,
    /// Their sum.
    Sum,
    /// The least.
    Min,
    /// The greatest.
    Max,
    /// Their mean.
    Avg,
    /// Their standard deviation, as a sample.
    Stdev,
    /// The same, of all there are.
    StdevAll,
    /// Their variance, as a sample.
    Variance,
    /// The same, of all there are.
    VarianceAll,
    /// One that the engine picks.
    Any,
    /// The one that so many in a hundred are at most.
    Percentile,
}

/// What a call of such an aggregate asks.
#[verus_verify]
pub(in crate::kql) struct Asks<'a> {
    pub(in crate::kql) which: Which,
    pub(in crate::kql) call: &'a Call,
    /// What it reads of each row, but for one that counts the rows.
    pub(in crate::kql) value: Option<&'a Expr>,
    /// Its test: it reads only the rows that this is true of.
    pub(in crate::kql) test: Option<&'a Expr>,
    /// How many values it gives at most, and whether the query says so.
    pub(in crate::kql) most: u32,
    pub(in crate::kql) stated: bool,
    /// Of how many in a hundred a percentile is.
    pub(in crate::kql) percent: Option<&'a Constant>,
}

/// The aggregate by its name, and whether its name says that it has a test.
#[verus_spec(r =>
    ensures
        r == which_of(name@),
)]
fn which_is(name: &str) -> Option<(Which, bool)> {
    proof! {
        reveal(which_of);
    }
    if name == "count" {
        Some((Which::Rows, false))
    } else if name == "countif" {
        Some((Which::Rows, true))
    } else if name == "dcount" {
        Some((Which::Near, false))
    } else if name == "dcountif" {
        Some((Which::Near, true))
    } else if name == "count_distinct" {
        Some((Which::Distinct, false))
    } else if name == "count_distinctif" {
        Some((Which::Distinct, true))
    } else if name == "make_list" || name == "makelist" {
        Some((Which::List, false))
    } else if name == "make_list_if" {
        Some((Which::List, true))
    } else if name == "make_set" || name == "makeset" {
        Some((Which::Set, false))
    } else if name == "make_set_if" {
        Some((Which::Set, true))
    } else if name == "sum" {
        Some((Which::Sum, false))
    } else if name == "sumif" {
        Some((Which::Sum, true))
    } else if name == "min" {
        Some((Which::Min, false))
    } else if name == "minif" {
        Some((Which::Min, true))
    } else if name == "max" {
        Some((Which::Max, false))
    } else if name == "maxif" {
        Some((Which::Max, true))
    } else if name == "avg" {
        Some((Which::Avg, false))
    } else if name == "avgif" {
        Some((Which::Avg, true))
    } else if name == "stdev" {
        Some((Which::Stdev, false))
    } else if name == "stdevif" {
        Some((Which::Stdev, true))
    } else if name == "stdevp" {
        Some((Which::StdevAll, false))
    } else if name == "variance" {
        Some((Which::Variance, false))
    } else if name == "varianceif" {
        Some((Which::Variance, true))
    } else if name == "variancep" {
        Some((Which::VarianceAll, false))
    } else if name == "variancepif" {
        Some((Which::VarianceAll, true))
    } else if name == "anyif" || name == "take_anyif" {
        Some((Which::Any, true))
    } else if name == "any" || name == "take_any" {
        Some((Which::Any, false))
    } else if name == "percentile" {
        Some((Which::Percentile, false))
    } else {
        None
    }
}

/// How many values a list or a set holds where no argument says so.
#[verus_spec(r =>
    ensures
        r == most_held(name@),
)]
pub(in crate::kql) fn most_of(name: &str) -> u32 {
    if name == "makelist" || name == "makeset" {
        128
    } else {
        1_048_576
    }
}

/// The argument with this number.
#[verus_spec(r =>
    ensures
        r is Some == argument_at(*call, at as int) is Some,
        r matches Some(e) ==> argument_at(*call, at as int) == Some(*e),
)]
pub(super) fn argument(call: &Call, at: usize) -> Option<&Expr> {
    if at >= call.args.len() {
        return None;
    }
    match &call.args[at] {
        Argument::Of(of) => {
            if matches!(of.says, Says::Star) {
                None
            } else {
                Some(of)
            }
        }
        _ => None,
    }
}

/// How many values the argument with this number says: a number that the query writes, and
/// that Kusto takes.
#[verus_spec(r =>
    ensures
        r is Some == limit_at(*call, at as int) is Some,
        r matches Some(n) ==> limit_at(*call, at as int) == Some(n as nat),
)]
fn limit(call: &Call, at: usize) -> Option<u32> {
    let of = argument(call, at)?;
    match &of.says {
        Says::Literal(literal) => match &literal.value {
            Some((Constant::Int(n), _)) => {
                if 1 <= *n && *n <= 1_048_576 {
                    #[expect(
                        clippy::cast_possible_truncation,
                        clippy::cast_sign_loss,
                        reason = "a proof reads a cast, and the number is from 1 to 1,048,576"
                    )]
                    Some(*n as u32)
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Of how many in a hundred the argument with this number says that a percentile is.
#[verus_spec(r =>
    ensures
        r is Some == percent_at(*call, at as int) is Some,
        r matches Some(p) ==> Some(percent_value(*p)) == percent_at(*call, at as int),
)]
pub(super) fn percent(call: &Call, at: usize) -> Option<&Constant> {
    let of = argument(call, at)?;
    let Says::Literal(literal) = &of.says else {
        return None;
    };
    let (value, _) = literal.value.as_ref()?;
    let fits = match value {
        Constant::Int(n) => 0 <= *n && *n <= 100,
        // The bits of a number from 0 are in the order of their numbers: these are 100's.
        Constant::Real(x) => x.to_bits() <= 0x4059_0000_0000_0000,
        _ => false,
    };
    if fits { Some(value) } else { None }
}

/// What an expression asks, where it is a call of such an aggregate.
#[verus_spec(r =>
    ensures
        r is Some == said(*of) is Some,
        r matches Some(a) ==> said(*of) == Some(a.said()) && of.says == Says::Call(*a.call),
)]
#[expect(
    clippy::collapsible_if,
    clippy::bool_to_int_with_if,
    reason = "Verus reads no `let` chain, and no number of a `bool`"
)]
pub(in crate::kql) fn asks_of(of: &Expr) -> Option<Asks<'_>> {
    let Says::Call(call) = &of.says else {
        return None;
    };
    if let Stands::Let(one) = &call.stands {
        if let Of::Function(_) = &one.of {
            return None;
        }
    }
    let (which, tests) = which_is(&call.name)?;
    let reads = !matches!(which, Which::Rows);
    let gathers = matches!(which, Which::List | Which::Set);
    let value = if reads {
        Some(argument(call, 0)?)
    } else {
        None
    };
    let at = if reads { 1 } else { 0 };
    let test = if tests {
        Some(argument(call, at)?)
    } else {
        None
    };
    let few = if tests { at + 1 } else { at };
    let count = call.args.len();
    let (most, stated, percent) = if matches!(which, Which::Percentile) {
        if count != few + 1 {
            return None;
        }
        (0, false, Some(percent(call, few)?))
    } else if gathers && count == few + 1 {
        (limit(call, few)?, true, None)
    } else {
        if count != few {
            return None;
        }
        (most_of(&call.name), false, None)
    };
    Some(Asks {
        which,
        call,
        value,
        test,
        most,
        stated,
        percent,
    })
}

/// Whether a module's aggregate gives what KQL's does of values of this type, with what
/// [`after_of`] makes of it: a value of no known type asks for more.
#[verus_spec(r =>
    ensures
        r == fits_type(which, ty),
)]
pub(in crate::kql) fn suits(which: Which, ty: Type) -> bool {
    match which {
        Which::Rows | Which::Distinct | Which::Near => true,
        Which::List | Which::Set | Which::Any => !ty.is_loose(),
        Which::Sum => ty.is_number() || matches!(ty, Type::Span),
        Which::Avg | Which::Percentile => ty.is_number() || matches!(ty, Type::Time | Type::Span),
        Which::Stdev | Which::StdevAll | Which::Variance | Which::VarianceAll => ty.is_number(),
        Which::Min | Which::Max => {
            ty.is_number() || matches!(ty, Type::Time | Type::Span | Type::Str)
        }
    }
}

/// The type of what it gives.
#[verus_spec(r =>
    ensures
        r == result_type(which, ty),
)]
pub(in crate::kql) fn gives_type(which: Which, ty: Type) -> Type {
    match which {
        Which::Rows | Which::Distinct | Which::Near => Type::Long,
        Which::List | Which::Set => Type::Dyn,
        Which::Sum | Which::Percentile => {
            if matches!(ty, Type::Int) {
                Type::Long
            } else {
                ty
            }
        }
        Which::Avg => {
            if matches!(ty, Type::Time | Type::Span) {
                ty
            } else {
                Type::Real
            }
        }
        Which::Stdev | Which::StdevAll | Which::Variance | Which::VarianceAll => Type::Real,
        Which::Min | Which::Max | Which::Any => ty,
    }
}

/// How many values at most, and who says so.
#[verus_spec(r =>
    ensures
        is_most(r.formal(), most as nat),
)]
pub(in crate::kql) fn limited(most: u32, stated: bool) -> Limit<u32> {
    proof! {
        assert forall|c: opentide_semantics::module::Choice<nat>| #[trigger]
            means_form::count(most.formal()) == Some(c) implies c == opentide_semantics::module::Choice::Set(most as nat) by {
            lemma_count(most, c);
        }
        let by = by_whom(most.formal(), From::Default);
        assert forall|c: opentide_semantics::module::Choice<nat>| #[trigger]
            means_form::count(by) == Some(c) implies c == opentide_semantics::module::Choice::Set(most as nat) by {
            lemma_count(most, c);
        }
    }
    if stated {
        Limit::stated(most)
    } else {
        Limit::by(From::Default, most)
    }
}

/// How far a `dcount` is usually off, in percent.
// unproved(no-promise): it says how good an estimate is, and the engine gives any
#[verus_verify(external_body)]
pub(in crate::kql) fn off_by(percent: f64) -> Json {
    match Term::constant(Constant::Real(percent)).as_constant() {
        Some((value, _)) => crate::form::copy(value),
        None => crate::form::int(1),
    }
}

/// The aggregate of a module, of this column, that gives what KQL's does of a value of a type
/// that suits it.
#[verus_spec(r =>
    requires
        which is Rows == value is None,
        which is Percentile ==> is_a_number(percent),
    ensures
        is_base(r.formal(), column@, which, ty, value, beside(which, most, percent)),
)]
pub(in crate::kql) fn plainly_made(
    which: Which,
    column: &str,
    ty: Type,
    value: Option<Term>,
    (most, stated): (u32, bool),
    percent: Option<&Constant>,
) -> Aggregate {
    let Some(of) = value else {
        return Aggregate::new(column, Agg::Rows);
    };
    match which {
        Which::Rows => Aggregate::new(column, Agg::Rows),
        Which::Distinct => Aggregate::new(column, Agg::Distinct(of)),
        Which::Near => {
            Aggregate::new(column, Agg::Distinct(of)).estimate(Some(("typical", off_by(0.8))))
        }
        Which::List => Aggregate::new(column, Agg::List(of)).with("max", limited(most, stated)),
        Which::Set => Aggregate::new(column, Agg::Set(of)).with("max", limited(most, stated)),
        Which::Sum => {
            let agg = Aggregate::new(column, Agg::Sum(of));
            if matches!(ty, Type::Span) {
                agg.with("empty", "nothing")
            } else {
                agg.with("empty", 0_u32)
            }
        }
        Which::Avg => {
            let agg = Aggregate::new(column, Agg::Avg(of));
            if ty.is_number() {
                agg.with("empty", "nothing")
            } else {
                agg
            }
        }
        Which::Stdev => Aggregate::new(column, Agg::Stdev(of, Over::Sample, OfOne::Zero)),
        Which::StdevAll => Aggregate::new(column, Agg::Stdev(of, Over::Population, OfOne::Zero)),
        Which::Variance => Aggregate::new(column, Agg::Variance(of, Over::Sample, OfOne::Zero)),
        Which::VarianceAll => {
            Aggregate::new(column, Agg::Variance(of, Over::Population, OfOne::Zero))
        }
        Which::Any => Aggregate::new(column, Agg::Any(of)),
        Which::Percentile => percentile_of(column, of, percent),
        Which::Min => or_no_text(
            Aggregate::new(column, Agg::Min(of)),
            matches!(ty, Type::Str),
        ),
        Which::Max => or_no_text(
            Aggregate::new(column, Agg::Max(of)),
            matches!(ty, Type::Str),
        ),
    }
}

/// A percentile of a value, by the nearest rank, which Kusto estimates.
#[verus_spec(r =>
    requires
        is_a_number(percent),
    ensures
        is_percentile(r.formal(), column@, Some(of), Some(percent_value(*percent->0))),
)]
fn percentile_of(column: &str, of: Term, percent: Option<&Constant>) -> Aggregate {
    let percent = match percent {
        Some(p) => p.again(),
        None => Constant::Int(50),
    };
    let (p, _) = percent.json();
    let method = Choice::of(Method::Nearest);
    Aggregate::new(column, Agg::Percentile(of, p, method)).estimate(None)
}

/// An aggregate that gives the empty text where it has no value, if it is of texts.
#[verus_spec(r =>
    ensures
        if text {
            put_in(agg.formal(), "empty"@, opentide_semantics::json::Json::Str(Seq::empty()), r.formal())
        } else {
            r == agg
        },
)]
fn or_no_text(agg: Aggregate, text: bool) -> Aggregate {
    if text {
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
        }
        agg.with("empty", "")
    } else {
        agg
    }
}

/// What an aggregate reads of its value: the least of texts and any of them pass over the
/// empty ones.
#[verus_spec(r =>
    ensures
        reads_from(which, Made { meets: None, value }, r),
)]
pub(in crate::kql) fn read_by(which: Which, value: Option<(Term, Type)>) -> Option<Term> {
    let (of, ty) = value?;
    Some(
        if matches!(which, Which::Min | Which::Any) && matches!(ty, Type::Str) {
            unless_empty(of)
        } else {
            of
        },
    )
}

/// What is made after the group of such an aggregate's column, where it says no more than that
/// there was no value: no length of time at all is 0, a spread is 0, a text is empty, and a mean is
/// NaN, which no constant writes.
#[verus_spec(r =>
    ensures
        r is Some == rest_of(which, ty) is Some,
        r matches Some(r) ==> finishes(r, column@, rest_of(which, ty)->0),
)]
pub(in crate::kql) fn rest_term(which: Which, ty: Type, column: &str) -> Option<Term> {
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    match which {
        Which::Sum if matches!(ty, Type::Span) => {
            let none = Constant::Duration(Duration(0));
            Some(unless_nothing(column, Some(none)))
        }
        Which::Avg if ty.is_number() => Some(unless_nothing(column, None)),
        Which::Stdev | Which::StdevAll | Which::Variance | Which::VarianceAll => {
            Some(unless_null(column, Constant::Int(0)))
        }
        Which::Any if matches!(ty, Type::Str) => {
            Some(unless_null(column, Constant::Text(String::new())))
        }
        _ => None,
    }
}

/// The same, with where the query writes the aggregate.
#[verus_spec(r =>
    ensures
        r is Some == rest_of(which, ty) is Some,
        r matches Some(r) ==> finishes(r, column@, rest_of(which, ty)->0),
)]
pub(in crate::kql) fn after_of(
    which: Which,
    ty: Type,
    column: &str,
    (at, via): (ByteSpan, &[Via]),
) -> Option<Term> {
    let made = rest_term(which, ty, column)?;
    proof_decl! { let ghost first = made; }
    let r = made.at(at, via);
    proof! {
        lemma_finishes_at(r, first, column@, rest_of(which, ty)->0);
    }
    Some(r)
}

/// What a `summarize` has beside its aggregates, where one of them asks for more: a column that
/// the stage makes after the group of what it gives.
#[verus_verify]
pub(in crate::kql) struct More {
    /// The columns made after the group.
    pub(in crate::kql) set: Vec<(String, Term)>,
    /// The columns that have a list as it came.
    pub(in crate::kql) lists: Vec<String>,
    /// Those of them whose elements may have lost their own lists.
    pub(in crate::kql) top: Vec<String>,
}

#[verus_verify]
impl More {
    /// Nothing yet.
    #[verus_spec(r =>
        ensures
            r.is_none(),
    )]
    pub(in crate::kql) fn none() -> Self {
        Self {
            set: Vec::new(),
            lists: Vec::new(),
            top: Vec::new(),
        }
    }

    /// An aggregate of a value whose type asks for more: one of no known
    /// type is read as a number where that is what it takes, and a list has the order of its rows.
    // unproved(pending #5243)
    #[verus_verify(external_body)]
    pub(in crate::kql) fn shaped(
        &mut self,
        (profile, place, via): (&Profile, ByteSpan, &[Via]),
        asks: &Asks<'_>,
        column: &str,
        value: Option<(Term, Type)>,
        order: &[(String, Dir, Place)],
    ) -> (Aggregate, Type) {
        let value = value.unwrap_or_else(|| (Term::row(), Type::Unknown));
        let most = Some(limited(asks.most, asks.stated));
        let loose_value = value.1.is_loose();
        let (agg, term, ty) = made_of(
            profile,
            (asks.which, asks.percent),
            column,
            value,
            most,
            order,
        );
        if under(term.draft(), "field").is_some() {
            if matches!(asks.which, Which::List | Which::Set) {
                // Its elements are read as one value each.
                if loose_value {
                    self.top.push(column.to_owned());
                }
                self.lists.push(column.to_owned());
            }
            return (agg, ty);
        }
        self.set.push((column.to_owned(), term.at(place, via)));
        (agg, ty)
    }
}

/// The group with the columns that are made of it after, in their place.
#[verus_spec(r =>
    ensures
        if set@.len() == 0 {
            r.formal() == plan.formal()
        } else {
            is_node(r.formal(), "map"@, seq![("input"@, plan.formal()), ("set"@, each_pair(set@))])
        },
)]
pub(in crate::kql) fn completed(plan: Plan, set: Vec<(String, Term)>) -> Plan {
    if set.is_empty() {
        return plan;
    }
    plan.map(set)
}

verus! {

/// Whether it is a number.
pub(in crate::kql) open spec fn is_a_number(of: Option<&Constant>) -> bool {
    &&& of is Some
    &&& *of->0 is Int || *of->0 is Real
}

/// The number that a constant is, where it is one.
pub(in crate::kql) open spec fn percent_value(of: Constant) -> Value {
    match of {
        Constant::Int(n) => Value::Int(n as int),
        Constant::Real(x) => Value::Real(x.to_bits_spec()),
        _ => Value::Missing,
    }
}

/// What an aggregate says beside its value, apart from how the lowering keeps it.
pub(in crate::kql) open spec fn beside(
    which: Which,
    most: u32,
    percent: Option<&Constant>,
) -> Beside {
    if collects(which) {
        Beside::Most(most as nat)
    } else if which is Percentile && percent is Some {
        Beside::Percent(percent_value(*percent->0))
    } else {
        Beside::Nothing
    }
}

impl More {
    /// Whether the aggregates say it all.
    pub(in crate::kql) open spec fn is_none(self) -> bool {
        self.set@.len() == 0
    }
}

impl Asks<'_> {
    /// What it asks, apart from how the lowering keeps it.
    pub(in crate::kql) open spec fn said(self) -> crate::kql::grouped::Said {
        crate::kql::grouped::Said {
            which: self.which,
            value: match self.value {
                Some(e) => Some(*e),
                None => None,
            },
            test: match self.test {
                Some(e) => Some(*e),
                None => None,
            },
            most: beside(self.which, self.most, self.percent),
        }
    }
}

} // verus!

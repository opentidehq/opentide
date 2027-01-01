//! What an aggregate that is covered asks of its rows, and the aggregate of a module that says
//! it (#5243). What the proof is said of is in `kql::grouped::asked`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::columns::list_of;
use super::summarize::named_as;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::Via;
use crate::form::{Agg, Aggregate, Constant, From, Json, Limit, Plan, Term, under};
use crate::kql::aggregate::{always_text, made_of};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    argument_at, collects, fits_type, is_base, is_most, limit_at, most_held, result_type, said,
    which_of,
};
use crate::kql::tree::{Argument, Call, Expr, Of, Says, Stands};
use crate::kql::types::Type;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, lemma_count};
use crate::profile::Profile;
use crate::words::{Dir, Place};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form as means_form;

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
fn argument(call: &Call, at: usize) -> Option<&Expr> {
    if at >= call.args.len() {
        return None;
    }
    match &call.args[at] {
        Argument::Of(of) => Some(of),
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

/// What an expression asks, where it is a call of such an aggregate.
#[verus_spec(r =>
    ensures
        r is Some == said(*of) is Some,
        r matches Some(a) ==> said(*of) == Some(a.said()),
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
    let (most, stated) = if gathers && count == few + 1 {
        (limit(call, few)?, true)
    } else {
        if count != few {
            return None;
        }
        (most_of(&call.name), false)
    };
    Some(Asks {
        which,
        call,
        value,
        test,
        most,
        stated,
    })
}

/// Whether a module's aggregate is what KQL's gives of values of this type, and says it with
/// no more: a text, a sum of timespans and a value of no known type ask for more.
#[verus_spec(r =>
    ensures
        r == fits_type(which, ty),
)]
pub(in crate::kql) fn suits(which: Which, ty: Type) -> bool {
    match which {
        Which::Rows | Which::Distinct | Which::Near => true,
        Which::List | Which::Set => !ty.is_loose(),
        Which::Sum => ty.is_number(),
        Which::Min | Which::Max => {
            ty.is_number() || matches!(ty, Type::Time) || matches!(ty, Type::Span)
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
        Which::Sum => {
            if matches!(ty, Type::Int) {
                Type::Long
            } else {
                ty
            }
        }
        Which::Min | Which::Max => ty,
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
    ensures
        is_base(r.formal(), column@, which, value, most as nat),
)]
pub(in crate::kql) fn plainly_made(
    which: Which,
    column: &str,
    value: Option<Term>,
    most: u32,
    stated: bool,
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
        Which::Sum => Aggregate::new(column, Agg::Sum(of)).with("empty", 0_u32),
        Which::Min => Aggregate::new(column, Agg::Min(of)),
        Which::Max => Aggregate::new(column, Agg::Max(of)),
    }
}

/// What a `summarize` has beside its aggregates, where one of them asks for more: a value of
/// it that the stage makes after the group, of a column that no one sees.
#[verus_verify]
pub(in crate::kql) struct More {
    /// The columns made after the group.
    pub(in crate::kql) set: Vec<(String, Term)>,
    /// The aggregates that they read, which the stage drops.
    pub(in crate::kql) hidden: Vec<String>,
    /// The columns that have a list as it came.
    pub(in crate::kql) lists: Vec<String>,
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
            hidden: Vec::new(),
            lists: Vec::new(),
        }
    }

    /// An aggregate of a value whose type asks for more: a text, where there is none, is `""`,
    /// a value of no known type is read as a number, and a list has the order of its rows.
    // unproved(pending #5243)
    #[verus_verify(external_body)]
    pub(in crate::kql) fn shaped(
        &mut self,
        (profile, place, via): (&Profile, ByteSpan, &[Via]),
        asks: &Asks<'_>,
        (column, number): (&str, usize),
        value: Option<(Term, Type)>,
        order: &[(String, Dir, Place)],
        bare: bool,
    ) -> (Aggregate, Type) {
        let value = value.unwrap_or_else(|| (Term::row(), Type::Unknown));
        let most = Some(limited(asks.most, asks.stated));
        let hidden = format!("agg::{}", number + 1);
        let (agg, term, ty) = made_of(profile, asks.which, &hidden, value, most, order);
        let term = always_text(term, ty, bare);
        if under(term.draft(), "field").is_some() {
            if matches!(asks.which, Which::List | Which::Set) {
                self.lists.push(column.to_owned());
            }
            return (agg.with("name", column), ty);
        }
        self.set.push((column.to_owned(), term.at(place, via)));
        self.hidden.push(hidden);
        (agg, ty)
    }
}

/// The aggregates with the hidden ones at the end.
#[verus_spec(r =>
    ensures
        hidden@.len() == 0 ==> r@ == aggs@,
)]
pub(in crate::kql) fn last_hidden(aggs: Vec<Aggregate>, hidden: &[String]) -> Vec<Aggregate> {
    if hidden.is_empty() {
        return aggs;
    }
    apart(aggs, hidden)
}

// unproved(pending #5243)
#[verus_verify(external_body)]
fn apart(aggs: Vec<Aggregate>, hidden: &[String]) -> Vec<Aggregate> {
    let (last, mut first): (Vec<_>, Vec<_>) = aggs
        .into_iter()
        .partition(|agg| hidden.iter().any(|name| named_as(agg, name)));
    first.extend(last);
    first
}

/// The group with the columns that are made after it, and without those it hides.
#[verus_spec(r =>
    ensures
        set@.len() == 0 ==> r.formal() == plan.formal(),
)]
pub(in crate::kql) fn completed(plan: Plan, set: Vec<(String, Term)>, hidden: &[String]) -> Plan {
    if set.is_empty() {
        return plan;
    }
    filled(plan, set, hidden)
}

// unproved(pending #5243)
#[verus_verify(external_body)]
fn filled(plan: Plan, set: Vec<(String, Term)>, hidden: &[String]) -> Plan {
    plan.map(set).with("drop", list_of(hidden))
}

verus! {

impl More {
    /// Whether the aggregates say it all.
    pub(in crate::kql) open spec fn is_none(self) -> bool {
        self.set@.len() == 0 && self.hidden@.len() == 0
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
            most: if collects(self.which) {
                self.most as nat
            } else {
                0
            },
        }
    }
}

} // verus!

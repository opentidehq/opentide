//! `summarize`: its aggregates, and the expressions around them.
//!
//! Verus: pending #5243

use opentide_mir::Kind;
use vstd::prelude::*;

use super::Kql;
use super::convert::{converted, whole_of};
use super::scalar::{Expressed, Row};
use super::tabular::asks::{Which, gives_type, most_of, plainly_made, rest_term};
use super::tabular::grouped::percent_title;
use super::tree::{Argument, Call, Expr, Says};
use super::types::{Type, order_of};
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Choice, Constant, From, Json, Limit, Op, Order,
    Predicate, Term, Why, boolean, int,
};
use crate::profile::Profile;
use crate::words::{Dir, Method, Place, Truth};

/// The aggregates found in the expressions of a `summarize`.
#[verus_verify]
pub(super) struct Found {
    /// Each is a column `agg::N` of the group.
    pub(super) aggregates: Vec<Aggregate>,
    /// Whether every group has a row: `summarize` with `by`.
    pub(super) keyed: bool,
    /// The order `make_list` reads the rows in.
    pub(super) order: Vec<(String, Dir, Place)>,
}

/// The name Kusto gives the column of an aggregate, from its argument's.
pub(super) fn aggregate_title(name: &str, first: Option<String>) -> Option<String> {
    let first = first.unwrap_or_default();
    Some(match name {
        "count" | "countif" => format!("{name}_{first}"),
        "make_bag" | "make_bag_if" => format!("bag_{first}"),
        "make_set" | "make_set_if" | "makeset" => format!("set_{first}"),
        "make_list" | "make_list_if" | "makelist" => format!("list_{first}"),
        "take_any" | "take_anyif" | "arg_max" | "arg_min" => {
            return Some(first).filter(|n| !n.is_empty());
        }
        "any" | "anyif" | "dcount" | "dcountif" | "count_distinct" | "count_distinctif" | "sum"
        | "sumif" | "min" | "minif" | "max" | "maxif" | "avg" | "avgif" | "stdev" | "stdevif"
        | "stdevp" | "variance" | "varianceif" | "variancep" | "variancepif" => {
            format!("{name}_{first}")
        }
        _ => return None,
    })
}

/// The aggregates that end in `if` read only the rows their last argument is
/// true of.
fn plain(name: &str) -> (&str, bool) {
    match name {
        "countif" => ("count", true),
        "count_distinctif" => ("count_distinct", true),
        "dcountif" => ("dcount", true),
        "sumif" => ("sum", true),
        "minif" => ("min", true),
        "maxif" => ("max", true),
        "avgif" => ("avg", true),
        "stdevif" => ("stdev", true),
        "varianceif" => ("variance", true),
        "variancepif" => ("variancep", true),
        "make_list_if" => ("make_list", true),
        "make_set_if" => ("make_set", true),
        "take_anyif" | "anyif" => ("take_any", true),
        "any" => ("take_any", false),
        "makelist" => ("make_list", false),
        "makeset" => ("make_set", false),
        "argmax" => ("arg_max", false),
        "argmin" => ("arg_min", false),
        other => (other, false),
    }
}

impl Kql<'_> {
    /// A call of an aggregate, as the column that holds it. `None` for a
    /// function that is none.
    pub(super) fn aggregated(
        &mut self,
        call: &Call,
        args: &[&Expr],
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        self.s.profile.row("aggregate", &call.name)?;
        // An aggregate reads the rows, not another aggregate.
        let found = row.aggregates.take()?;
        let (made, found) = self.one(call, args, row, found);
        row.aggregates = Some(found);
        Some(made)
    }

    // unproved(pending #5243)
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn one(
        &mut self,
        call: &Call,
        args: &[&Expr],
        row: &mut Row<'_>,
        mut found: Found,
    ) -> (Expressed, Found) {
        let name = call.name.as_str();
        let (which, conditional) = plain(name);
        let mut args = args.to_vec();
        // The condition is the second argument, and the only one of `countif`.
        let at = usize::from(which != "count");
        let only = (conditional && args.len() > at).then(|| args.remove(at));
        let only = only.map(|of| self.test(of, row));
        let has_only = only.is_some();
        // An argument the aggregate does not read would be left out.
        let most = match which {
            "count" => 1,
            "dcount" | "make_list" | "make_set" | "percentile" | "arg_max" | "arg_min" => 2,
            _ => 1,
        };
        // An accuracy is a number or a name of one, and it is not lowered:
        // anything else there would be read by nobody.
        let odd_accuracy = which == "dcount"
            && match args.get(1) {
                None => false,
                Some(of) if of.literal().is_some() => false,
                Some(of) if matches!(of.says, Says::Name(_)) && !of.is_in_parentheses() => {
                    whole_of(&self.term(of, row).0).is_none()
                }
                Some(_) => true,
            };
        if args.len() > most || odd_accuracy {
            let made = self.unread_aggregate(call, row);
            return (made, found);
        }
        let first = args.first().map(|a| self.term(a, row));
        let column = format!("agg::{}", found.aggregates.len() + 1);
        let read = |of: &str| Term::field(of, None);
        let zero = || Term::constant(Constant::Int(0));
        let number = |kql: &mut Self, first: Option<(Term, Type)>| match first {
            Some((term, ty)) if ty.is_loose() => {
                Some((kql.converted(term, ty, Type::Real), Type::Real))
            }
            other => other,
        };
        let (agg, value, ty) = match (which, first) {
            // Kusto takes `count(x)`, and counts the rows where `x` is null too.
            ("count", _) => (
                Aggregate::new(&column, Agg::Rows),
                read(&column),
                Type::Long,
            ),
            ("dcount" | "count_distinct", Some((term, _))) => {
                let agg = Aggregate::new(&column, Agg::Distinct(term));
                let agg = if which == "dcount" {
                    agg.estimate(Some(("typical", typical(args.get(1).copied(), self, row))))
                } else {
                    agg
                };
                (agg, read(&column), Type::Long)
            }
            (
                "sum" | "min" | "max" | "avg" | "stdev" | "stdevp" | "variance" | "variancep"
                | "take_any",
                Some(first),
            ) => {
                let what = match which {
                    "sum" => Which::Sum,
                    "min" => Which::Min,
                    "max" => Which::Max,
                    "avg" => Which::Avg,
                    "stdev" => Which::Stdev,
                    "stdevp" => Which::StdevAll,
                    "variance" => Which::Variance,
                    "variancep" => Which::VarianceAll,
                    _ => Which::Any,
                };
                made_of(self.s.followed(), (what, None), &column, first, None, &[])
            }
            ("make_list" | "make_set", Some(first)) => {
                let most = match args.get(1) {
                    None => Some(Limit::by(From::Default, most_of(name))),
                    Some(of) => whole_of(&self.term(of, row).0)
                        .and_then(|n| u32::try_from(n).ok())
                        .map(Limit::stated),
                };
                if most.is_none() {
                    let made = self.unread_aggregate(call, row);
                    return (made, found);
                }
                let what = if which == "make_list" {
                    Which::List
                } else {
                    Which::Set
                };
                let of = self.s.followed();
                made_of(of, (what, None), &column, first, most, &found.order)
            }
            ("percentile", first @ Some(_)) => {
                let (term, ty) = number(self, first).unwrap_or((zero(), Type::Long));
                let at = args.get(1).map(|p| self.term(p, row).0);
                let constant = at.as_ref().and_then(Term::as_constant);
                let Some((p, _)) = constant.filter(|(p, _)| is_a_percentage(p)) else {
                    let made = self.unread_aggregate(call, row);
                    return (made, found);
                };
                let agg = Agg::Percentile(term, crate::form::copy(p), Choice::of(Method::Nearest));
                (
                    Aggregate::new(&column, agg).estimate(None),
                    read(&column),
                    gives_type(Which::Percentile, ty),
                )
            }
            ("arg_max" | "arg_min", Some((by, _))) => {
                let of = args.get(1).map(|a| self.term(a, row));
                let (of, ty) = of.unwrap_or_else(|| (by.again(), Type::Unknown));
                (at_extreme(&column, which, by, of), read(&column), ty)
            }
            _ => {
                let made = self.unread_aggregate(call, row);
                return (made, found);
            }
        };
        let agg = match only {
            Some(only) => agg.only(only),
            None => agg,
        };
        found
            .aggregates
            .push(agg.at(self.s.place(call.at), self.s.via()));
        let value = always_text(value, ty, has_only || !found.keyed);
        (Expressed::Value(value, ty), found)
    }

    /// An aggregate that is not lowered: its text, and what each argument
    /// reads, which a `let` may have written elsewhere.
    fn unread_aggregate(&mut self, call: &Call, row: &mut Row<'_>) -> Expressed {
        let mut of = vec![BoxArgument::Of(Term::text(self.text(call.at)))];
        for argument in &call.args {
            match argument {
                Argument::Of(value) => of.push(BoxArgument::Of(self.term(value, row).0)),
                other => of.extend(self.whole_text(other.at())),
            }
        }
        of.push(BoxArgument::Row);
        let of = Boxed::new(&call.name, Why::Unsupported, of);
        Expressed::Value(Term::boxed(of), Type::Unknown)
    }

    /// The columns an item gives: several, for `arg_max(t, a, b)`.
    // unproved(pending #5243)
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    pub(super) fn several(
        &mut self,
        call: &Call,
        skip: &[String],
        row: &mut Row<'_>,
    ) -> Option<Vec<(String, Term, Type)>> {
        let name = call.name.as_str();
        let star = call.args.iter().any(Argument::is_star);
        let args: Vec<&Expr> = call
            .args
            .iter()
            .filter(|a| !a.is_star())
            .map(|a| match a {
                Argument::Of(e) => Some(e),
                _ => None,
            })
            .collect::<Option<_>>()?;
        // `*` is every column but the keys and the one compared.
        let mut others: Vec<(String, Type)> = Vec::new();
        if star {
            let by = args.first().and_then(|a| self.title(a, row));
            others.extend(
                row.columns
                    .iter()
                    .filter(|(n, _)| !skip.contains(n) && by.as_ref() != Some(n))
                    .cloned(),
            );
        }
        let (which, conditional) = plain(name);
        // Before the aggregates are taken: a way out after that would lose them.
        let none_compared = matches!(which, "arg_max" | "arg_min") && args.is_empty();
        // Without a percentage there is no column, and what is read would be lost.
        let no_column = which == "percentiles" && args.len() < 2;
        if conditional || none_compared || no_column {
            return None;
        }
        let mut found = row.aggregates.take()?;
        let mut out = Vec::new();
        match which {
            "arg_max" | "arg_min" => {
                let (by, by_ty) = self.term(args.first()?, row);
                let by = if which == "arg_min" {
                    not_empty(by, by_ty)
                } else {
                    by
                };
                // The older names put what they compare in front of each column's.
                let before = matches!(name, "argmax" | "argmin").then(|| {
                    let title = args.first().and_then(|a| self.title(a, row));
                    format!(
                        "{}_{}",
                        which.trim_start_matches("arg_"),
                        title.unwrap_or_default()
                    )
                });
                for (n, arg) in args.iter().enumerate() {
                    let (of, ty) = self.term(arg, row);
                    let title = self.title(arg, row).unwrap_or_else(|| {
                        if n == 0 {
                            format!("{}_", which.trim_start_matches("arg_"))
                        } else {
                            format!("Column{n}")
                        }
                    });
                    let title = match &before {
                        Some(before) if n == 0 => before.clone(),
                        Some(before) => format!("{before}_{title}"),
                        None => title,
                    };
                    let ty = if n == 0 { by_ty } else { ty };
                    let column = format!("agg::{}", found.aggregates.len() + 1);
                    let agg = at_extreme(&column, which, by.again(), of);
                    found.aggregates.push(agg);
                    out.push((title, never_absent(&column, ty, found.keyed), ty));
                }
                for (name, ty) in others {
                    let column = format!("agg::{}", found.aggregates.len() + 1);
                    let of = Term::field(&name, None);
                    let name = match &before {
                        Some(before) => format!("{before}_{name}"),
                        None => name,
                    };
                    let agg = at_extreme(&column, which, by.again(), of);
                    found.aggregates.push(agg);
                    out.push((name, never_absent(&column, ty, found.keyed), ty));
                }
            }
            "take_any" => {
                // One value is any that is not null; several are of one row.
                let row_of = |column: &str, of: Term| {
                    let order = Choice::of(Order(Vec::new()));
                    Aggregate::new(column, Agg::First(of, order))
                        .with("skip_missing", boolean(false))
                };
                let alone = args.len() + others.len() == 1 && !star;
                for (title, ty) in others {
                    let column = format!("agg::{}", found.aggregates.len() + 1);
                    let agg = row_of(&column, Term::field(&title, None));
                    let title = if name == "any" {
                        format!("any_{title}")
                    } else {
                        title
                    };
                    found.aggregates.push(agg);
                    out.push((title, never_absent(&column, ty, found.keyed), ty));
                }
                for (n, arg) in args.iter().enumerate() {
                    let (of, ty) = self.term(arg, row);
                    let title = self.title(arg, row);
                    let title = if name == "any" && (alone || title.is_some()) {
                        format!("any_{}", title.unwrap_or_default())
                    } else {
                        title.unwrap_or_else(|| format!("any_arg{n}"))
                    };
                    let column = format!("agg::{}", found.aggregates.len() + 1);
                    if alone {
                        let agg = Agg::Any(not_empty(of, ty));
                        found.aggregates.push(Aggregate::new(&column, agg));
                        out.push((title, never_null(&column, ty), ty));
                    } else {
                        found.aggregates.push(row_of(&column, of));
                        out.push((title, never_absent(&column, ty, found.keyed), ty));
                    }
                }
            }
            "percentiles" => {
                let (of, ty) = self.term(args.first()?, row);
                let (of, ty) = if ty.is_loose() {
                    (self.converted(of, ty, Type::Real), Type::Real)
                } else {
                    (of, ty)
                };
                let title = args
                    .first()
                    .and_then(|a| self.title(a, row))
                    .unwrap_or_default();
                let ty = gives_type(Which::Percentile, ty);
                for (arg, place) in args.iter().skip(1).zip(1..) {
                    let p = self.term(arg, row).0;
                    let written = percent_title(arg, place);
                    let constant = p.as_constant();
                    let Some((p, _)) = constant.filter(|(p, _)| is_a_percentage(p)) else {
                        row.aggregates = Some(found);
                        return None;
                    };
                    let column = format!("agg::{}", found.aggregates.len() + 1);
                    let agg = Agg::Percentile(
                        of.again(),
                        crate::form::copy(p),
                        Choice::of(Method::Nearest),
                    );
                    found
                        .aggregates
                        .push(Aggregate::new(&column, agg).estimate(None));
                    out.push((
                        format!("percentile_{title}_{written}"),
                        Term::field(&column, None),
                        ty,
                    ));
                }
            }
            _ => {
                row.aggregates = Some(found);
                return None;
            }
        }
        row.aggregates = Some(found);
        Some(out)
    }
}

/// Any aggregate of a value but for those that count, as an aggregate under this name,
/// and what it is read as.
// unproved(pending #5243)
pub(super) fn made_of(
    profile: &Profile,
    (which, percent): (Which, Option<&Constant>),
    column: &str,
    (term, ty): (Term, Type),
    most: Option<Limit<u32>>,
    order: &[(String, Dir, Place)],
) -> (Aggregate, Term, Type) {
    let read = Term::field(column, None);
    match which {
        Which::Sum
        | Which::Avg
        | Which::Stdev
        | Which::StdevAll
        | Which::Variance
        | Which::VarianceAll
        | Which::Percentile => {
            let (term, ty) = if ty.is_loose() {
                (converted(profile, term, ty, Type::Real), Type::Real)
            } else {
                (term, ty)
            };
            let agg = plainly_made(which, column, ty, Some(term), (0, false), percent);
            let read = rest_term(which, ty, column).unwrap_or(read);
            (agg, read, gives_type(which, ty))
        }
        Which::Any => {
            let agg = Aggregate::new(column, Agg::Any(not_empty(term, ty)));
            (agg, never_null(column, ty), ty)
        }
        Which::Min => {
            let agg = Aggregate::new(column, Agg::Min(not_empty(term, ty)));
            (agg, never_null(column, ty), ty)
        }
        Which::Max => {
            let agg = Aggregate::new(column, Agg::Max(term));
            (agg, never_null(column, ty), ty)
        }
        Which::List | Which::Set => {
            let agg = if which == Which::List {
                Agg::List(term)
            } else {
                Agg::Set(term)
            };
            let agg = Aggregate::new(column, agg);
            let agg = if ty.is_loose() {
                agg.with("elements", "each")
            } else {
                agg
            };
            let agg = match most {
                Some(most) => agg.with("max", most),
                None => agg,
            };
            let agg = if order.is_empty() {
                agg
            } else {
                agg.with("order", order_of(order))
            };
            (agg, read, Type::Dyn)
        }
        // These read no type, and the callers make them.
        Which::Rows | Which::Distinct | Which::Near => (
            Aggregate::new(column, Agg::Distinct(term)),
            read,
            Type::Long,
        ),
    }
}

/// A string is "" where no row gave one: `bare` says that there may be none.
pub(super) fn always_text(value: Term, ty: Type, bare: bool) -> Term {
    if ty == Type::Str && bare {
        Term::call("coalesce", vec![value, Term::text("")])
    } else {
        value
    }
}

fn never_absent(column: &str, ty: Type, keyed: bool) -> Term {
    let of = Term::field(column, None);
    if ty == Type::Str && !keyed {
        Term::call("coalesce", vec![of, Term::text("")])
    } else {
        of
    }
}

/// An aggregate's column: a string is empty where there was none.
fn never_null(column: &str, ty: Type) -> Term {
    let read = Term::field(column, None);
    if ty == Type::Str {
        Term::call("coalesce", vec![read, Term::text("")])
    } else {
        read
    }
}

/// Whether a constant is a number from 0 to 100.
fn is_a_percentage(of: &Json) -> bool {
    let number = match &of.kind {
        Kind::Int(n) => u32::try_from(*n).ok().map(f64::from),
        Kind::Real(bits) => Some(f64::from_bits(*bits)),
        _ => None,
    };
    number.is_some_and(|n| (0.0..=100.0).contains(&n))
}

/// What `min`, `arg_min` and `take_any` read: they pass over an empty string.
pub(super) fn not_empty(of: Term, ty: Type) -> Term {
    if ty != Type::Str {
        return of;
    }
    let empty = Predicate::test(of.again(), Op::Eq(None), vec![Term::text("")], Truth::True);
    Term::choose(vec![(Predicate::not(empty), of)], None)
}

/// The value of the row where another is the greatest, or the least. A row
/// without that one is taken only where every row is without.
fn at_extreme(column: &str, which: &str, by: Term, of: Term) -> Aggregate {
    let dir = if which == "arg_max" {
        Dir::Desc
    } else {
        Dir::Asc
    };
    let order = Order(vec![(by, Choice::of(dir), Choice::of(Place::Last))]);
    Aggregate::new(column, Agg::First(of, Choice::of(order))).with("skip_missing", boolean(false))
}

/// How far a `dcount` is usually off, in percent, by its accuracy.
fn typical(accuracy: Option<&Expr>, kql: &mut Kql<'_>, row: &mut Row<'_>) -> crate::form::Json {
    let accuracy = accuracy.and_then(|a| whole_of(&kql.term(a, row).0));
    let percent = match accuracy {
        Some(0) => 1.6,
        Some(2) => 0.4,
        Some(3) => 0.28,
        Some(4) => 0.2,
        _ => 0.8,
    };
    match Term::constant(Constant::Real(percent)).as_constant() {
        Some((value, _)) => crate::form::copy(value),
        None => int(1),
    }
}

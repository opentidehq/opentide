//! `summarize`: its aggregates, and the expressions around them.
//!
//! Verus: pending #5243

use opentide_mir::Kind;
use vstd::prelude::*;

use super::Kql;
use super::convert::{converted, shown, whole_of};
use super::scalar::{Expressed, Row};
use super::tabular::asks::{Which, gives_type, most_of, plainly_made, rest_term};
use super::tabular::field_of;
use super::tabular::grouped::percent_title;
use super::tree::{Argument, Call, Expr, Says};
use super::types::{Type, order_of};
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Choice, Constant, From, Json, Limit, Op, Order,
    Predicate, Term, Why, boolean, int,
};
use crate::profile::Profile;
use crate::words::{Dir, Method, Place, Truth};
use std::collections::BTreeSet;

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
    let of = shown(&first);
    Some(match name {
        "count" | "countif" => format!("{name}_{of}"),
        "make_bag" | "make_bag_if" => format!("bag_{of}"),
        "make_set" | "make_set_if" | "makeset" => format!("set_{of}"),
        "make_list" | "make_list_if" | "makelist" => format!("list_{of}"),
        "take_any" | "take_anyif" | "arg_max" | "arg_min" => {
            return Some(first).filter(|n| !n.is_empty());
        }
        "any" | "anyif" | "dcount" | "dcountif" | "count_distinct" | "count_distinctif" | "sum"
        | "sumif" | "min" | "minif" | "max" | "maxif" | "avg" | "avgif" | "stdev" | "stdevif"
        | "stdevp" | "variance" | "varianceif" | "variancep" | "variancepif" => {
            format!("{name}_{of}")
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
            "dcount" | "make_list" | "make_set" | "percentile" => 2,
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

    /// What `arg_max`, `arg_min` and `take_any` give of the row they pick, in turn, each under
    /// the name that Kusto has for it. `None` for a call that it refuses.
    ///
    /// Beside a `*` a column is given once: `*` leaves out those before it and the `keys`, and a
    /// column after it is one of its own, also where the table may have it and nobody knows. It
    /// also leaves out a column whose name begins with `$`.
    // unproved(pending #5243)
    pub(super) fn row_picked(
        &mut self,
        call: &Call,
        keys: &[String],
        row: &mut Row<'_>,
    ) -> Option<Vec<Given>> {
        let compares = is_compared(&call.name);
        let star = call.args.iter().any(Argument::is_star);
        let mut given: Vec<Given> = Vec::new();
        let mut first = String::new();
        // The columns that `*` leaves out, as they are given already or are keys.
        let mut there: BTreeSet<String> = keys.iter().cloned().collect();
        // Whether a `*` is before the argument, and gives columns that nobody can count.
        let mut starred = false;
        let mut uncounted = false;
        for argument in &call.args {
            if argument.is_star() {
                if compares && given.is_empty() {
                    return None;
                }
                // A second `*` gives nothing.
                if starred {
                    continue;
                }
                (starred, uncounted) = (true, row.open);
                for (column, ty) in row.columns {
                    if is_internal(column) || !there.insert(column.clone()) {
                        continue;
                    }
                    given.push(Given {
                        name: title_of(&call.name, Some(column), &first, given.len()),
                        term: Term::field(column, None),
                        ty: *ty,
                        column: Some(column.clone()),
                        is_placed: !uncounted,
                    });
                }
                continue;
            }
            let (said, value) = match argument {
                Argument::Of(value) => (None, value),
                Argument::Named(said, Some(value), _) => (Some(said.clone()), value),
                _ => return None,
            };
            let (term, ty) = self.term(value, row);
            let is_first = compares && given.is_empty();
            // Kusto orders no `guid`.
            if is_first && ty == Type::Guid {
                return None;
            }
            let column = column_of(value, (&term, ty), row).map(str::to_owned);
            if let Some(column) = &column {
                let is_there = !there.insert(column.clone()) || (uncounted && !is_internal(column));
                if star && !is_first && is_there {
                    continue;
                }
            }
            let own = said.or_else(|| self.title(value, row));
            // Its name is of its place, which nobody can tell.
            if uncounted && own.is_none() {
                return None;
            }
            if is_first {
                first = own.clone().unwrap_or_default();
            }
            // The older name has no number for the one value it gives.
            let name = if own.is_none() && call.name == "any" && call.args.len() == 1 {
                "any_".to_owned()
            } else {
                title_of(&call.name, own.as_deref(), &first, given.len())
            };
            given.push(Given {
                name,
                term,
                ty,
                column,
                is_placed: !uncounted,
            });
        }
        // Of a table whose columns are not all known, `*` gives those that nobody names too.
        let has_more = star && row.open;
        Some(given).filter(|given| has_more || !given.is_empty())
    }

    /// The columns an item gives: several, for `arg_max(t, a, b)`. The `keys` are the columns
    /// that the rows are grouped by, which a `*` leaves out.
    // unproved(pending #5243)
    pub(super) fn several(
        &mut self,
        call: &Call,
        keys: &[String],
        row: &mut Row<'_>,
    ) -> Option<Vec<(String, Term, Type)>> {
        // An aggregate reads the rows, not another aggregate.
        let mut found = row.aggregates.take()?;
        let made = self.each_of(call, keys, row, &mut found);
        row.aggregates = Some(found);
        made
    }

    /// The same, with the aggregates found so far.
    // unproved(pending #5243)
    fn each_of(
        &mut self,
        call: &Call,
        keys: &[String],
        row: &mut Row<'_>,
        found: &mut Found,
    ) -> Option<Vec<(String, Term, Type)>> {
        if call.name == "percentiles" {
            return self.percentiles(call, row, found);
        }
        let given = self.row_picked(call, keys, row)?;
        let compares = is_compared(&call.name);
        // One value is any that is not null; several are of one row.
        if let [one] = given.as_slice()
            && !compares
            && !call.args.iter().any(Argument::is_star)
        {
            let column = format!("agg::{}", found.aggregates.len() + 1);
            let agg = Agg::Any(not_empty(one.term.again(), one.ty));
            found.aggregates.push(Aggregate::new(&column, agg));
            return Some(vec![(
                one.name.clone(),
                never_null(&column, one.ty),
                one.ty,
            )]);
        }
        let mut out = Vec::new();
        for one in &given {
            // A row without the one compared is taken only where every row is without.
            let order = if compares {
                order_by(&call.name, &given[0])
            } else {
                Order(Vec::new())
            };
            let column = format!("agg::{}", found.aggregates.len() + 1);
            let agg = Agg::First(one.term.again(), Choice::of(order));
            let agg = Aggregate::new(&column, agg).with("skip_missing", boolean(false));
            found.aggregates.push(agg);
            let value = never_absent(&column, one.ty, found.keyed);
            out.push((one.name.clone(), value, one.ty));
        }
        Some(out)
    }

    /// `percentiles(x, 50, 90)`: a column for each.
    // unproved(pending #5243)
    fn percentiles(
        &mut self,
        call: &Call,
        row: &mut Row<'_>,
        found: &mut Found,
    ) -> Option<Vec<(String, Term, Type)>> {
        // Without a percentage there is no column, and what is read would be lost.
        let (first, percents) = call.args.split_first().filter(|(_, p)| !p.is_empty())?;
        let (said, first) = match first {
            Argument::Of(first) => (None, first),
            Argument::Named(said, Some(first), _) => (Some(said.clone()), first),
            _ => return None,
        };
        let (of, ty) = self.term(first, row);
        let (of, ty) = if ty.is_loose() {
            (self.converted(of, ty, Type::Real), Type::Real)
        } else {
            (of, ty)
        };
        let title = shown(&said.or_else(|| self.title(first, row)).unwrap_or_default());
        let ty = gives_type(Which::Percentile, ty);
        let mut made = Vec::new();
        for (arg, place) in percents.iter().zip(1..) {
            let Argument::Of(arg) = arg else {
                return None;
            };
            let p = self.term(arg, row).0;
            let written = percent_title(arg, place);
            let (p, _) = p.as_constant().filter(|(p, _)| is_a_percentage(p))?;
            let agg = Agg::Percentile(
                of.again(),
                crate::form::copy(p),
                Choice::of(Method::Nearest),
            );
            made.push((format!("percentile_{title}_{written}"), agg));
        }
        let mut out = Vec::new();
        for (name, agg) in made {
            let column = format!("agg::{}", found.aggregates.len() + 1);
            found
                .aggregates
                .push(Aggregate::new(&column, agg).estimate(None));
            out.push((name, Term::field(&column, None), ty));
        }
        Some(out)
    }
}

/// A column that an aggregate gives of the row it picks.
pub(super) struct Given {
    pub(super) name: String,
    pub(super) term: Term,
    pub(super) ty: Type,
    /// The column of the row that it is, if it is one.
    pub(super) column: Option<String>,
    /// Whether its place is known: no `*` over columns that are not all known is before it.
    pub(super) is_placed: bool,
}

/// Whether a column is one of the engine's own, which `*` leaves out.
fn is_internal(column: &str) -> bool {
    column.starts_with('$')
}

/// Whether an aggregate picks a row by its first argument.
fn is_compared(name: &str) -> bool {
    matches!(plain(name).0, "arg_max" | "arg_min")
}

/// The column of the row that an expression is, if it is one: `tolong(b)` of a `long` is `b`, and
/// `todouble(b)` is not.
pub(super) fn column_of<'t>(
    of: &Expr,
    (term, ty): (&'t Term, Type),
    row: &Row<'_>,
) -> Option<&'t str> {
    field_of(term).filter(|name| matches!(of.says, Says::Name(_)) || row.find(name) == Some(ty))
}

/// The name of the column at this place of such an aggregate: the argument's `own`, or one by
/// its place. `first` is the name of what is compared. The older names stand before each.
fn title_of(call: &str, own: Option<&str>, first: &str, place: usize) -> String {
    let (which, older) = (plain(call).0, matches!(call, "argmax" | "argmin" | "any"));
    let numbered = format!("arg{place}");
    if which == "take_any" {
        return match own {
            Some(own) if !older => own.to_owned(),
            _ => format!("any_{}", shown(own.unwrap_or(&numbered))),
        };
    }
    let of = shown(first);
    let most = which.trim_start_matches("arg_");
    match own {
        Some(own) if !older => own.to_owned(),
        _ if place == 0 => format!("{most}_{of}"),
        _ => format!("{most}_{of}_{}", shown(own.unwrap_or(&numbered))),
    }
}

/// The order that puts the row first which `arg_max` or `arg_min` picks: by what it compares, a
/// row without that one last.
pub(super) fn order_by(name: &str, of: &Given) -> Order {
    let (by, dir) = if plain(name).0 == "arg_min" {
        (not_empty(of.term.again(), of.ty), Dir::Asc)
    } else {
        (of.term.again(), Dir::Desc)
    };
    Order(vec![(by, Choice::of(dir), Choice::of(Place::Last))])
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
        // Kusto refuses it: it orders no `guid`.
        Which::Min | Which::Max if ty == Type::Guid => {
            let least = which == Which::Min;
            let name = if least { "min" } else { "max" };
            let of = Boxed::new(name, Why::Unsupported, vec![BoxArgument::Of(term)]);
            let of = if least { Agg::Min } else { Agg::Max }(Term::boxed(of));
            (Aggregate::new(column, of), read, Type::Unknown)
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

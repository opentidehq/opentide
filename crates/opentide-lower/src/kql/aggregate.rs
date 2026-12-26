//! `summarize`: its aggregates, and the expressions around them.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_kql::ast::{Argument, Expr, FunctionCall};
use opentide_parse::ast::AstNode as _;

use opentide_mir::Kind;

use super::scalar::{Expressed, Row, whole_of};
use super::tabular::is_star;
use super::types::{Type, order_of};
use super::{Kql, Scope};
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Choice, Constant, From, Json, Limit, Op, Order,
    Predicate, Term, Why, boolean, int,
};
use crate::words::{Dir, Method, OfOne, Over, Place, Truth};

/// The aggregates found in the expressions of a `summarize`.
pub(super) struct Found {
    /// Each is a column `agg::N` of the group.
    pub(super) aggregates: Vec<Aggregate>,
    /// Whether every group has a row: `summarize` with `by`.
    pub(super) keyed: bool,
    /// The order `make_list` reads the rows in.
    pub(super) order: Vec<(String, Dir, Place)>,
}

/// The most values `make_list` and `make_set` hold when the query does not say.
const MOST_VALUES: u32 = 1_048_576;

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
        name: &str,
        call: &FunctionCall,
        args: &[Expr],
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        self.s.profile.row("aggregate", name)?;
        // An aggregate reads the rows, not another aggregate.
        let found = row.aggregates.take()?;
        let (made, found) = self.one(name, call, args, env, row, found);
        row.aggregates = Some(found);
        Some(made)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn one(
        &mut self,
        name: &str,
        call: &FunctionCall,
        args: &[Expr],
        env: &Scope,
        row: &mut Row<'_>,
        mut found: Found,
    ) -> (Expressed, Found) {
        let (which, conditional) = plain(name);
        let mut args = args.to_vec();
        // The condition is the second argument, and the only one of `countif`.
        let at = usize::from(which != "count");
        let only = (conditional && args.len() > at).then(|| args.remove(at));
        let only = only.map(|of| self.test(&of, env, row));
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
                None | Some(Expr::Literal(_)) => false,
                Some(name @ Expr::NameRef(_)) => whole_of(&self.term(name, env, row).0).is_none(),
                Some(_) => true,
            };
        if args.len() > most || odd_accuracy {
            let made = self.unread_aggregate(name, call, env, row);
            return (made, found);
        }
        let first = args.first().map(|a| self.term(a, env, row));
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
            ("count", first) => {
                let agg = match first {
                    Some((term, _)) => Agg::Count(term),
                    None => Agg::Rows,
                };
                (Aggregate::new(&column, agg), read(&column), Type::Long)
            }
            ("dcount" | "count_distinct", Some((term, _))) => {
                let agg = Aggregate::new(&column, Agg::Distinct(term));
                let agg = if which == "dcount" {
                    agg.estimate(Some(("typical", typical(args.get(1), self, env, row))))
                } else {
                    agg
                };
                (agg, read(&column), Type::Long)
            }
            ("sum", first @ Some(_)) => {
                let (term, ty) = number(self, first).unwrap_or((zero(), Type::Long));
                let agg = Aggregate::new(&column, Agg::Sum(term));
                let ty = if ty == Type::Int { Type::Long } else { ty };
                if ty == Type::Span {
                    (agg, read(&column), ty)
                } else {
                    (agg.with("empty", int(0)), read(&column), ty)
                }
            }
            ("avg", first @ Some(_)) => {
                let (term, ty) = number(self, first).unwrap_or((zero(), Type::Long));
                let agg = Aggregate::new(&column, Agg::Avg(term));
                // The mean of nothing is NaN, which no constant writes.
                let nothing = Boxed::new("the mean of no value", Why::Unsupported, vec![]);
                let value = Term::choose(
                    vec![(Predicate::present(read(&column)), read(&column))],
                    Some(Term::boxed(nothing)),
                );
                let ty = if ty.is_number() { Type::Real } else { ty };
                (agg, value, ty)
            }
            ("min" | "max", Some((term, ty))) => {
                let agg = if which == "min" {
                    Agg::Min(not_empty(term, ty))
                } else {
                    Agg::Max(term)
                };
                (Aggregate::new(&column, agg), never_null(&column, ty), ty)
            }
            ("stdev" | "stdevp" | "variance" | "variancep", first @ Some(_)) => {
                let (term, _) = number(self, first).unwrap_or((zero(), Type::Long));
                let over = if which.ends_with('p') {
                    Over::Population
                } else {
                    Over::Sample
                };
                let agg = if which.starts_with("stdev") {
                    Agg::Stdev(term, over, OfOne::Zero)
                } else {
                    Agg::Variance(term, over, OfOne::Zero)
                };
                (
                    Aggregate::new(&column, agg),
                    Term::call("coalesce", vec![read(&column), zero()]),
                    Type::Real,
                )
            }
            ("make_list" | "make_set", Some((term, ty))) => {
                let agg = if which == "make_list" {
                    Aggregate::new(&column, Agg::List(term))
                } else {
                    Aggregate::new(&column, Agg::Set(term))
                };
                let agg = if ty.is_loose() {
                    agg.with("elements", "each")
                } else {
                    agg
                };
                let most = match args.get(1) {
                    None => Some(Limit::by(From::Default, MOST_VALUES)),
                    Some(of) => whole_of(&self.term(of, env, row).0)
                        .and_then(|n| u32::try_from(n).ok())
                        .map(Limit::stated),
                };
                let Some(most) = most else {
                    let made = self.unread_aggregate(name, call, env, row);
                    return (made, found);
                };
                let agg = agg.with("max", most);
                let agg = if found.order.is_empty() {
                    agg
                } else {
                    agg.with("order", order_of(&found.order))
                };
                (agg, read(&column), Type::Dyn)
            }
            ("take_any", Some((term, ty))) => {
                let agg = Agg::Any(not_empty(term, ty));
                (Aggregate::new(&column, agg), never_null(&column, ty), ty)
            }
            ("percentile", first @ Some(_)) => {
                let (term, ty) = number(self, first).unwrap_or((zero(), Type::Long));
                let at = args.get(1).map(|p| self.term(p, env, row).0);
                let constant = at.as_ref().and_then(Term::as_constant);
                let Some((p, _)) = constant.filter(|(p, _)| is_a_percentage(p)) else {
                    let made = self.unread_aggregate(name, call, env, row);
                    return (made, found);
                };
                let agg = Agg::Percentile(term, crate::form::copy(p), Choice::of(Method::Nearest));
                (
                    Aggregate::new(&column, agg).estimate(None),
                    read(&column),
                    ty,
                )
            }
            ("arg_max" | "arg_min", Some((by, _))) => {
                let of = args.get(1).map(|a| self.term(a, env, row));
                let (of, ty) = of.unwrap_or_else(|| (by.again(), Type::Unknown));
                (at_extreme(&column, which, by, of), read(&column), ty)
            }
            _ => {
                let made = self.unread_aggregate(name, call, env, row);
                return (made, found);
            }
        };
        let agg = match only {
            Some(only) => agg.only(only),
            None => agg,
        };
        found
            .aggregates
            .push(agg.at(self.s.place(super::span(call.syntax())), self.s.via()));
        // A string is "" where no row gave one.
        let value = if ty == Type::Str && (has_only || !found.keyed) {
            Term::call("coalesce", vec![value, Term::text("")])
        } else {
            value
        };
        (Expressed::Value(value, ty), found)
    }

    /// An aggregate that is not lowered: its text, and what each argument
    /// reads, which a `let` may have written elsewhere.
    fn unread_aggregate(
        &mut self,
        name: &str,
        call: &FunctionCall,
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Expressed {
        let mut of = vec![BoxArgument::Of(Term::text(self.text(call.syntax())))];
        for argument in call.arguments() {
            match argument {
                Argument::Expr(value) => of.push(BoxArgument::Of(self.term(&value, env, row).0)),
                other => of.extend(self.whole_text(other.syntax())),
            }
        }
        of.push(BoxArgument::Row);
        let of = Boxed::new(name, Why::Unsupported, of);
        Expressed::Value(Term::boxed(of), Type::Unknown)
    }

    /// The columns an item gives: several, for `arg_max(t, a, b)`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    pub(super) fn several(
        &mut self,
        call: &FunctionCall,
        name: &str,
        skip: &[String],
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Option<Vec<(String, Term, Type)>> {
        let star = call.arguments().any(|a| is_star(&a));
        let args: Vec<Expr> = call
            .arguments()
            .filter(|a| !is_star(a))
            .map(|a| match a {
                Argument::Expr(e) => Some(e),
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
                let (by, by_ty) = self.term(args.first()?, env, row);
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
                    let (of, ty) = self.term(arg, env, row);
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
                    let (of, ty) = self.term(arg, env, row);
                    let title = self
                        .title(arg, row)
                        .unwrap_or_else(|| format!("any_arg{n}"));
                    let title = if name == "any" {
                        format!("any_{title}")
                    } else {
                        title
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
                let (of, ty) = self.term(args.first()?, env, row);
                let (of, ty) = if ty.is_loose() {
                    (self.converted(of, ty, Type::Real), Type::Real)
                } else {
                    (of, ty)
                };
                let title = args
                    .first()
                    .and_then(|a| self.title(a, row))
                    .unwrap_or_default();
                for arg in args.iter().skip(1) {
                    let p = self.term(arg, env, row).0;
                    let written = self.text(arg.syntax()).replace('.', "_");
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
fn typical(
    accuracy: Option<&Expr>,
    kql: &mut Kql<'_>,
    env: &Scope,
    row: &mut Row<'_>,
) -> crate::form::Json {
    let accuracy = accuracy.and_then(|a| whole_of(&kql.term(a, env, row).0));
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

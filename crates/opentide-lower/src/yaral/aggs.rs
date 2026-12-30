//! The functions of many rows, and the counts `condition` makes.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{count_column, fits, grows};
use super::funcs::arguments;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::counted;
use super::{Ctx, Lowering, NEST, walk};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, From, Json, Limit, Order, Predicate, Term,
    Why,
};
use crate::words::{Dir, Method, OfOne, Over, Place, Truth};

/// The functions that make one value of many rows.
pub(super) const AGGREGATES: &[&str] = &[
    "array",
    "array_distinct",
    "avg",
    "count",
    "count_distinct",
    "earliest",
    "latest",
    "max",
    "min",
    "stddev",
    "sum",
    "window.avg",
    "window.first",
    "window.last",
    "window.median",
    "window.range",
    "window.stddev",
    "window.variance",
];

#[verus_verify]
impl Lowering<'_, '_> {
    /// The number of different events or values a `#` variable stands for.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            plainly(r.formal()),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s)]
                ctx is Grouped && fits(*final(self), ctx, q, w, s) ==> worth(
                    w,
                    r,
                    s,
                    counted(q, name@),
                ),
    )]
    pub(super) fn count_of(&mut self, name: &str, at: ByteSpan, ctx: Ctx) -> Term {
        let place = self.session.place(at);
        if !matches!(ctx, Ctx::Grouped) {
            let named = Term::text(name).at(place, self.session.via());
            let of = Boxed::new("yaral.count", Why::Unsupported, vec![Argument::Of(named)]);
            let made = Term::boxed(of);
            proof_decl! { let ghost first = made; }
            return made.at(place, self.session.via());
        }
        let mut column = "$count.".to_owned();
        column.push_str(name);
        if let Some(made) = self.new_count(name, column.as_str(), place) {
            self.counts.push(made);
        }
        let made = Term::field(column.as_str(), None);
        proof_decl! { let ghost first = made; }
        let r = made.at(place, self.session.via());
        proof! {
            reveal_strlit("$count.");
            assert(column@ == count_column(name@));
            assert forall|q: Asked, w: World, s: Scope| #![trigger fits(*self, ctx, q, w, s)]
                fits(*self, ctx, q, w, s) implies worth(w, r, s, counted(q, name@)) by {
                let v = counted(q, name@);
                assert(gives(w, means::Term::Field(count_column(name@), None), s, v));
                assert(worth(w, first, s, v));
                lemma_placed_worth(w, r, first, s, v);
            }
        }
        r
    }

    /// How a variable that `condition` counts is counted, where it is not yet.
    // unproved(library): it claims nothing; the column's value is what the
    // groups have under it (`fits_counts`)
    #[verus_verify(external_body)]
    fn new_count(&self, name: &str, column: &str, place: ByteSpan) -> Option<(String, Aggregate)> {
        if self.counts.iter().any(|(n, _)| n == name) {
            return None;
        }
        let input = self.input_counted(name);
        let of = if let Some(input) = input {
            self.there(input, Ctx::Above).at(place, self.session.via())
        } else if let Some(found) = self.placeholders.get(name) {
            let input = found.inputs.first().copied().unwrap_or(0);
            let value = format!("$ph.{name}");
            self.named(input, &value, Ctx::Above)
                .at(place, self.session.via())
        } else {
            Term::constant(Constant::Missing).at(place, self.session.via())
        };
        // A row that is there has a marker and no id: such rows are only
        // ever counted as none or some.
        let of = if input.is_some_and(|i| self.has_no_id(i)) {
            Agg::Count(of)
        } else {
            Agg::Distinct(of)
        };
        let mut made = Aggregate::new(column, of).at(place, self.session.via());
        let sharing = match (input, self.placeholders.get(name)) {
            (None, Some(found)) => found.inputs.iter().copied().collect(),
            _ => BTreeSet::new(),
        };
        let sharing: Vec<_> = sharing.into_iter().map(|i| BTreeSet::from([i])).collect();
        if let Some(there) = self.all_there(&sharing, place) {
            made = made.only(Predicate::open(
                &self.profile.unknown("absent_shared"),
                there,
                Predicate::literal(Truth::True).at(place, &[]),
            ));
        }
        Some((name.to_owned(), made))
    }
}

impl Lowering<'_, '_> {
    /// A function of many rows, which only `outcome` has.
    // unproved(pending #5246)
    pub(super) fn aggregate(&mut self, expr: &Part, name: &str, call: &Call, depth: u32) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        if self.aggregating.is_none() {
            return self.boxed_call(expr, name, call, Why::Unsupported, Ctx::Above, depth);
        }
        let args = arguments(call);
        // What is aggregated is read over the joined rows, and aggregates do
        // not nest.
        let held = self.aggregating.take();
        let values: Vec<Term> = args
            .iter()
            .take(4)
            .map(|(_, a)| self.value(a, Ctx::Above, depth + 1))
            .collect();
        self.aggregating = held;
        let made = self.aggregate_of(name, &args, values);
        let Some(agg) = made else {
            return self.boxed_call(expr, name, call, Why::Unsupported, Ctx::Above, depth);
        };
        let column = format!("$agg.{}", self.made);
        self.made += 1;
        let mut aggregate = Aggregate::new(&column, agg).at(place, self.session.via());
        match name {
            "array" | "array_distinct" => {
                let max = if self.search { 1_000 } else { 25 };
                aggregate = aggregate.with("max", Limit::by(From::Engine, max));
            }
            "stddev" | "window.stddev" | "window.variance" => {
                // The examples of the window functions are a sample's.
                if name == "stddev" {
                    aggregate = aggregate.with(
                        "over",
                        Choice::open(
                            &self.profile.unknown("stdev_over"),
                            Over::Sample,
                            Over::Population,
                        ),
                    );
                }
                aggregate = aggregate.with(
                    "one",
                    Choice::open(
                        &self.profile.unknown("stdev_one"),
                        OfOne::Missing,
                        OfOne::Zero,
                    ),
                );
            }
            _ => {}
        }
        let skips = self.ignoring_zeros(name, &args, place);
        let ignores = skips.is_some();
        if let Some(where_) = skips {
            aggregate = aggregate.only(where_);
        } else if name != "sum"
            && let Some((_, of)) = args.first()
            && let Some(there) = self.all_there(&self.needs_of(of), place)
        {
            let inputs = &self.inputs;
            let table =
                |i: &usize| matches!(inputs.get(*i).map(|x| &x.source), Some(Source::Table(_)));
            aggregate = aggregate.only(if self.reads_of(of).iter().any(table) {
                there
            } else {
                Predicate::open(
                    &self.profile.unknown("absent_values"),
                    Predicate::literal(Truth::True).at(place, &[]),
                    there,
                )
            });
        }
        if let Some(all) = &mut self.aggregating {
            all.push(aggregate);
        }
        // `window.range` answers with the least and the greatest.
        let greatest = (name == "window.range")
            .then(|| self.greatest(&args, place, depth))
            .flatten();
        let mut made = Term::field(&column, None).at(place, self.session.via());
        if name == "window.median"
            && let Some(upper) = self.upper_median(&args, place, depth)
        {
            let one = self.profile.unknown("median_pick");
            made = Term::open(&one, made, upper).at(place, self.session.via());
        }
        let zeroed = |this: &Self, made: Term| {
            if !ignores {
                return made;
            }
            // What is left of a group of zeros alone is zero.
            let zero = Term::constant(Constant::Int(0)).at(place, this.session.via());
            Term::call("coalesce", vec![made, zero]).at(place, this.session.via())
        };
        made = zeroed(self, made);
        if let Some(greatest) = greatest {
            made = Term::call("list", vec![made, zeroed(self, greatest)])
                .at(place, self.session.via());
        }
        made
    }

    /// That a joined row has an event of one of the inputs of each set, or nothing
    /// where it always has.
    // unproved(pending #5246)
    fn all_there(&self, needs: &[BTreeSet<usize>], place: ByteSpan) -> Option<Predicate> {
        let one = |mut of: Vec<Predicate>, joined: fn(Vec<Predicate>) -> Predicate| {
            if of.len() > 1 {
                return Some(joined(of).at(place, &[]));
            }
            of.pop()
        };
        let there = needs
            .iter()
            .filter(|need| need.is_subset(&self.optional))
            .filter_map(|need| {
                let of = need.iter().map(|input| {
                    Predicate::present(self.there(*input, Ctx::Above).at(place, &[])).at(place, &[])
                });
                one(of.collect(), Predicate::some_of)
            });
        one(there.collect(), Predicate::all)
    }

    /// The greatest value, beside the least one.
    // unproved(pending #5246)
    fn greatest(
        &mut self,
        args: &[(Option<&str>, &Part)],
        place: ByteSpan,
        depth: u32,
    ) -> Option<Term> {
        let (_, of) = args.first()?;
        let held = self.aggregating.take();
        let of = self.value(of, Ctx::Above, depth + 1);
        self.aggregating = held;
        let column = format!("$agg.{}", self.made);
        self.made += 1;
        let mut aggregate = Aggregate::new(&column, Agg::Max(of)).at(place, self.session.via());
        if let Some(where_) = self.ignoring_zeros("window.range", args, place) {
            aggregate = aggregate.only(where_);
        }
        self.aggregating.as_mut()?.push(aggregate);
        Some(Term::field(&column, None).at(place, self.session.via()))
    }

    /// The other of the two middle values: the first past the half.
    // unproved(pending #5246)
    fn upper_median(
        &mut self,
        args: &[(Option<&str>, &Part)],
        place: ByteSpan,
        depth: u32,
    ) -> Option<Term> {
        let (_, of) = args.first()?;
        let held = self.aggregating.take();
        let of = self.value(of, Ctx::Above, depth + 1);
        self.aggregating = held;
        let past_half = Json {
            at: 0,
            kind: opentide_mir::Kind::Real(50.000_001_f64.to_bits()),
        };
        let column = format!("$agg.{}", self.made);
        self.made += 1;
        let agg = Agg::Percentile(of, past_half, Choice::of(Method::Nearest));
        let mut aggregate = Aggregate::new(&column, agg).at(place, self.session.via());
        if let Some(where_) = self.ignoring_zeros("window.median", args, place) {
            aggregate = aggregate.only(where_);
        }
        self.aggregating.as_mut()?.push(aggregate);
        Some(Term::field(&column, None).at(place, self.session.via()))
    }

    /// `window.avg(x, true)` and `window.median(x, true)` skip zeros.
    // unproved(pending #5246)
    fn ignoring_zeros(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        place: ByteSpan,
    ) -> Option<Predicate> {
        if !matches!(name, "window.avg" | "window.median" | "window.range") {
            return None;
        }
        let [(_, of), (_, flag)] = args else {
            return None;
        };
        if flag.is != Kind::Bool(true) {
            return None;
        }
        let held = self.aggregating.take();
        let of = self.value(of, Ctx::Above, NEST - 8);
        self.aggregating = held;
        let zero = Term::constant(Constant::Int(0)).at(place, &[]);
        Some(
            Predicate::test(of, crate::form::Op::Eq(None), vec![zero], Truth::False)
                .negated()
                .at(place, &[]),
        )
    }

    // unproved(pending #5246)
    fn aggregate_of(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        values: Vec<Term>,
    ) -> Option<Agg> {
        let count = args.len();
        let flag = args
            .get(1)
            .is_some_and(|(_, of)| matches!(of.is, Kind::Bool(_)));
        // An argument that nothing here reads is not dropped: the call is a box.
        let read = match name {
            "window.first" | "window.last" => count == 2,
            "window.avg" | "window.median" | "window.range" => count == 1 || count == 2 && flag,
            _ => count == 1,
        };
        if !read {
            return None;
        }
        let mut values = values.into_iter();
        let first = values.next()?;
        Some(match name {
            "array" => Agg::List(first),
            "array_distinct" => Agg::Set(first),
            "count" => Agg::Count(first),
            "count_distinct" => Agg::Distinct(first),
            "sum" => Agg::Sum(first),
            "avg" | "window.avg" => Agg::Avg(first),
            "min" | "earliest" | "window.range" => Agg::Min(first),
            "max" | "latest" => Agg::Max(first),
            "stddev" | "window.stddev" => Agg::Stdev(first, Over::Sample, OfOne::Missing),
            "window.variance" => Agg::Variance(first, Over::Sample, OfOne::Missing),
            // The value at half the rank: one of the two middle ones.
            "window.median" => {
                Agg::Percentile(first, crate::form::int(50), Choice::of(Method::Nearest))
            }
            "window.first" | "window.last" => {
                let value = values.next()?;
                let order = Order(vec![(first, Choice::of(Dir::Asc), Choice::of(Place::Last))]);
                if name == "window.first" {
                    Agg::First(value, order.into())
                } else {
                    Agg::Last(value, order.into())
                }
            }
            _ => return None,
        })
    }

    /// Whether an expression calls a function of many rows.
    // unproved(pending #5246)
    pub(super) fn aggregates_in(expr: &Part) -> bool {
        walk(expr).any(|p| matches!(&p.is, Kind::Call(c) if AGGREGATES.contains(&c.name.as_str())))
    }
}

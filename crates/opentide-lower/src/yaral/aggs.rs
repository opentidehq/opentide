//! The functions of many rows, and the counts `condition` makes.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::aggs_read::{
    all_covered, is_proved, is_total_json, is_total_of, is_total_with, lemma_no_condition,
    lemma_option_names, said_by,
};
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::expr::{gives_value, lemma_placed_worth, lemma_same_ready, ready};
use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{count_column, fits, grows, lemma_fits_fewer, proved_in};
use super::funcs::arguments;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{counted, value_in as meant};
#[cfg(verus_keep_ghost)]
use super::totals::lemma_names;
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

    /// The aggregate of a function of many rows, of what its arguments are worth, or
    /// none where an argument is one that nothing here reads: it is not dropped, and the
    /// call is a box. `flag` is whether the second argument is `true` or `false`.
    #[verus_spec(r =>
        ensures
            r matches Some(agg) ==> is_proved(name@) ==> {
                &&& values@.len() > 0
                &&& agg.reads() == Some(values@[0])
                &&& agg.says() == said_by(name@)
            },
            is_proved(name@) && count == 1 && values@.len() > 0 ==> r is Some,
    )]
    fn aggregate_of(name: &str, count: usize, flag: bool, values: Vec<Term>) -> Option<Agg> {
        let read = if name == "window.first" || name == "window.last" {
            count == 2
        } else if name == "window.avg" || name == "window.median" || name == "window.range" {
            count == 1 || count == 2 && flag
        } else {
            count == 1
        };
        if !read || values.is_empty() {
            return None;
        }
        let mut values = values;
        let first = values.swap_remove(0);
        proof! { lemma_names(); }
        if name == "array" {
            Some(Agg::List(first))
        } else if name == "array_distinct" {
            Some(Agg::Set(first))
        } else if name == "count" {
            Some(Agg::Count(first))
        } else if name == "count_distinct" {
            Some(Agg::Distinct(first))
        } else if name == "sum" {
            Some(Agg::Sum(first))
        } else if name == "avg" || name == "window.avg" {
            Some(Agg::Avg(first))
        } else if name == "min" || name == "earliest" || name == "window.range" {
            Some(Agg::Min(first))
        } else if name == "max" || name == "latest" {
            Some(Agg::Max(first))
        } else if name == "stddev" || name == "window.stddev" {
            Some(Agg::Stdev(first, Over::Sample, OfOne::Missing))
        } else if name == "window.variance" {
            Some(Agg::Variance(first, Over::Sample, OfOne::Missing))
        } else if name == "window.median" {
            // The value at half the rank: one of the two middle ones.
            let half = crate::form::int(50);
            Some(Agg::Percentile(first, half, Choice::of(Method::Nearest)))
        } else if name == "window.first" || name == "window.last" {
            let value = values.pop()?;
            let by = Order(vec![(first, Choice::of(Dir::Asc), Choice::of(Place::Last))]);
            Some(if name == "window.first" {
                Agg::First(value, Choice::of(by))
            } else {
                Agg::Last(value, Choice::of(by))
            })
        } else {
            None
        }
    }

    /// What the arguments of a function of many rows, at most four, are worth on a joined row:
    /// aggregates do not nest.
    #[verus_spec(r =>
        ensures
            r@.len() == if args@.len() < 4 { args@.len() } else { 4 },
            depth < NEST && args@.len() > 0 && all_covered(args@, depth as nat + 1) ==> gives_value(
                *old(self),
                *final(self),
                r@[0],
                *args@[0].1,
                Ctx::Above,
                depth as nat + 1,
            ),
    )]
    fn aggregated(&mut self, args: &[(Option<&str>, &Part)], depth: u32) -> Vec<Term> {
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost all = depth < NEST && all_covered(args@, below) && proved_in(was);
        }
        let held = self.aggregating.take();
        let mut out: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i == out@.len(),
                i <= args@.len(),
                i <= 4,
                below == depth as nat + 1,
                all == (depth < NEST && all_covered(args@, below) && proved_in(was)),
                all ==> grows(was, *self),
                all && i > 0 ==> gives_value(was, *self, out@[0], *args@[0].1, Ctx::Above, below),
            decreases args@.len() - i,
        ))]
        while i < args.len() && i < 4 {
            proof_decl! { let ghost (before, had) = (*self, out@); }
            let term = self.value(args[i].1, Ctx::Above, depth.saturating_add(1));
            out.push(term);
            proof! {
                if all {
                    lemma_grows_on(was, before, *self);
                    let of = *args@[0].1;
                    let first = out@[0];
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, Ctx::Above, q, w, s), meant(q, of, below, None)]
                        fits(*self, Ctx::Above, q, w, s) && ready(was, Ctx::Above, q, of, below)
                            implies worth(w, first, s, meant(q, of, below, None)) by {
                        if i == 0 {
                            lemma_same_ready(was, before, Ctx::Above, q, of, below);
                        } else {
                            assert(first == had[0]);
                            lemma_fits_fewer(before, *self, Ctx::Above, q, w, s);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost last = *self; }
        self.aggregating = held;
        proof! {
            if all && args@.len() > 0 {
                assert(grows(last, *self) && grows(*self, last));
                lemma_grows_on(was, last, *self);
                let of = *args@[0].1;
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, Ctx::Above, q, w, s), meant(q, of, below, None)]
                    fits(*self, Ctx::Above, q, w, s) && ready(was, Ctx::Above, q, of, below)
                        implies worth(w, out@[0], s, meant(q, of, below, None)) by {
                    lemma_fits_fewer(last, *self, Ctx::Above, q, w, s);
                }
            }
        }
        out
    }

    /// The aggregate of a function of many rows, under a column, of every row of a group.
    #[verus_spec(r =>
        ensures
            r matches Some(made) ==> depth < NEST && is_proved(name@) && all_covered(args@, depth as nat + 1)
                ==> args@.len() > 0 && is_total_of(
                *old(self),
                *final(self),
                made,
                name@,
                column@,
                *args@[0].1,
                depth as nat + 1,
            ),
            depth < NEST && is_proved(name@) && args@.len() == 1 && all_covered(
                args@,
                depth as nat + 1,
            ) ==> r is Some,
    )]
    fn total(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        column: &str,
        place: ByteSpan,
        depth: u32,
    ) -> Option<Aggregate> {
        let values = self.aggregated(args, depth);
        proof_decl! { let ghost given = values@; }
        let flag = args.len() > 1 && matches!(args[1].1.is, Kind::Bool(_));
        let agg = Self::aggregate_of(name, args.len(), flag, values)?;
        proof_decl! { let ghost of = agg; }
        let made = self.total_of(name, column, agg, place);
        proof! {
            if depth < NEST && is_proved(name@) && all_covered(args@, depth as nat + 1) {
                lemma_no_condition(column@, of, name@);
                assert(is_total_with(made, name@, column@, self.search, of, given[0]));
            }
        }
        Some(made)
    }

    /// The aggregate under its column, with what the pages say of the function beside it:
    /// how many elements an array keeps, and what is open of a deviation.
    #[verus_spec(r =>
        ensures
            is_total_json(r.formal(), aggregate_json(column@, agg), name@, self.search),
            get(aggregate_json(column@, agg), "where"@) is None ==> get(r.formal(), "where"@)
                is None,
    )]
    fn total_of(&self, name: &str, column: &str, agg: Agg, place: ByteSpan) -> Aggregate {
        proof_decl! { let ghost base = aggregate_json(column@, agg); }
        let first = Aggregate::new(column, agg);
        let made = first.at(place, self.session.via());
        proof! { lemma_names(); lemma_option_names(); }
        if name == "array" || name == "array_distinct" {
            let max: u32 = if self.search { 1_000 } else { 25 };
            made.with("max", Limit::by(From::Engine, max))
        } else if name == "stddev" || name == "window.stddev" || name == "window.variance" {
            // The examples of the window functions are a sample's.
            let made = if name == "stddev" {
                let over = self.profile.unknown("stdev_over");
                made.with("over", Choice::open(&over, Over::Sample, Over::Population))
            } else {
                made
            };
            let one = self.profile.unknown("stdev_one");
            made.with("one", Choice::open(&one, OfOne::Missing, OfOne::Zero))
        } else {
            made
        }
    }
}

impl Lowering<'_, '_> {
    /// A function of many rows, which only `outcome` has.
    // unproved(pending #5246)
    pub(super) fn aggregate(&mut self, expr: &Part, name: &str, call: &Call, depth: u32) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        if self.aggregating.is_none() {
            return self.boxed_call(expr, Why::Unsupported, Ctx::Above);
        }
        let args = arguments(call);
        // What is aggregated is read over the joined rows, and aggregates do
        // not nest: no other column is made on the way.
        let column = format!("$agg.{}", self.made);
        let Some(mut aggregate) = self.total(name, &args, &column, place, depth) else {
            return self.boxed_call(expr, Why::Unsupported, Ctx::Above);
        };
        self.made += 1;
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

    /// Whether an expression calls a function of many rows.
    // unproved(pending #5246)
    pub(super) fn aggregates_in(expr: &Part) -> bool {
        walk(expr).any(|p| matches!(&p.is, Kind::Call(c) if AGGREGATES.contains(&c.name.as_str())))
    }
}

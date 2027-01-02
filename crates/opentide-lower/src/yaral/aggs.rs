//! The functions of many rows, and the counts `condition` makes.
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
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits as in_range;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::aggs_read::{
    adds_greatest, adds_upper_median, agg_column, all_covered, all_tables, are_both, cut_down,
    for_sets, half_more, has_function, has_one_of, is_beside, is_count_of, is_left_out,
    is_median_of, is_moment, is_of_two, is_only, is_open_of, is_past_half, is_proved, is_range_of,
    is_read, is_said_of, is_second, is_shared_open, is_table_input, is_total_but, is_total_json,
    is_total_of, is_total_with, kept_sets, leaves_none, left_sides, lemma_alone_read, lemma_always,
    lemma_beside, lemma_both, lemma_coalesce_two, lemma_column_read, lemma_cut, lemma_each_shared,
    lemma_either, lemma_field_worth, lemma_half_more, lemma_is_open, lemma_listed_two,
    lemma_median_pick, lemma_median_read, lemma_microsecond_round, lemma_no_condition,
    lemma_number_plain, lemma_one_set, lemma_one_taken, lemma_option_names, lemma_range_read,
    lemma_read_from, lemma_read_more, lemma_read_names, lemma_second_aside, lemma_there_or_value,
    lemma_total_but, lemma_total_later, lemma_total_named, makes_two, median_of, nought_of, owned,
    range_of, read_as, read_by, reads_alone, reads_column, reads_median, reads_one, reads_range,
    reads_two, said_by, says_left_out, shared, shared_have_ids, shared_there, skips_zeros,
    there_is, to_the_microsecond, was_read, worth_json,
};
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::columns::lemma_placed;
#[cfg(verus_keep_ghost)]
use super::counts::counts_term;
#[cfg(verus_keep_ghost)]
use super::ended::{is_end_made, is_end_name, is_order_by};
#[cfg(verus_keep_ghost)]
use super::exists::counted_input;
#[cfg(verus_keep_ghost)]
use super::expr::{covered, gives_value, lemma_placed_worth, lemma_same_ready, ready};
use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{count_column, fits, grows, has_counted, lemma_fits_fewer, proved_in};
use super::funcs::{ARGUMENTS, arguments, names_arguments};
use super::given::listed;
#[cfg(verus_keep_ghost)]
use super::having::all_have;
use super::kinds::aggregates;
#[cfg(verus_keep_ghost)]
use super::kinds::is_aggregate;
use super::kinds::without_fields;
#[cfg(verus_keep_ghost)]
use super::lines::{is_bare, lemma_value_aside, totals_somewhere};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{counted, value_in as meant};
#[cfg(verus_keep_ghost)]
use super::needs::{lemma_every_grows, needs_one, reads_every};
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, lemma_preorder, pointed, preorder, values_of};
#[cfg(verus_keep_ghost)]
use super::totals::lemma_names;
use super::{Ctx, Lowering, NEST};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::eql::value::decimal;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
use crate::form::under;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, From, Json, Limit, Order,
    Predicate, Term, Why,
};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{second, true_when, value_in};
#[cfg(verus_keep_ghost)]
use crate::words::Kind as Kind_;
use crate::words::{Dir, Method, OfOne, Over, Place, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

verus! {

/// The percentile just past 50: the bits of `50.000_001`.
pub(super) const PAST_HALF: u64 = 0x4049_0000_0863_7bd0;

/// Whether a part is a call of a function of many rows.
pub(super) open spec fn calls_many(part: Part) -> bool {
    part.is matches Kind::Call(call) && is_aggregate(call.name@)
}

/// The functions that make one value of many rows.
pub(super) const AGGREGATES: [&str; 18] = [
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

/// Whether each of these arguments is a part below one.
pub(super) open spec fn args_under(args: Seq<(Option<&str>, &Part)>, part: Part) -> bool {
    forall|i: int| 0 <= i < args.len() ==> is_smaller_than(*(#[trigger] args[i]).1, part)
}

} // verus!

/// The inputs of any of some sets.
#[verus_spec(r =>
    ensures
        btree_set_inv(&r),
        (forall|k: int| 0 <= k < sets@.len() ==> btree_set_inv(#[trigger] &sets@[k])) ==> r@
            == read_by(sets@),
)]
fn united(sets: &[BTreeSet<usize>]) -> BTreeSet<usize> {
    proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
    let mut out: BTreeSet<usize> = BTreeSet::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= sets@.len(),
            btree_set_inv(&out),
            (forall|j: int| 0 <= j < sets@.len() ==> btree_set_inv(#[trigger] &sets@[j])) ==> out@
                == read_by(sets@.take(k as int)),
        decreases sets@.len() - k,
    ))]
    while k < sets.len() {
        let inputs = listed(&sets[k]);
        proof_decl! { let ghost had = out@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= inputs@.len(),
                btree_set_inv(&out),
                out@ == had.union(inputs@.take(i as int).to_set()),
            decreases inputs@.len() - i,
        ))]
        while i < inputs.len() {
            proof! { lemma_one_taken(inputs@, i as int); }
            out.insert(inputs[i]);
            i += 1;
        }
        proof! {
            assert(inputs@.take(i as int) =~= inputs@);
            if forall|j: int| 0 <= j < sets@.len() ==> btree_set_inv(#[trigger] &sets@[j]) {
                assert(btree_set_inv(&sets@[k as int]));
                lemma_read_more(sets@, k as int, inputs@);
            }
        }
        k += 1;
    }
    proof! { assert(sets@.take(k as int) =~= sets@); }
    out
}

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
        proof_decl! { let ghost was = *self; }
        if let Some(made) = self.new_count(name, column.as_str(), place) {
            self.counts.push(made);
            proof! {
                assert(self.counts@.last().0@ == name@);
                assert forall|n: Text| #[trigger] has_counted(was, n) implies has_counted(*self, n) by {
                    let k = choose|k: int| 0 <= k < was.counts@.len() && (#[trigger] was.counts@[k]).0@ == n;
                    assert(self.counts@[k].0@ == n);
                }
            }
        }
        proof! { assert(has_counted(*self, name@)); }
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
    #[verus_spec(r =>
        ensures
            r matches Some(one) ==> one.0@ == name@ && (counts_term(*self, name@) matches Some(x) ==> is_count_of(
                one.1,
                column@,
                self.search,
                x,
                counted_input(*self, name@) is Some || self.optional@.len() == 0,
            )),
            r is None ==> has_counted(*self, name@),
    )]
    fn new_count(&self, name: &str, column: &str, place: ByteSpan) -> Option<(String, Aggregate)> {
        if self.has_count(name) {
            return None;
        }
        let input = self.input_counted(name);
        let mut told = true;
        let first = if let Some(input) = input {
            // A row of a data table has a number (`numbers`). Another without an id has a
            // marker: such rows are only ever counted as none or some.
            let table = matches!(self.inputs[input].source, Source::Table(_));
            told = table || !self.has_no_id(input);
            self.there(input, Ctx::Above)
        } else if let Some(found) = self.placeholders.get(name) {
            let input = if found.inputs.is_empty() {
                0
            } else {
                found.inputs[0]
            };
            proof! { reveal_strlit("$ph."); }
            let mut value = "$ph.".to_owned();
            value.push_str(name);
            self.named(input, value.as_str(), Ctx::Above)
        } else {
            Term::constant(Constant::Missing)
        };
        proof_decl! { let ghost bare = first; }
        let of = first.at(place, self.session.via());
        proof_decl! { let ghost t = of; }
        let agg = if told {
            Agg::Distinct(of)
        } else {
            Agg::Count(of)
        };
        proof_decl! { let ghost given = agg; }
        let all = Aggregate::new(column, agg).at(place, self.session.via());
        proof_decl! { let ghost whole = all; }
        let shared = if input.is_some() || self.optional.is_empty() {
            None
        } else {
            self.without_shared(name, place)
        };
        let made = match shared {
            Some(meets) => all.only(meets),
            None => all,
        };
        proof! {
            if let Some(x) = counts_term(*self, name@) {
                lemma_names();
                lemma_option_names();
                lemma_no_condition(column@, given, "count_distinct"@);
                lemma_placed(t, bare, x);
                assert(is_said_of(whole, "count_distinct"@, column@, self.search, given, t));
                assert(is_said_of(made, "count_distinct"@, column@, self.search, given, t));
            }
        }
        Some((name.to_owned(), made))
    }

    /// Whether a variable that `condition` counts is counted already.
    #[verus_spec(r =>
        ensures
            r == has_counted(*self, name@),
    )]
    fn has_count(&self, name: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.counts@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.counts@[k]).0@ != name@,
            decreases self.counts@.len() - i,
        ))]
        while i < self.counts.len() {
            if self.counts[i].0.as_str() == name {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The rows without an event that shares a placeholder: whether its value counts there
    /// is open (`absent_shared`), between the rows that have each event that shares it and may
    /// be absent, and every row. Nothing only where every row has each of those.
    #[verus_spec(r =>
        ensures
            shared_have_ids(*self, name@) ==> match r {
                Some(p) => is_shared_open(*self, p, name@),
                None => forall|row: Record| #[trigger] shared_there(*self, row, name@),
            },
    )]
    fn without_shared(&self, name: &str, place: ByteSpan) -> Option<Predicate> {
        proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
        let mut sharing: BTreeSet<usize> = BTreeSet::new();
        if let Some(found) = self.placeholders.get(name) {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= found.inputs@.len(),
                    btree_set_inv(&sharing),
                    sharing@ == found.inputs@.take(i as int).to_set(),
                decreases found.inputs@.len() - i,
            ))]
            while i < found.inputs.len() {
                proof! { lemma_one_taken(found.inputs@, i as int); }
                sharing.insert(found.inputs[i]);
                i += 1;
            }
            proof! { assert(found.inputs@.take(i as int) =~= found.inputs@); }
        }
        proof! { assert(sharing@ =~= shared(*self, name@)); }
        let inputs = listed(&sharing);
        let mut each: Vec<BTreeSet<usize>> = Vec::new();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= inputs@.len(),
                each@.len() == k,
                forall|j: int| 0 <= j < k ==> btree_set_inv(#[trigger] &each@[j]) && each@[j]@ == Set::empty().insert(inputs@[j]),
            decreases inputs@.len() - k,
        ))]
        while k < inputs.len() {
            let mut one = BTreeSet::new();
            one.insert(inputs[k]);
            each.push(one);
            k += 1;
        }
        proof! {
            if shared_have_ids(*self, name@) {
                lemma_each_shared(*self, name@, sharing@, inputs@, each@);
            }
        }
        let there = self.all_there(&each, place);
        proof! {
            if there is None && shared_have_ids(*self, name@) {
                assert forall|row: Record| #[trigger] shared_there(*self, row, name@) by {
                    assert(all_have(*self, row, each@));
                }
            }
        }
        let there = there?;
        proof! {
            if shared_have_ids(*self, name@) {
                assert forall|w: World, s: Scope| #[trigger]
                    true_when(w, there, s, shared_there(*self, s.row, name@)) by {
                    assert(true_when(w, there, s, all_have(*self, s.row, each@)));
                }
            }
        }
        let truth = Predicate::literal(Truth::True);
        proof_decl! { let ghost bare = truth; }
        let always = truth.at(place, &[]);
        let why = self.profile.unknown("absent_shared");
        proof_decl! { let ghost (test, yes) = (there, always); }
        let r = Predicate::open(&why, there, always);
        proof! {
            if shared_have_ids(*self, name@) {
                assert forall|w: World, s: Scope| #[trigger] true_when(w, yes, s, true) by {
                    lemma_always(w, yes, bare, s);
                }
                lemma_is_open(r, why, test, yes);
                assert forall|w: World, s: Scope| #[trigger]
                    true_when(w, test, s, shared_there(*self, s.row, name@)) by {
                    assert(true_when(w, test, s, all_have(*self, s.row, each@)));
                }
                assert(is_open_of(r, why, test, yes));
                assert(is_shared_open(*self, r, name@));
            }
        }
        Some(r)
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
            is_end_name(name@) && count == 2 && values@.len() == 2 ==> (r matches Some(agg)
                && is_end_made(name@, agg, values@[0], values@[1])),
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
            // A row whose value to sort by stays missing is neither the first nor the last. An
            // absent integer, as `.seconds` of a time, is 0 and no missing value.
            let last = name == "window.last";
            let missing = if last { Place::First } else { Place::Last };
            let by = Order(vec![(first, Choice::of(Dir::Asc), Choice::of(missing))]);
            proof_decl! { let ghost order = by; }
            let by = Choice::of(by);
            proof! {
                assert(order.0@.len() == 1);
                assert(by.formal() == order.formal());
                assert(missing == super::ended::far_side(last));
                assert(is_order_by(by, first, last));
            }
            Some(if name == "window.first" {
                Agg::First(value, by)
            } else {
                Agg::Last(value, by)
            })
        } else {
            None
        }
    }

    /// What the arguments of a function of many rows, at most four, are worth on a joined row:
    /// aggregates do not nest.
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
        ensures
            r@.len() == if args@.len() < 4 { args@.len() } else { 4 },
            final(self).aggregating == old(self).aggregating,
            depth < NEST && args@.len() > 0 && all_covered(args@, depth as nat + 1) ==> gives_value(
                *old(self),
                *final(self),
                r@[0],
                *args@[0].1,
                Ctx::Above,
                depth as nat + 1,
            ),
        decreases of_call, 2nat, 0nat,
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
                args_under(args@, of_call),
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
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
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
            final(self).aggregating == old(self).aggregating,
            depth < NEST && is_proved(name@) && args@.len() == 1 && all_covered(
                args@,
                depth as nat + 1,
            ) ==> r is Some,
        decreases of_call, 2nat, 1nat,
    )]
    fn total(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        column: &str,
        place: ByteSpan,
        depth: u32,
    ) -> Option<Aggregate> {
        proof_with! { Ghost(of_call) }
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

#[verus_verify]
impl Lowering<'_, '_> {
    /// A function of many rows, which only `outcome` has.
    #[verus_spec(r =>
        requires
            expr.is matches Kind::Call(of) && of == *call,
            depth < NEST,
            name@ == call.name@,
        ensures
            old(self).aggregating matches Some(had) ==> reads_one(*call, depth as nat + 1) && proved_in(*old(self)) ==> {
                &&& final(self).aggregating matches Some(all)
                &&& all@.len() == had@.len() + 1
                &&& all@.take(had@.len() as int) == had@
                &&& exists|column: Text| #[trigger] is_total_but(
                    *old(self),
                    *final(self),
                    all@[had@.len() as int],
                    name@,
                    column,
                    values_of(call.args@)[0],
                    depth as nat + 1,
                    reads_every(*old(self), values_of(call.args@)[0]),
                )
            },
        decreases *expr, 3nat,
    )]
    pub(super) fn aggregate(&mut self, expr: &Part, name: &str, call: &Call, depth: u32) -> Term {
        proof_decl! {
            let ghost was = *self;
            let ghost all = reads_one(*call, depth as nat + 1) && proved_in(was);
            let ghost of = values_of(call.args@)[0];
        }
        let at = expr.at;
        let place = self.session.place(at);
        if self.aggregating.is_none() {
            return self.boxed_term(expr, "yaral", Why::Unsupported, Ctx::Above);
        }
        let args = arguments(call);
        proof! {
            assert forall|i: int| 0 <= i < args@.len() implies is_smaller_than(
                *(#[trigger] args@[i]).1,
                *expr,
            ) by {
                assert(children(*expr)[i] == values_of(call.args@)[i]);
                lemma_child_below(*expr, i);
            }
            assert(args_under(args@, *expr));
            if all {
                reveal_with_fuel(values_of, 2);
                assert(values_of(call.args@) =~= seq![of]);
                assert(*args@[0].1 == of);
                assert(all_covered(args@, depth as nat + 1));
            }
        }
        // What is aggregated is read over the joined rows, and aggregates do
        // not nest: no other column is made on the way.
        let column = self.own_column();
        proof_with! { Ghost(*expr) }
        let Some(total) = self.total(name, &args, column.as_str(), place, depth) else {
            return self.boxed_term(expr, "yaral", Why::Unsupported, Ctx::Above);
        };
        proof_decl! { let ghost (mid, bare) = (*self, total); }
        self.made = self.made.saturating_add(1);
        proof_with! { Ghost(*expr) }
        let skips = self.ignoring_zeros(name, &args, place);
        let ignores = skips.is_some();
        proof_decl! { let ghost later = *self; }
        let left = match skips {
            Some(zeros) => match self.without_absent(name, &args, &total, place) {
                Some(there) => Some(Predicate::all(vec![zeros, there]).at(place, &[])),
                None => Some(zeros),
            },
            None => self.without_absent(name, &args, &total, place),
        };
        let aggregate = match left {
            Some(meets) => total.only(meets),
            None => total,
        };
        proof! {
            if all {
                let (agg, t) = choose|agg: Agg, t: Term| #[trigger] is_total_with(bare, name@, column@, mid.search, agg, t)
                    && gives_value(was, mid, t, of, Ctx::Above, depth as nat + 1);
                assert(grows(was, mid));
                assert(later.optional == was.optional);
                lemma_grows_on(was, mid, later);
                lemma_every_grows(was, later, of);
                lemma_total_but(was, mid, later, bare, aggregate, name@, column@, of, depth as nat + 1);
            }
        }
        proof_decl! { let ghost made = aggregate; }
        if let Some(all) = &mut self.aggregating {
            all.push(aggregate);
        }
        proof! {
            if all && was.aggregating is Some {
                let had = was.aggregating->0@;
                let now = self.aggregating->0@;
                assert(now.take(had.len() as int) =~= had);
                assert(now[had.len() as int] == made);
                lemma_total_later(was, later, *self, made, name@, column@, of, depth as nat + 1, reads_every(was, of));
            }
        }
        if ignores
            || name == "window.range"
            || name == "window.median"
            || name == "earliest"
            || name == "latest"
        {
            proof_with! { Ghost(*expr) }
            let r = self.total_read(name, &args, column.as_str(), ignores, place, depth);
            return r;
        }
        Term::field(column.as_str(), None).at(place, self.session.via())
    }

    /// The name of a column that no other has: `$agg.` and the number of aggregates made so
    /// far. Two numbers give two names ([`lemma_agg_columns`]).
    #[verus_spec(r =>
        ensures
            r@ == agg_column(self.made as nat),
    )]
    fn own_column(&self) -> String {
        let mut column = "$agg.".to_owned();
        decimal(self.made as u64, &mut column);
        column
    }

    /// The rows that an aggregate leaves out for an event that may be absent, or nothing
    /// where it leaves out none, as where no event may be absent.
    #[verus_spec(r =>
        ensures
            leaves_none(*self) ==> r is None,
            args@.len() == 1 && reads_every(*self, *args@[0].1) ==> r is None,
            r matches Some(p) ==> says_left_out(*self, p, total.formal()),
    )]
    fn without_absent(
        &self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        total: &Aggregate,
        place: ByteSpan,
    ) -> Option<Predicate> {
        if self.optional.is_empty() {
            return None;
        }
        // The value of `window.first` and `window.last` is behind what they sort by.
        let value = if (name == "window.first" || name == "window.last") && args.len() > 1 {
            args[1].1
        } else if !args.is_empty() {
            args[0].1
        } else {
            return None;
        };
        self.absent_left_out(value, total, place)
    }

    /// The rows that an aggregate reads, where some have no event that its value, `of`, reads.
    /// The module's aggregates leave a value out that is missing, as the value of a data table's
    /// column is where no row matches.
    #[verus_spec(r =>
        ensures
            needs_one(*self, *of) ==> r is None,
            r matches Some(p) ==> says_left_out(*self, p, total.formal()),
    )]
    fn absent_left_out(&self, of: &Part, total: &Aggregate, place: ByteSpan) -> Option<Predicate> {
        let needs = self.needs_of(of);
        if self.has_to_read(needs.as_slice()) {
            return None;
        }
        proof_decl! { let ghost sets = needs@; }
        let r = self.lacking_left_out(needs, total, place);
        proof! {
            if r is Some {
                assert(says_left_out(*self, r->0, total.formal())) by {
                    assert(for_sets(*self, r->0, total.formal(), sets));
                }
            }
        }
        r
    }

    /// The same of a value whose events may all be absent, by their needs: nothing where every
    /// input that is read is a data table. Else whether the rows without any of the events read
    /// count is open (`absent_values`), between every row and the rows that have one of them, or
    /// where the argument has a value with their fields missing ([`is_left_out`]).
    #[verus_spec(r =>
        ensures
            kept_sets(*self, needs@) && all_tables(*self, read_by(needs@)) ==> r is None,
            kept_sets(*self, needs@) && owned(*self, read_by(needs@)) && !all_tables(
                *self,
                read_by(needs@),
            ) ==> match r {
                Some(p) => is_left_out(*self, p, total.formal(), read_by(needs@)),
                None => forall|row: Record| #[trigger] has_one_of(*self, row, read_by(needs@)),
            },
    )]
    fn lacking_left_out(
        &self,
        needs: Vec<BTreeSet<usize>>,
        total: &Aggregate,
        place: ByteSpan,
    ) -> Option<Predicate> {
        proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
        // A field of one that is absent is its zero value, so a row is left out only where all
        // of them are.
        let read: BTreeSet<usize> = united(&needs);
        if self.are_tables(&read) {
            return None;
        }
        let sets = vec![read];
        proof! {
            if kept_sets(*self, needs@) && owned(*self, read_by(needs@)) {
                assert(sets@[0]@ == read_by(needs@));
                lemma_one_set(*self, sets@);
            }
        }
        let there = self.all_there(&sets, place);
        proof! {
            if there is None && kept_sets(*self, needs@) && owned(*self, read_by(needs@)) {
                assert forall|row: Record| #[trigger] has_one_of(*self, row, read_by(needs@)) by {
                    assert(all_have(*self, row, sets@));
                }
            }
        }
        let there = there?;
        proof! {
            if kept_sets(*self, needs@) && owned(*self, read_by(needs@)) {
                assert forall|w: World, s: Scope| #[trigger]
                    true_when(w, there, s, has_one_of(*self, s.row, read_by(needs@))) by {
                    assert(true_when(w, there, s, all_have(*self, s.row, sets@)));
                }
            }
        }
        // What the argument is where each field of these events is null.
        let value = match under(total.draft(), "of") {
            Some(of) => {
                let nulled = without_fields(of);
                proof_decl! { let ghost (from, to) = (*of, nulled); }
                let term = Term::from_json(nulled);
                Some(term)
            }
            None => None,
        };
        proof_decl! { let ghost (test, given) = (there, value); }
        let there = match value {
            Some(value) => {
                let has = Predicate::present(value);
                proof_decl! { let ghost bare = has; }
                let has = has.at(place, &[]);
                proof_decl! { let ghost placed = has; }
                let of = vec![there, has];
                proof! { assert(of@ =~= seq![test, placed]); }
                let either = Predicate::some_of(of);
                proof_decl! { let ghost whole = either; }
                let r = either.at(place, &[]);
                proof! {
                    assert forall|w: World, s: Scope, v: Value|
                        kept_sets(*self, needs@) && owned(*self, read_by(needs@)) && #[trigger] worth_json(w, value.formal(), s, v)
                            implies true_when(w, r, s, has_one_of(*self, s.row, read_by(needs@)) || there_is(v)) by {
                        assert(true_when(w, test, s, all_have(*self, s.row, sets@)));
                        lemma_there_or_value(w, r, whole, test, placed, bare, value, s, v, has_one_of(*self, s.row, read_by(needs@)), sets@, *self);
                    }
                }
                r
            }
            None => there,
        };
        let truth = Predicate::literal(Truth::True);
        proof_decl! { let ghost bare = truth; }
        let always = truth.at(place, &[]);
        let why = self.profile.unknown("absent_values");
        proof_decl! { let ghost (yes, other) = (always, there); }
        let r = Predicate::open(&why, always, there);
        proof! {
            if kept_sets(*self, needs@) && owned(*self, read_by(needs@)) {
                assert forall|w: World, s: Scope| #[trigger] true_when(w, yes, s, true) by {
                    lemma_always(w, yes, bare, s);
                }
                lemma_is_open(r, why, yes, other);
                assert(left_sides(*self, other, total.formal(), read_by(needs@)));
            }
        }
        Some(r)
    }

    /// Whether every one of some inputs is a data table.
    #[verus_spec(r =>
        ensures
            btree_set_inv(read) ==> r == all_tables(*self, read@),
    )]
    fn are_tables(&self, read: &BTreeSet<usize>) -> bool {
        let inputs = listed(read);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= inputs@.len(),
                btree_set_inv(read) ==> forall|n: usize| #[trigger] read@.contains(n) <==> inputs@.contains(n),
                forall|k: int| 0 <= k < i ==> is_table_input(*self, #[trigger] inputs@[k]),
            decreases inputs@.len() - i,
        ))]
        while i < inputs.len() {
            let n = inputs[i];
            if n >= self.inputs.len() || !matches!(self.inputs[n].source, Source::Table(_)) {
                proof! {
                    assert(inputs@.contains(inputs@[i as int]));
                    if btree_set_inv(read) {
                        assert(read@.contains(n));
                        assert(!is_table_input(*self, n));
                    }
                }
                return false;
            }
            i += 1;
        }
        proof! {
            if btree_set_inv(read) {
                assert forall|n: usize| #[trigger] read@.contains(n) implies is_table_input(*self, n) by {
                    assert(inputs@.contains(n));
                    let k = choose|k: int| 0 <= k < inputs@.len() && inputs@[k] == n;
                    assert(is_table_input(*self, inputs@[k]));
                }
            }
        }
        true
    }

    /// The time in a column at the resolution of `earliest` and `latest`, which is a
    /// microsecond: cut to it, or the nearest. A missing value stays missing. A time is one
    /// that its half a microsecond more, and the microsecond below it, still are times.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            self.profile.says().language == "yaral"@ ==> forall|w: World, s: Scope, v: Value|
                #![trigger gives(w, means::Term::Field(column@, None), s, v)]
                gives(w, means::Term::Field(column@, None), s, v) && is_moment(v) ==> worth(
                    w,
                    r,
                    s,
                    to_the_microsecond(w.env, v),
                ),
    )]
    fn to_microseconds(&self, column: &str, place: ByteSpan) -> Term {
        let bare = Term::field(column, None);
        proof_decl! { let ghost field = bare; }
        let time = bare.at(place, self.session.via());
        let constant = Term::constant(Constant::Duration(Duration(500)));
        proof_decl! { let ghost length = constant; }
        let half = constant.at(place, self.session.via());
        let args = vec![time.again(), half];
        proof_decl! { let ghost given = args@; }
        let sum = Term::call("add", args);
        proof_decl! { let ghost added = sum; }
        let nearest = sum.at(place, self.session.via());
        proof_decl! { let ghost (early, late) = (time, nearest); }
        let why = self.profile.unknown("microsecond_round");
        let down = self.cut_to_microsecond(time, place);
        let up = self.cut_to_microsecond(nearest, place);
        proof_decl! { let ghost (low, high) = (down, up); }
        let either = Term::open(&why, down, up);
        proof_decl! { let ghost open = either; }
        let r = either.at(place, self.session.via());
        proof! {
            if self.profile.says().language == "yaral"@ {
                lemma_microsecond_round(why.name());
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger gives(w, means::Term::Field(column@, None), s, v)]
                    gives(w, means::Term::Field(column@, None), s, v) && is_moment(v)
                        implies worth(w, r, s, to_the_microsecond(w.env, v)) by {
                    lemma_field_worth(w, field, s, column@, v);
                    lemma_placed_worth(w, early, field, s, v);
                    assert(given[0].formal() == early.formal());
                    lemma_half_more(w, added, given, length, early, s, v);
                    lemma_placed_worth(w, late, added, s, half_more(v));
                    lemma_either(
                        w,
                        open,
                        why,
                        low,
                        high,
                        s,
                        to_the_microsecond(w.env, v),
                    );
                    lemma_placed_worth(w, r, open, s, to_the_microsecond(w.env, v));
                }
            }
        }
        r
    }

    /// A time cut to the microsecond it is in: its block of that width, from 1970.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, of, s, v)]
                worth(w, of, s, v) && (v is Missing || v is Time && in_range(v->Time_0 - 1_000)
                    && in_range(v->Time_0 + 0)) ==> worth(w, r, s, cut_down(v)),
    )]
    fn cut_to_microsecond(&self, of: Term, place: ByteSpan) -> Term {
        let constant = Term::constant(Constant::Time(0));
        proof_decl! { let ghost instant = constant; }
        let epoch = constant.at(place, self.session.via());
        proof_decl! { let ghost (given, from) = (of, epoch); }
        let args = vec![of];
        proof! { assert(args@ =~= seq![given]); }
        let first = Term::call("bin", args);
        proof_decl! { let ghost one = first.formal(); }
        let width = Limit::stated(Duration(1_000));
        proof_decl! { let ghost long = width.formal(); }
        let second = first.with("width", width);
        proof_decl! { let ghost two = second.formal(); }
        let third = second.with("origin", epoch);
        proof_decl! { let ghost three = third; }
        let r = third.at(place, self.session.via());
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, given, s, v)]
                worth(w, given, s, v) && (v is Missing || v is Time && in_range(v->Time_0 - 1_000)
                    && in_range(v->Time_0 + 0)) implies worth(w, r, s, cut_down(v)) by {
                lemma_constant_worth(w, Constant::Time(0), instant, s);
                lemma_placed_worth(w, from, instant, s, Value::Time(0));
                lemma_cut(w, one, two, three, long, given, from, s, v);
                lemma_placed_worth(w, r, three, s, cut_down(v));
            }
        }
        r
    }

    /// What is read of an aggregate that is not its column alone. `earliest` and `latest`: the
    /// column at the resolution of a microsecond. Of the others the column ([`read_as`]: a
    /// float for the two `window` functions that make a second aggregate, and zero for nothing
    /// where zeros are left out), which is all but for those two: `window.range` is the list of
    /// it and the greatest, and `window.median` it or the other middle value, which is open
    /// (`median_pick`).
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
            depth < NEST,
        ensures
            name@ == "earliest"@ || name@ == "latest"@ ==> *final(self) == *old(self) && (
            old(self).profile.says().language == "yaral"@ ==> forall|w: World, s: Scope, v: Value|
                #![trigger gives(w, means::Term::Field(column@, None), s, v)]
                gives(w, means::Term::Field(column@, None), s, v) && is_moment(v) ==> worth(
                    w,
                    r,
                    s,
                    to_the_microsecond(w.env, v),
                )),
            !(name@ == "earliest"@ || name@ == "latest"@) && !(name@ == "window.range"@ || name@
                == "window.median"@) ==> *final(self) == *old(self),
            !(name@ == "earliest"@ || name@ == "latest"@) && !makes_two(*old(self), name@, args@)
                ==> reads_alone(r, column@, name@, ignores),
            makes_two(*old(self), name@, args@) ==> {
                &&& final(self).aggregating matches Some(all)
                &&& all@.drop_last() == old(self).aggregating->0@
                &&& all@.len() > 0
                &&& final(self).profile.says().language == "yaral"@ ==> reads_two(
                    *old(self),
                    *final(self),
                    r,
                    column@,
                    name@,
                    args@,
                    ignores,
                    all@.last().formal(),
                    depth as nat,
                )
            },
        decreases of_call, 2nat, 4nat,
    )]
    fn total_read(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        column: &str,
        ignores: bool,
        place: ByteSpan,
        depth: u32,
    ) -> Term {
        proof! { lemma_read_names(); }
        if name == "earliest" || name == "latest" {
            self.to_microseconds(column, place)
        } else if name == "window.range" {
            proof_with! { Ghost(of_call) }
            self.range_read(args, column, ignores, place, depth)
        } else if name == "window.median" {
            proof_with! { Ghost(of_call) }
            self.median_read(args, column, ignores, place, depth)
        } else {
            let made = Term::field(column, None);
            proof_decl! { let ghost bare = made; }
            let made = made.at(place, self.session.via());
            proof_decl! { let ghost first = made; }
            let made = self.read_number(made, false, ignores, place);
            proof! { lemma_alone_read(bare, first, made, column@, false, ignores); }
            made
        }
    }

    /// `window.range` answers with the least and the greatest.
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
            depth < NEST,
        ensures
            !makes_two(*old(self), "window.range"@, args@) ==> reads_alone(
                r,
                column@,
                "window.range"@,
                ignores,
            ),
            makes_two(*old(self), "window.range"@, args@) ==> {
                &&& final(self).aggregating matches Some(all)
                &&& all@.drop_last() == old(self).aggregating->0@
                &&& all@.len() > 0
                &&& final(self).profile.says().language == "yaral"@ ==> reads_range(
                    *old(self),
                    *final(self),
                    r,
                    column@,
                    args@,
                    ignores,
                    all@.last().formal(),
                    depth as nat,
                )
            },
        decreases of_call, 2nat, 3nat,
    )]
    fn range_read(
        &mut self,
        args: &[(Option<&str>, &Part)],
        column: &str,
        ignores: bool,
        place: ByteSpan,
        depth: u32,
    ) -> Term {
        proof! { lemma_read_names(); }
        proof_decl! { let ghost was = *self; }
        proof_with! { Ghost(of_call) }
        let greatest = self.greatest(args, place, depth);
        proof_decl! { let ghost widest = greatest; }
        let made = Term::field(column, None);
        proof_decl! { let ghost bare = made; }
        let made = made.at(place, self.session.via());
        proof_decl! { let ghost first = made; }
        // Both functions give floats, of whole numbers too.
        let made = self.read_number(made, true, ignores, place);
        let Some(greatest) = greatest else {
            proof! { lemma_alone_read(bare, first, made, column@, true, ignores); }
            return made;
        };
        proof_decl! { let ghost least = made; }
        let other = self.read_number(greatest, true, ignores, place);
        let of = vec![made, other];
        proof_decl! { let ghost given = of@; }
        let both = Term::call("list", of);
        proof_decl! { let ghost listed = both; }
        let made = both.at(place, self.session.via());
        proof! {
            assert(given =~= seq![least, other]);
            if makes_two(was, "window.range"@, args@) && self.profile.says().language == "yaral"@ {
                lemma_range_read(bare, first, least, other, listed, made, column@, ignores, widest->0);
                assert(reads_range(was, *self, made, column@, args@, ignores, self.aggregating->0@.last().formal(), depth as nat)) by {
                    assert(is_range_of(made, column@, ignores, widest->0));
                }
            }
        }
        made
    }

    /// `window.median` answers with one of the two middle values.
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
            depth < NEST,
        ensures
            !makes_two(*old(self), "window.median"@, args@) ==> reads_alone(
                r,
                column@,
                "window.median"@,
                ignores,
            ),
            makes_two(*old(self), "window.median"@, args@) ==> {
                &&& final(self).aggregating matches Some(all)
                &&& all@.drop_last() == old(self).aggregating->0@
                &&& all@.len() > 0
                &&& final(self).profile.says().language == "yaral"@ ==> reads_median(
                    *old(self),
                    *final(self),
                    r,
                    column@,
                    args@,
                    ignores,
                    all@.last().formal(),
                    depth as nat,
                )
            },
        decreases of_call, 2nat, 3nat,
    )]
    fn median_read(
        &mut self,
        args: &[(Option<&str>, &Part)],
        column: &str,
        ignores: bool,
        place: ByteSpan,
        depth: u32,
    ) -> Term {
        proof! { lemma_read_names(); }
        proof_decl! { let ghost was = *self; }
        let field = Term::field(column, None);
        proof_decl! { let ghost bare = field; }
        let made = field.at(place, self.session.via());
        proof_decl! { let ghost first = made; }
        proof_with! { Ghost(of_call) }
        let Some(upper) = self.upper_median(args, place, depth) else {
            let made = self.read_number(made, true, ignores, place);
            proof! { lemma_alone_read(bare, first, made, column@, true, ignores); }
            return made;
        };
        let one = self.profile.unknown("median_pick");
        proof_decl! { let ghost (why, low, high) = (one, made, upper); }
        let either = Term::open(&one, made, upper);
        proof_decl! { let ghost open = either; }
        let made = either.at(place, self.session.via());
        proof_decl! { let ghost shown = made; }
        let made = self.read_number(made, true, ignores, place);
        proof! {
            if makes_two(was, "window.median"@, args@) && self.profile.says().language == "yaral"@ {
                lemma_median_read(bare, low, high, open, why, shown, made, column@, ignores);
                assert(reads_median(was, *self, made, column@, args@, ignores, self.aggregating->0@.last().formal(), depth as nat)) by {
                    assert(is_median_of(made, column@, ignores, high));
                }
            }
        }
        made
    }

    /// A column as a function reads it ([`read_as`]).
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, made, s, v)]
                worth(w, made, s, v) && plainly(made.formal()) && !(v is List) ==> worth(
                    w,
                    r,
                    s,
                    read_as(float, ignores, v),
                ),
            plainly(made.formal()) ==> plainly(r.formal()),
    )]
    fn read_number(&self, made: Term, float: bool, ignores: bool, place: ByteSpan) -> Term {
        proof_decl! { let ghost given = made; }
        let made = if float {
            let number = crate::cast::number(made);
            proof_decl! { let ghost cast = number; }
            let placed = number.at(place, self.session.via());
            proof! {
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, given, s, v)]
                    worth(w, given, s, v) implies worth(w, placed, s, as_kind(v, Kind_::Real, None)) by {
                    lemma_placed_worth(w, placed, cast, s, as_kind(v, Kind_::Real, None));
                }
            }
            placed
        } else {
            made
        };
        if !ignores {
            return made;
        }
        proof_decl! { let ghost read = made; }
        // What is left of a group of zeros alone is zero.
        let value = if float {
            Constant::Real(0.0)
        } else {
            Constant::Int(0)
        };
        proof_decl! { let ghost nought = value; }
        let constant = Term::constant(value);
        proof_decl! { let ghost length = constant; }
        let zero = constant.at(place, self.session.via());
        let of = vec![made, zero];
        proof_decl! { let ghost both = of@; }
        let either = Term::call("coalesce", of);
        proof_decl! { let ghost first = either; }
        let r = either.at(place, self.session.via());
        proof! {
            assert(both =~= seq![read, zero]);
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, given, s, v)]
                worth(w, given, s, v) && plainly(given.formal()) && !(v is List) implies worth(
                    w,
                    r,
                    s,
                    read_as(float, ignores, v),
                ) by {
                let x = if float {
                    as_kind(v, Kind_::Real, None)
                } else {
                    v
                };
                let y = nought_of(float);
                assert(value_in(nought) == Some(y));
                lemma_constant_worth(w, nought, length, s);
                lemma_placed_worth(w, zero, length, s, y);
                if float {
                    lemma_number_plain(v);
                }
                lemma_coalesce_two(w, first, both, s, x, y);
                lemma_placed_worth(w, r, first, s, read_as(float, ignores, v));
            }
        }
        r
    }

    /// `window.avg(x, true)` and `window.median(x, true)` skip zeros.
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
        ensures
            r is Some == skips_zeros(name@, args@),
            final(self).aggregating == old(self).aggregating,
            args@.len() == 1 ==> r is None && *final(self) == *old(self),
        decreases of_call, 2nat, 0nat,
    )]
    fn ignoring_zeros(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        place: ByteSpan,
    ) -> Option<Predicate> {
        let takes = name == "window.avg" || name == "window.median" || name == "window.range";
        if !takes || args.len() != 2 || !matches!(args[1].1.is, Kind::Bool(true)) {
            return None;
        }
        let held = self.aggregating.take();
        let of = self.value(args[0].1, Ctx::Above, NEST - 8);
        self.aggregating = held;
        let zero = Term::constant(Constant::Int(0)).at(place, &[]);
        Some(
            Predicate::test(of, crate::form::Op::Eq(None), vec![zero], Truth::False)
                .negated()
                .at(place, &[]),
        )
    }

    /// What a line of `outcome` that aggregates is: the aggregates of the group, and what the
    /// line reads of them after it. A line that is one aggregate alone is that aggregate,
    /// under the name of the line, and reads nothing more, but for `earliest` and `latest`.
    #[verus_spec(r =>
        ensures
            value.is matches Kind::Call(call) ==> reads_one(call, 1) && has_function(*old(self), call.name@) && proved_in(*old(self)) ==> {
                &&& r.1 is None
                &&& r.0@.len() == 1
                &&& is_total_but(
                    *old(self),
                    *final(self),
                    r.0@[0],
                    call.name@,
                    name@,
                    values_of(call.args@)[0],
                    1,
                    reads_every(*old(self), values_of(call.args@)[0]),
                )
            },
            !is_bare(*value) && covered(*value, 0) ==> (r.1 matches Some(term) && gives_value(
                *old(self),
                *final(self),
                term,
                *value,
                Ctx::Grouped,
                0,
            )),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus knows no contract of `unwrap_or_default` for a list"
        )
    )]
    pub(super) fn total_line(
        &mut self,
        value: &Part,
        name: &str,
    ) -> (Vec<Aggregate>, Option<Term>) {
        proof_decl! { let ghost (was, said) = (*self, *value); }
        self.aggregating = Some(Vec::new());
        proof_decl! { let ghost start = *self; }
        let mut bare = false;
        let term = match &value.is {
            Kind::Call(call) if aggregates(call.name.as_str()) => {
                // What is read of these two is not their column as it is.
                let called = call.name.as_str();
                bare = !(called == "earliest" || called == "latest");
                proof! { lemma_names(); }
                if self.is_function(call) {
                    self.aggregate(value, call.name.as_str(), call, 0)
                } else {
                    self.value(value, Ctx::Grouped, 0)
                }
            }
            _ => self.value(value, Ctx::Grouped, 0),
        };
        proof_decl! { let ghost mid = *self; }
        let mut made = match self.aggregating.take() {
            Some(made) => made,
            None => Vec::new(),
        };
        proof! {
            if !is_bare(said) && covered(said, 0) && proved_in(was) {
                lemma_value_aside(was, start, mid, *self, term, said);
            }
        }
        if !bare || made.len() != 1 {
            return (made, Some(term));
        }
        let one = made.swap_remove(0);
        proof_decl! { let ghost first = one; }
        let renamed = one.with("name", name);
        proof! {
            if let Kind::Call(call) = said.is {
                if reads_one(call, 1) && has_function(was, call.name@) && proved_in(was) {
                    let of = values_of(call.args@)[0];
                    lemma_every_grows(was, start, of);
                    let whole = reads_every(was, of);
                    let column = choose|column: Text| #[trigger] is_total_but(start, mid, first, call.name@, column, of, 1, whole);
                    lemma_total_named(was, start, mid, *self, first, renamed, call.name@, column, name@, of, whole);
                }
            }
        }
        (vec![renamed], None)
    }

    /// Whether an expression calls a function of many rows.
    #[verus_spec(r =>
        ensures
            is_bare(*expr) ==> r,
            r == totals_somewhere(*expr),
    )]
    pub(super) fn aggregates_in(expr: &Part) -> bool {
        proof! {
            lemma_preorder(*expr);
            assert(preorder(*expr)[0] == *expr);
        }
        match &expr.is {
            Kind::Call(call) if aggregates(call.name.as_str()) => true,
            _ => Self::aggregates_among(expr),
        }
    }

    /// Whether one is called anywhere in an expression.
    #[verus_spec(r =>
        ensures
            r == totals_somewhere(*expr),
    )]
    fn aggregates_among(expr: &Part) -> bool {
        let mut parts = Vec::new();
        parts_of(expr, &mut parts);
        let mut n = 0;
        proof! { assert(pointed(parts@) =~= preorder(*expr)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                pointed(parts@) == preorder(*expr),
                forall|k: int| 0 <= k < n ==> !is_bare(#[trigger] preorder(*expr)[k]),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            proof! { assert(pointed(parts@)[n as int] == *parts@[n as int]); }
            match &parts[n].is {
                Kind::Call(call) if aggregates(call.name.as_str()) => {
                    proof! { assert(is_bare(preorder(*expr)[n as int])); }
                    return true;
                }
                _ => {}
            }
            n += 1;
        }
        false
    }

    /// Whether a call is one that [`Self::aggregate`] is asked of.
    #[verus_spec(r =>
        ensures
            reads_one(*call, 1) && has_function(*self, call.name@) ==> r,
    )]
    fn is_function(&self, call: &Call) -> bool {
        call.args.len() <= ARGUMENTS
            && !names_arguments(call)
            && self.profile.row("function", call.name.as_str()).is_some()
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The second aggregate of a function, of the rows that its first one reads: `made` with,
    /// as its condition, that the value is no zero to be skipped and that the row is none left
    /// out for an absent event, the two of which there are ([`is_second`]).
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
        ensures
            final(self).aggregating == old(self).aggregating,
            is_second(*final(self), name@, args@, made.formal(), r.formal()),
        decreases of_call, 2nat, 1nat,
    )]
    fn second_only(
        &mut self,
        name: &str,
        args: &[(Option<&str>, &Part)],
        made: Aggregate,
        place: ByteSpan,
    ) -> Aggregate {
        proof_decl! { let ghost base = made.formal(); }
        proof_with! { Ghost(of_call) }
        let zeros = self.ignoring_zeros(name, args, place);
        let there = self.without_absent(name, args, &made, place);
        proof_decl! { let ghost (skip, left) = (zeros, there); }
        let r = match (zeros, there) {
            (Some(zeros), Some(there)) => {
                let of = vec![zeros, there];
                proof! { assert(of@ =~= seq![skip->0, left->0]); }
                let both = Predicate::all(of);
                proof_decl! { let ghost bare = both; }
                let both = both.at(place, &[]);
                proof_decl! { let ghost placed = both; }
                let r = made.only(both);
                proof! {
                    lemma_both(placed, bare, skip->0, left->0);
                    assert(is_only(r.formal(), base, skip, left)) by {
                        assert(are_both(placed, skip->0, left->0));
                    }
                }
                r
            }
            (Some(one), None) | (None, Some(one)) => made.only(one),
            (None, None) => made,
        };
        proof! {
            assert(is_second(*self, name@, args@, base, r.formal())) by {
                assert(is_of_two(*self, name@, args@, base, r.formal(), skip, left));
            }
        }
        r
    }

    /// The greatest value, beside the least one: one aggregate more, the last, under a column
    /// of its own, of the greatest of the first argument over the rows that the first one
    /// reads. Nothing only without an argument or outside an aggregation.
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
            depth < NEST,
        ensures
            args@.len() == 0 ==> r is None && *final(self) == *old(self),
            args@.len() > 0 ==> r is Some == (old(self).aggregating is Some),
            r matches Some(t) ==> plainly(t.formal()),
            args@.len() > 0 && old(self).aggregating is Some ==> {
                &&& final(self).aggregating matches Some(all)
                &&& all@.len() == old(self).aggregating->0@.len() + 1
                &&& all@.take(old(self).aggregating->0@.len() as int) == old(self).aggregating->0@
                &&& r matches Some(term)
                &&& adds_greatest(*old(self), *final(self), args@, term, all@.last().formal(), depth as nat)
            },
        decreases of_call, 2nat, 2nat,
    )]
    fn greatest(
        &mut self,
        args: &[(Option<&str>, &Part)],
        place: ByteSpan,
        depth: u32,
    ) -> Option<Term> {
        proof_decl! { let ghost was = *self; }
        if args.is_empty() {
            return None;
        }
        let of = args[0].1;
        let held = self.aggregating.take();
        proof_decl! { let ghost taken = *self; }
        let of = self.value(of, Ctx::Above, depth + 1);
        proof_decl! { let ghost (read, mid) = (of, *self); }
        self.aggregating = held;
        let column = self.own_column();
        self.made = self.made.saturating_add(1);
        let agg = Agg::Max(of);
        proof_decl! { let ghost given = agg; }
        let bare = Aggregate::new(&column, agg);
        let aggregate = bare.at(place, self.session.via());
        proof_decl! { let ghost base = aggregate.formal(); }
        proof_with! { Ghost(of_call) }
        let aggregate = self.second_only("window.range", args, aggregate, place);
        proof_decl! { let ghost (last, had, two) = (aggregate, self.aggregating, *self); }
        self.aggregating.as_mut()?.push(aggregate);
        let term = Term::field(&column, None);
        proof_decl! { let ghost field = term; }
        let r = term.at(place, self.session.via());
        proof! {
            assert(had == was.aggregating);
            let all = self.aggregating->0@;
            assert(all == had->0@.push(last));
            assert(all.take(had->0@.len() as int) =~= had->0@);
            lemma_column_read(r, field, column@);
            lemma_second_aside(two, *self, "window.range"@, args@, base, last.formal());
            lemma_beside(*self, "window.range"@, args@, column@, given, base, last.formal());
            lemma_read_from(was, taken, mid, read, *args@[0].1, depth as nat + 1);
            assert(reads_column(r, column@) && is_read(was, read, *args@[0].1, depth as nat + 1));
            assert(adds_greatest(was, *self, args@, r, last.formal(), depth as nat));
        }
        Some(r)
    }

    /// The other of the two middle values: the first past the half, by nearest rank, in one
    /// aggregate more, the last, under a column of its own, over the rows that the first one
    /// reads. Nothing only without an argument or outside an aggregation.
    #[verus_spec(r =>
        with
            Ghost(of_call): Ghost<Part>,
        requires
            args_under(args@, of_call),
            depth < NEST,
        ensures
            args@.len() == 0 ==> r is None && *final(self) == *old(self),
            args@.len() > 0 ==> r is Some == (old(self).aggregating is Some),
            r matches Some(t) ==> plainly(t.formal()),
            args@.len() > 0 && old(self).aggregating is Some ==> {
                &&& final(self).aggregating matches Some(all)
                &&& all@.len() == old(self).aggregating->0@.len() + 1
                &&& all@.take(old(self).aggregating->0@.len() as int) == old(self).aggregating->0@
                &&& r matches Some(term)
                &&& adds_upper_median(*old(self), *final(self), args@, term, all@.last().formal(), depth as nat)
            },
        decreases of_call, 2nat, 2nat,
    )]
    fn upper_median(
        &mut self,
        args: &[(Option<&str>, &Part)],
        place: ByteSpan,
        depth: u32,
    ) -> Option<Term> {
        proof_decl! { let ghost was = *self; }
        if args.is_empty() {
            return None;
        }
        let of = args[0].1;
        let held = self.aggregating.take();
        proof_decl! { let ghost taken = *self; }
        let of = self.value(of, Ctx::Above, depth + 1);
        proof_decl! { let ghost (read, mid) = (of, *self); }
        self.aggregating = held;
        let past_half = Json {
            at: 0,
            kind: opentide_mir::Kind::Real(PAST_HALF),
        };
        let column = self.own_column();
        self.made = self.made.saturating_add(1);
        let by = Choice::of(Method::Nearest);
        proof_decl! { let ghost (half, method) = (past_half, by); }
        let agg = Agg::Percentile(of, past_half, by);
        proof_decl! { let ghost given = agg; }
        let bare = Aggregate::new(&column, agg);
        let aggregate = bare.at(place, self.session.via());
        proof_decl! { let ghost base = aggregate.formal(); }
        proof_with! { Ghost(of_call) }
        let aggregate = self.second_only("window.median", args, aggregate, place);
        proof_decl! { let ghost (last, had, two) = (aggregate, self.aggregating, *self); }
        self.aggregating.as_mut()?.push(aggregate);
        let term = Term::field(&column, None);
        proof_decl! { let ghost field = term; }
        let r = term.at(place, self.session.via());
        proof! {
            assert(had == was.aggregating);
            let all = self.aggregating->0@;
            assert(all == had->0@.push(last));
            assert(all.take(had->0@.len() as int) =~= had->0@);
            lemma_column_read(r, field, column@);
            lemma_second_aside(two, *self, "window.median"@, args@, base, last.formal());
            lemma_beside(*self, "window.median"@, args@, column@, given, base, last.formal());
            lemma_read_from(was, taken, mid, read, *args@[0].1, depth as nat + 1);
            assert(is_past_half(given, read, half, method));
            assert(reads_column(r, column@) && is_read(was, read, *args@[0].1, depth as nat + 1));
            assert(adds_upper_median(was, *self, args@, r, last.formal(), depth as nat));
        }
        Some(r)
    }
}

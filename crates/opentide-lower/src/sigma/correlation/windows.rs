//! The numbers beside each row: aggregates over the time frame that ends at it, and over the one of
//! a grid that it lies in.
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Correlation;
use opentide_sigma::rule::{Scalar, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{Rules, fields_of, percent};
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::says::{gives_numbers, readings, value_column};
use super::{FIRST, LAST, Not, RULE, Read, Rows, Whole, by, counted, missing_key};
#[cfg(verus_keep_ghost)]
use super::{is_whole, names_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Choice, Frame, Keys, Order, Plan, Predicate, Term, Value as _, Why, int, list,
    object, text,
};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::words::{Edges, Method};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::duration_text;
#[cfg(verus_keep_ghost)]
pub(super) use rows::lemma_kinds;
#[cfg(verus_keep_ghost)]
use rows::{Says, distinct_plan, drafts_are, plan_of, says_reading};

#[cfg(verus_keep_ghost)]
pub(super) mod drafted;
#[cfg(verus_keep_ghost)]
pub(super) mod frames;
#[cfg(verus_keep_ghost)]
pub(super) mod rows;
#[cfg(verus_keep_ghost)]
pub(super) mod totals;

/// The time of the first event in the time frame of a grid.
#[verus_verify]
const FIRST_FIXED: &str = "sigma::first::fixed";

verus! {

/// Whether a type counts something, and the correlation has what that needs besides its condition.
pub(super) open spec fn can_count(of: Correlation, nested: bool) -> bool {
    let kind = of.kind->0.text@;
    let fields = fields_of(of).len();
    if kind == "temporal"@ {
        true
    } else if kind == "event_count"@ {
        !nested
    } else if kind == "value_count"@ {
        fields > 0
    } else {
        &&& fields == 1
        &&& kind == "value_sum"@ || kind == "value_avg"@ || kind == "value_median"@ || (kind
            == "value_percentile"@ && percent(of) is Some)
        &&& !nested
    }
}

} // verus!

impl Whole<'_> {
    /// The rows of all rules with the numbers that the condition compares.
    #[verus_spec(r =>
        ensures
            r matches Ok(rows) ==> forall|rules: Rules| #[trigger]
                is_whole(*self, rules) ==> rows.counts@.len() == readings(*self.of),
            r matches Ok(rows) ==> forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(rows.plan.formal(), p)
                    ==> exists|q: means::Plan| #[trigger] says_plan(input.formal(), q)
                        && gives_numbers(rules, *self.of, self.inner, q, p, names_of(rows.counts@)),
            forall|rules: Rules| #[trigger] is_whole(*self, rules)
                ==> (r is Ok <==> can_count(*self.of, self.nested)),
    )]
    pub(super) fn numbers(&self, input: Plan) -> Read<Rows> {
        let fields = self.fields();
        proof! { rows::lemma_kinds(); }
        let counts = if self.kind == "temporal" {
            let of = Term::field(RULE, None);
            proof! { rows::lemma_field_reads(of.formal(), "sigma::rule"@); }
            single(Agg::Distinct(of))
        } else if self.kind == "temporal_ordered" {
            return Err(Not("temporal_ordered", Why::Unsupported));
        } else if self.kind == "event_count" {
            if self.nested {
                return Err(Not("event_count", Why::Unsupported));
            }
            let of = Term::field("$id", None);
            proof! { rows::lemma_field_reads(of.formal(), "$id"@); }
            single(Agg::Distinct(of))
        } else if self.kind == "value_count" {
            distinct(fields)?
        } else if self.kind == "value_sum"
            || self.kind == "value_avg"
            || self.kind == "value_percentile"
            || self.kind == "value_median"
        {
            // Nobody says how many rows a correlation is, so not what their values add up to.
            if self.nested {
                return Err(Not(
                    if self.kind == "value_sum" {
                        "value_sum"
                    } else if self.kind == "value_avg" {
                        "value_avg"
                    } else if self.kind == "value_median" {
                        "value_median"
                    } else {
                        "value_percentile"
                    },
                    Why::Unsupported,
                ));
            }
            self.number(fields)?
        } else {
            return Err(Not("correlation.type", Why::Unsupported));
        };
        Ok(self.windows(input, counts))
    }

    /// One aggregate of a field's numbers.
    #[verus_spec(r =>
        requires
            self.kind@ == "value_sum"@ || self.kind@ == "value_avg"@ || self.kind@
                == "value_percentile"@ || self.kind@ == "value_median"@,
        ensures
            r is Ok <==> fields@.len() == 1 && (self.kind@ == "value_percentile"@ ==> percent(
                *self.of,
            ) is Some),
            r matches Ok(counts) ==> counts@.len() == 1,
            r matches Ok(counts) ==> forall|of: Correlation|
                of == *self.of && of.kind->0.text@ == self.kind@ && fields@ == fields_of(of)
                    ==> #[trigger] drafts_are(counts@, plan_of(of)),
    )]
    fn number(&self, fields: &[Word]) -> Read<Vec<Vec<Agg>>> {
        if fields.len() != 1 {
            return Err(Not("correlation.condition.field", Why::Unresolved));
        }
        let of = column_of(&fields[0]);
        proof! { rows::lemma_kinds(); }
        let agg = if self.kind == "value_sum" {
            Agg::Sum(of)
        } else if self.kind == "value_avg" {
            Agg::Avg(of)
        } else if self.kind == "value_median" {
            percentile(of, 50)
        } else {
            let given = match &self.of.condition {
                Some(c) => c.percentile.as_ref(),
                None => None,
            };
            match given {
                Some(value) => match &value.of {
                    Scalar::Int(p) if *p >= 0 && *p <= 100 => percentile(of, *p),
                    _ => return Err(Not("value_percentile", Why::Unresolved)),
                },
                None => return Err(Not("value_percentile", Why::Unresolved)),
            }
        };
        let r = single(agg);
        proof! {
            assert forall|of: Correlation|
                of == *self.of && of.kind->0.text@ == self.kind@ && fields@ == fields_of(of)
                implies #[trigger] drafts_are(r@, plan_of(of)) by {
                rows::lemma_one_draft(r@, plan_of(of));
            }
        }
        Ok(r)
    }

    /// When a row happened.
    #[verus_spec(r =>
        ensures
            says_reading(
                r.formal(),
                Says::Column(if self.nested { "sigma::time"@ } else { "$time"@ }),
            ),
    )]
    fn when(&self) -> Term {
        let of = Term::field(self.time_column(), None);
        proof! {
            rows::lemma_field_reads(
                of.formal(),
                if self.nested { "sigma::time"@ } else { "$time"@ },
            );
        }
        of
    }

    /// The aggregates over the time frame that ends at each event, and over the one of a grid that
    /// it lies in.
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    #[verus_spec(r =>
        ensures
            r.counts@.len() == counts@.len(),
            forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(r.plan.formal(), p)
                    && can_count(*self.of, self.nested) && drafts_are(counts@, plan_of(*self.of))
                    ==> exists|q: means::Plan| #[trigger] says_plan(input.formal(), q)
                        && gives_numbers(rules, *self.of, self.inner, q, p, names_of(r.counts@)),
    )]
    fn windows(&self, input: Plan, counts: Vec<Vec<Agg>>) -> Rows {
        proof_decl! {
            let ghost given = counts@;
            let ghost source = input.formal();
            let ghost length = self.within.0 as int;
        }
        let (names, mut aggs) = named(counts);
        let mut fixed = on_grid(&aggs);
        proof_decl! {
            let ghost made = rows::formals(aggs@);
            let ghost renamed = rows::formals(fixed@);
            let ghost mut least1 = Agg::Rows;
            let ghost mut least2 = Agg::Rows;
        }
        proof! {
            assert forall|n: int| 0 <= n < made.len() implies crate::made::put_in(
                made[n],
                "name"@,
                formal::Json::Str(rows::fixed_name(n + 1)),
                #[trigger] renamed[n],
            ) by {
                assert(renamed[n] == fixed@[n].formal());
            }
        }
        if self.inner {
            let one = Agg::Min(self.when());
            let two = Agg::Min(self.when());
            proof! {
                least1 = one;
                least2 = two;
            }
            aggs.push(Aggregate::new(FIRST, one));
            fixed.push(Aggregate::new(FIRST_FIXED, two));
        }
        proof_decl! {
            let ghost aggs1 = rows::formals(aggs@);
            let ghost aggs2 = rows::formals(fixed@);
            let ghost (list1, list2) = (aggs@, fixed@);
        }
        proof! {
            assert forall|n: int| 0 <= n < made.len() implies #[trigger] aggs1[n] == made[n] by {}
            assert forall|n: int| 0 <= n < made.len() implies crate::made::put_in(
                made[n],
                "name"@,
                formal::Json::Str(rows::fixed_name(n + 1)),
                #[trigger] aggs2[n],
            ) by {
                assert(aggs2[n] == renamed[n]);
            }
        }
        let mut from = "-".to_owned();
        from.push_str(&self.within.text());
        let start = text(&from);
        let stop = text("0s");
        proof_decl! { let ghost (a, b) = (start, stop); }
        let both_ends = vec![start, stop];
        proof! { assert(both_ends@ =~= seq![a, b]); }
        let reaching = list(both_ends);
        let time = self.when();
        let edge = Choice::open(&unknown("edge"), Edges::Closed, Edges::LeftOpen);
        proof_decl! { let ghost (when_j, edge_j) = (time.formal(), edge.formal()); }
        let of = time.json();
        let kept = edge.json();
        proof_decl! { let ghost (c, d, e) = (reaching, of, kept); }
        let members = vec![("span", reaching), ("of", of), ("edges", kept)];
        proof! { assert(members@ =~= seq![("span", c), ("of", d), ("edges", e)]); }
        let edges = object(members);
        proof_decl! { let ghost edges_j = edges.formal(); }
        proof! {
            let dt = duration_text(length);
            reveal_strlit("-");
            assert(from@ == "-"@ + dt);
            assert(edges_j->Object_0 =~= drafted::edges_json(dt, when_j, edge_j)->Object_0) by {
                assert(c.formal()->List_0 =~= seq![
                    formal::Json::Str("-"@ + dt),
                    formal::Json::Str("0s"@),
                ]);
            }
            assert(drafted::is_edge(edge_j));
        }
        let keys = self.keys();
        let by_keys = key_terms(&keys);
        let mut binned = key_terms(&keys);
        proof_decl! {
            let ghost keys_j = by_keys@.map_values(|t: Term| t.formal());
            let ghost again_j = binned@.map_values(|t: Term| t.formal());
            let ghost (first_keys, then_keys) = (by_keys@, binned@);
        }
        let of_bin = self.when();
        proof_decl! { let ghost binned_j = of_bin.formal(); }
        let length_json = self.within.json();
        proof_decl! { let ghost w_json = length_json; }
        let width = vec![("width", length_json)];
        proof! { assert(width@ =~= seq![("width", w_json)]); }
        let argument = vec![of_bin];
        proof_decl! { let ghost arguments = argument@; }
        let bin = Term::call_with("bin", argument, width);
        proof_decl! { let ghost bin_j = bin.formal(); }
        proof! {
            assert(arguments.map_values(|t: Term| t.formal()) =~= seq![binned_j]);
            let drafted_bin = drafted::bin_json(binned_j, duration_text(length));
            assert(bin_j->Object_0 =~= drafted_bin->Object_0);
        }
        binned.push(bin);
        proof! {
            assert(binned@.map_values(|t: Term| t.formal()) =~= again_j.push(bin_j));
        }
        let missing = missing_key();
        let missed = missing_key();
        let order = Order(Vec::new());
        let again = Order(Vec::new());
        proof_decl! {
            let ghost (missing_j, missed_j) = (missing.formal(), missed.formal());
            let ghost unordered = order;
        }
        proof! {
            assert(again.formal()->List_0 =~= order.formal()->List_0);
        }
        let first_window = input.window(Keys::by(by_keys, missing), order, Frame::All, aggs);
        proof_decl! { let ghost w1 = first_window.formal(); }
        let sliding = first_window.with("frame", edges);
        proof_decl! { let ghost sliding_j = sliding.formal(); }
        let both = sliding.window(Keys::by(binned, missed), again, Frame::All, fixed);
        proof_decl! { let ghost grid_j = both.formal(); }
        proof! {
            let beside = if keys@.len() == 0 {
                None
            } else {
                Some(missing_j)
            };
            assert(crate::made::each(list1)->List_0 =~= aggs1);
            assert(crate::made::each(list2)->List_0 =~= aggs2);
            assert(crate::made::each(first_keys)->List_0 =~= keys_j);
            drafted::lemma_window_has(
                w1,
                source,
                keys_j,
                beside,
                unordered.formal(),
                Frame::All.formal(),
                aggs1,
            );
            drafted::lemma_framed(
                w1,
                sliding_j,
                source,
                keys_j,
                beside,
                unordered.formal(),
                Frame::All.formal(),
                aggs1,
                edges_j,
            );
            assert(crate::made::each(then_keys.push(bin))->List_0 =~= again_j.push(bin_j));
            drafted::lemma_window_has(
                grid_j,
                sliding_j,
                again_j.push(bin_j),
                Some(missed_j),
                unordered.formal(),
                Frame::All.formal(),
                aggs2,
            );
        }
        proof_decl! {
            let ghost mut first_j = formal::Json::Null;
            let ghost mut fixed_j = formal::Json::Null;
            let ghost mut chosen_j = formal::Json::Null;
            let ghost mut last_j = formal::Json::Null;
        }
        let plan = if self.inner {
            // The first of those that were counted, in the time frame that the product has.
            let sliding = Term::field(FIRST, None);
            let gridded = Term::field(FIRST_FIXED, None);
            proof! {
                first_j = sliding.formal();
                fixed_j = gridded.formal();
            }
            let first = Term::open(&unknown("time_frame"), sliding, gridded);
            let last = self.when();
            proof! {
                chosen_j = first.formal();
                last_j = last.formal();
            }
            let set = vec![(FIRST.to_owned(), first), (LAST.to_owned(), last)];
            proof! {
                assert(crate::made::each_pair(set@)->List_0 =~= seq![
                    formal::Json::List(seq![formal::Json::Str("sigma::first"@), chosen_j]),
                    formal::Json::List(seq![formal::Json::Str("sigma::last"@), last_j]),
                ]);
            }
            both.map(set)
        } else {
            both
        };
        proof_decl! {
            let ghost drafts = drafted::Drafts {
                input: source,
                sliding: sliding_j,
                grid: grid_j,
                plan: plan.formal(),
                keys: keys_j,
                again: again_j,
                missing: missing_j,
                missed: missed_j,
                order: unordered,
                time: when_j,
                edges: edge_j,
                bin: bin_j,
                binned: binned_j,
                made,
                aggs1,
                aggs2,
                first: first_j,
                fixed: fixed_j,
                chosen: chosen_j,
                last: last_j,
                least1,
                least2,
            };
        }
        let rows = Rows {
            plan,
            counts: names,
        };
        proof! {
            assert(drafted::windows_drafted(drafts, keys@, self.nested, length));
            assert(drafted::aggs_drafted(drafts, given, self.inner, self.nested));
            assert(drafted::map_drafted(drafts, self.inner, self.nested));
            assert forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(rows.plan.formal(), p)
                    && can_count(*self.of, self.nested) && drafts_are(given, plan_of(*self.of))
                implies exists|q: means::Plan| #[trigger] says_plan(source, q) && gives_numbers(
                    rules,
                    *self.of,
                    self.inner,
                    q,
                    p,
                    names_of(rows.counts@),
                ) by {
                let of = *self.of;
                assert(super::super::correlated::span(of) == Some(length));
                assert(0 < length <= i64::MAX) by {
                    drafted::lemma_span(of);
                }
                drafted::lemma_plan(
                    rules,
                    *self.of,
                    self.inner,
                    self.nested,
                    keys@,
                    length,
                    given,
                    names_of(rows.counts@),
                    drafts,
                    p,
                );
            }
        }
        rows
    }
}

/// One reading of one aggregate.
#[verus_spec(r =>
    ensures
        r@.len() == 1,
        r@[0]@ == seq![agg],
)]
fn single(agg: Agg) -> Vec<Vec<Agg>> {
    let one = vec![agg];
    proof! { assert(one@ =~= seq![agg]); }
    vec![one]
}

/// The column of a field's counted values.
#[verus_spec(r =>
    ensures
        says_reading(r.formal(), Says::Column(value_column(field.text@))),
        forall|x: means::Term| #[trigger] crate::made::says_term(r.formal(), x) ==> x
            == means::Term::Field(value_column(field.text@), None),
)]
fn column_of(field: &Word) -> Term {
    let of = Term::field(&counted(&field.text), None);
    proof! { rows::lemma_field_reads(of.formal(), value_column(field.text@)); }
    of
}

/// The value below which so many in a hundred lie.
#[verus_spec(r =>
    ensures
        rows::is_percentile(r, of, p as int),
)]
fn percentile(of: Term, p: i64) -> Agg {
    let why = unknown("percentile");
    let method = Choice::open(&why, Method::Nearest, Method::Linear);
    proof_decl! { let ghost given = why; }
    let r = Agg::Percentile(of, int(p), method);
    proof! { assert(given.name() == "sigma:"@ + "percentile"@); }
    r
}

/// A count of different values, and for several fields each way to read that.
#[verus_spec(r =>
    ensures
        r is Ok <==> fields@.len() > 0,
        r matches Ok(counts) ==> counts@.len() == (if fields@.len() > 1 { 3int } else { 1int }),
        r matches Ok(counts) ==> drafts_are(counts@, distinct_plan(fields@)),
)]
fn distinct(fields: &[Word]) -> Read<Vec<Vec<Agg>>> {
    if fields.is_empty() {
        return Err(Not("correlation.condition.field", Why::Unresolved));
    }
    if fields.len() == 1 {
        let r = single(Agg::Distinct(column_of(&fields[0])));
        proof! { rows::lemma_one_draft(r@, distinct_plan(fields@)); }
        return Ok(r);
    }
    let mut each: Vec<Agg> = Vec::with_capacity(fields.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            each@.len() == i,
            forall|k: int| 0 <= k < i ==> rows::drafts(
                #[trigger] each@[k],
                distinct_plan(fields@)[2][k],
            ),
            fields@.len() > 1,
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        each.push(Agg::Distinct(column_of(&fields[i])));
        i += 1;
    }
    let whole = single(Agg::Distinct(all_there(fields)));
    let marked = single(Agg::Distinct(all_marked(fields)));
    let mut r = whole;
    let mut marked = marked;
    r.append(&mut marked);
    r.push(each);
    proof! { rows::lemma_three_drafts(r@, fields@); }
    Ok(r)
}

/// The values of all the fields as one, where each is there.
#[verus_spec(r =>
    ensures
        says_reading(r.formal(), Says::Whole(rows::column_names(fields@))),
)]
fn all_there(fields: &[Word]) -> Term {
    let mut there: Vec<Predicate> = Vec::with_capacity(fields.len());
    let mut values: Vec<Term> = Vec::with_capacity(fields.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            there@.len() == i,
            values@.len() == i,
            forall|k: int| 0 <= k < i ==> rows::is_present(
                (#[trigger] there@[k]).formal(),
                value_column(fields@[k].text@),
            ),
            forall|k: int| 0 <= k < i ==> rows::is_column(
                (#[trigger] values@[k]).formal(),
                value_column(fields@[k].text@),
            ),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        let present = Predicate::present(column_of(&fields[i]));
        proof! {
            assert(rows::is_present(present.formal(), value_column(fields@[i as int].text@)));
        }
        there.push(present);
        values.push(column_of(&fields[i]));
        i += 1;
    }
    proof_decl! { let ghost (tests, columns) = (there@, values@); }
    let all = Predicate::all(there);
    let values = Term::call("list", values);
    proof_decl! { let ghost (when, then) = (all, values); }
    let r = Term::choose(vec![(all, values)], None);
    proof! {
        rows::lemma_whole_reads(r.formal(), when, then, tests, columns, fields@);
    }
    r
}

/// Each field's value with `=` before it, or an empty text for one that is not there.
#[verus_spec(r =>
    ensures
        says_reading(r.formal(), Says::Marked(rows::column_names(fields@))),
)]
fn all_marked(fields: &[Word]) -> Term {
    let mut marked: Vec<Term> = Vec::with_capacity(fields.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            marked@.len() == i,
            forall|k: int| 0 <= k < i ==> rows::is_marked_term(
                (#[trigger] marked@[k]).formal(),
                value_column(fields@[k].text@),
            ),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        let equals = Term::text("=");
        let value = column_of(&fields[i]);
        proof_decl! { let ghost (a, b) = (equals, value); }
        let joined = vec![equals, value];
        proof! { assert(joined@ =~= seq![a, b]); }
        let of = Term::call("concat", joined);
        let nothing = Term::text("");
        proof_decl! { let ghost (c, d) = (of, nothing); }
        let first = vec![of, nothing];
        proof! { assert(first@ =~= seq![c, d]); }
        let one = Term::call("coalesce", first);
        proof! {
            rows::lemma_marked_term(one.formal(), a, b, c, d, value_column(
                fields@[i as int].text@,
            ));
        }
        marked.push(one);
        i += 1;
    }
    proof_decl! { let ghost all = marked@; }
    let r = Term::call("list", marked);
    proof! { rows::lemma_marked_reads(r.formal(), all, fields@); }
    r
}

/// The aggregates with a name each, and the names by reading.
#[verus_spec(r =>
    ensures
        rows::counted_as(counts@, names_of(r.0@), r.1@.map_values(|a: Aggregate| a.formal())),
)]
fn named(counts: Vec<Vec<Agg>>) -> (Vec<Vec<String>>, Vec<Aggregate>) {
    let mut names: Vec<Vec<String>> = Vec::with_capacity(counts.len());
    let mut aggs: Vec<Aggregate> = Vec::new();
    proof_decl! { let ghost given = counts@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            names@.len() == iter.index(),
            rows::all_named(given, names_of(names@), rows::formals(aggs@)),
            rows::made_before(given, rows::formals(aggs@), names@.len() as int),
    ))]
    for reading in counts {
        let mut of: Vec<String> = Vec::with_capacity(reading.len());
        proof_decl! {
            let ghost n = names@.len() as int;
            let ghost these = reading@;
        }
        proof! { rows::lemma_made_later(given, rows::formals(aggs@), n); }
        #[cfg_attr(verus_keep_ghost, verus_spec(more =>
            invariant
                more.seq() == these,
                of@.len() == more.index(),
                n == names@.len(),
                0 <= n < given.len(),
                these == given[n]@,
                rows::all_named(given, names_of(names@), rows::formals(aggs@)),
                rows::made_before(given, rows::formals(aggs@), n + 1),
                rows::named_here(given, n, rows::texts_of(of@), rows::formals(aggs@)),
        ))]
        for agg in reading {
            proof_decl! {
                let ghost k = of@.len() as int;
                let ghost before = (rows::formals(aggs@), rows::texts_of(of@));
            }
            let name = count_name(aggs.len() as u128 + 1);
            let one = Aggregate::new(&name, agg);
            proof_decl! { let ghost made = one.formal(); }
            aggs.push(one);
            of.push(name);
            proof! {
                assert(rows::formals(aggs@) =~= before.0.push(made));
                let next = rows::count_name(before.0.len() + 1int);
                assert(rows::texts_of(of@) =~= before.1.push(next));
                rows::lemma_named_one(given, names_of(names@), n, k, before.1, before.0);
            }
        }
        proof_decl! { let ghost before = names_of(names@); }
        proof_decl! { let ghost these_names = rows::texts_of(of@); }
        names.push(of);
        proof! {
            assert(names_of(names@) =~= before.push(these_names));
            rows::lemma_named_reading(given, before, these_names, rows::formals(aggs@));
        }
    }
    proof! { rows::lemma_named_all(given, names_of(names@), rows::formals(aggs@)); }
    (names, aggs)
}

/// The same aggregates once more, under the names of those of a grid.
#[verus_spec(r =>
    ensures
        r@.len() == aggs@.len(),
        forall|n: int| 0 <= n < aggs@.len() ==> crate::made::put_in(
            aggs@[n].formal(),
            "name"@,
            formal_text(rows::fixed_name(n + 1)),
            (#[trigger] r@[n]).formal(),
        ),
)]
fn on_grid(aggs: &[Aggregate]) -> Vec<Aggregate> {
    let mut all: Vec<Aggregate> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= aggs@.len(),
            all@.len() == n,
            forall|k: int| 0 <= k < n ==> crate::made::put_in(
                aggs@[k].formal(),
                "name"@,
                formal_text(rows::fixed_name(k + 1)),
                (#[trigger] all@[k]).formal(),
            ),
        decreases aggs@.len() - n,
    ))]
    while n < aggs.len() {
        let mut name = count_name(n as u128 + 1);
        name.push_str("::fixed");
        all.push(aggs[n].again().with("name", name.as_str()));
        n += 1;
    }
    all
}

/// The column of the count with this number.
#[verus_spec(r =>
    ensures
        r@ == rows::count_name(n as int),
)]
fn count_name(n: u128) -> String {
    let mut name = "sigma::count::".to_owned();
    push_decimal(&mut name, n);
    name
}

/// Writes a number in decimal digits after a text.
#[verus_spec(
    ensures
        final(to)@ == old(to)@ + rows::decimal(n as nat),
    decreases n,
)]
fn push_decimal(to: &mut String, n: u128) {
    proof_decl! { let ghost before = to@; }
    if n >= 10 {
        push_decimal(to, n / 10);
    }
    to.push((b'0' + (n % 10) as u8) as char);
    proof! { assert(to@ =~= before + rows::decimal(n as nat)); }
}

/// The terms of the keys.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|i: int| 0 <= i < keys@.len() ==> rows::is_column(
            (#[trigger] r@[i]).formal(),
            super::says::by_column(keys@[i].text@),
        ),
)]
fn key_terms(keys: &[&Word]) -> Vec<Term> {
    let mut all: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> rows::is_column(
                (#[trigger] all@[k]).formal(),
                super::says::by_column(keys@[k].text@),
            ),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let of = Term::field(&by(&keys[i].text), None);
        proof! {
            assert(rows::is_column(of.formal(), super::says::by_column(keys@[i as int].text@)));
        }
        all.push(of);
        i += 1;
    }
    all
}

#[cfg(verus_keep_ghost)]
verus! {

/// A text as the definition has it.
pub(super) open spec fn formal_text(of: Seq<char>) -> opentide_semantics::json::Json {
    opentide_semantics::json::Json::Str(of)
}

} // verus!

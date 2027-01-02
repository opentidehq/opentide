//! `top()` of named fields, each group counted, with no `rest`, `sum`, `max` or `error`: its
//! arguments, the columns behind it and its contract. The nodes are `cql::tops`.
//!
//! Every other form goes to `aggregate_rest`, which is not proved yet: a field that holds a
//! number or is named `_count`, and `top()` where a later stage reads the order of the rows.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use crate::esql::value::stored;
use crate::form::{From, Limit};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::top_flows::{lemma_top_flows, top_to};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument, column_of};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
use super::super::super::names::{bare, chars_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    alone, called_reading, gathered, texts, top_read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::aggregate_means;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, once_each};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::{counted, in_any_order};
use super::super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::sorts::lemma_no_count;
use super::super::written::{each_once, given, names_written, text_written};

verus! {

/// The values `top()` keeps unless told (functions-top).
pub const UNLESS_TOLD: u32 = 10;

/// The most that is read here; a larger limit is left to `aggregate_rest`.
pub const MOST: u32 = 1_000_000;

} // verus!

/// The limit of `top()`: "limit" 10 unless told, at least 1.
#[expect(clippy::manual_range_contains, reason = "what Verus reads")]
#[verus_spec(r =>
    ensures
        r matches Some(out) ==> crate::cql::stages::read::aggregates::number_in(
            args_of(*call),
            "limit"@,
            aggregates::top_limit_default(),
            1,
            None,
            None,
        ) == Some(out.1 as nat) && (out.0.formal() == out.1.formal() || exists|who: From| #[trigger]
            crate::made::nodes::by_whom(out.1.formal(), who) == out.0.formal()),
)]
fn top_most_written(call: &Call) -> Option<(Limit<u32>, u32)> {
    proof! {
        reveal_strlit("limit");
        reveal_strlit("max");
    }
    let Some(arg) = given(call, "limit") else {
        let limit = Limit::by(From::Default, UNLESS_TOLD);
        proof! {
            assert(crate::made::nodes::by_whom(UNLESS_TOLD.formal(), From::Default) == limit.formal());
        }
        return Some((limit, UNLESS_TOLD));
    };
    let text = text_written(arg)?;
    let all = chars_of(text.as_str());
    if all.is_empty() {
        return None;
    }
    // The count so far, held at one above the most that is read here.
    let mut n: u32 = 0;
    let mut at = 0;
    proof! { assert(text@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            all@ == text@,
            n <= MOST + 1,
            counted(text@.take(at as int)) matches Some(c) && n == if c <= MOST {
                c
            } else {
                (MOST + 1) as nat
            },
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        let c = all[at];
        proof! {
            assert(text@.take(at + 1).drop_last() =~= text@.take(at as int));
            assert(text@.take(at + 1).last() == c);
        }
        if !('0' <= c && c <= '9') {
            proof! { lemma_no_count(text@, at + 1); }
            return None;
        }
        n = n * 10 + (c as u32 - '0' as u32);
        if n > MOST {
            n = MOST + 1;
        }
        at += 1;
    }
    proof! { assert(text@.take(at as int) =~= text@); }
    if n < 1 || n > MOST {
        return None;
    }
    Some((Limit::stated(n), n))
}

verus! {

/// A parameter that is not among those of the arguments is not given.
proof fn lemma_not_given(args: Seq<(Text, Arg)>, parameters: Seq<Text>, name: Text)
    requires
        of_parameters(args, parameters),
        !parameters.contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        assert(parameters.contains(args[0].0));
        assert(of_parameters(args.skip(1), parameters)) by {
            assert forall|i: int| 0 <= i < args.skip(1).len() implies parameters.contains(
                (#[trigger] args.skip(1)[i]).0,
            ) by {
                assert(args.skip(1)[i] == args[i + 1]);
            }
        }
        lemma_not_given(args.skip(1), parameters, name);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `top()` of named fields that counts. Where the call is not of that form, the flow
    /// is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "top"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: flow::Stage|
                aggregate_means(
                    old(self).query@,
                    old(flow).cols.layout(),
                    *call,
                    old(self).depth as nat,
                    s,
                    final(flow).cols.layout(),
                ) && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
            r ==> final(flow).cols.kept().2,
            !r ==> *final(flow) == *old(flow),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn top_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof! {
            reveal_strlit("field");
            reveal_strlit("limit");
            reveal_strlit("as");
            reveal_strlit("_count");
        }
        // The order of the rows is not kept here.
        if self.ahead {
            return false;
        }
        let parameters = ["field", "as", "limit"];
        if call.stray || !each_once(call, &parameters) {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "as"@, "limit"@]);
        }
        if given(call, "field").is_none() {
            return false;
        }
        let Some(names) = names_written(call, "field") else {
            return false;
        };
        if !self.grouped_texts(&names, &flow.cols, at) {
            return false;
        }
        let name = match given(call, "as") {
            Some(arg) => {
                let Some(text) = text_written(arg) else {
                    return false;
                };
                let name = bare(text.as_str());
                // A name in backticks is left as it is written.
                if name.as_str() != text.as_str() {
                    return false;
                }
                name
            }
            None => "_count".to_owned(),
        };
        if name.is_empty() {
            return false;
        }
        let Some((limit, _most)) = top_most_written(call) else {
            return false;
        };
        let count = self.name("count");
        let estimate = self.name("estimate");
        let groups = self.name("groups");
        let column = stored(name.as_str());
        if count.as_str() == estimate.as_str()
            || count.as_str() == groups.as_str()
            || estimate.as_str() == groups.as_str()
            || column.as_str() == count.as_str()
            || column.as_str() == estimate.as_str()
            || column.as_str() == groups.as_str()
        {
            return false;
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.plans() == old(self).plans(),
                *flow == *old(flow),
                forall|k: int| 0 <= k < next ==> (#[trigger] names@[k])@ != name@
                    && column_of(names@[k]@) != count@ && column_of(names@[k]@) != estimate@
                    && column_of(names@[k]@) != groups@,
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            if names[next].as_str() == name.as_str() {
                return false;
            }
            let field = stored(names[next].as_str());
            if field.as_str() == count.as_str()
                || field.as_str() == estimate.as_str()
                || field.as_str() == groups.as_str()
            {
                return false;
            }
            next += 1;
        }
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost layout = was.cols.layout();
            let ghost fields = texts_of(names@);
            let ghost limited = limit.formal();
        }
        let pairs = self.named_keys(&names, &flow.cols, at);
        proof_decl! { let ghost keyed = pairs@; }
        self.top_counted(
            flow,
            at,
            pairs,
            name.as_str(),
            limit,
            &count,
            &estimate,
            &groups,
        );
        proof_decl! { let ghost node = flow.plan.formal(); }
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        let mut next = 0;
        proof! {
            assert(texts(fields).take(0) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                fields == texts_of(names@),
                cols.layout() == flow::layouts::sets_in(gathered(), texts(fields).take(next as int)),
                cols.kept().0 == Set::<Text>::empty(),
                cols.kept().1.len() == 0,
                cols.layout().elements == Map::<Text, Text>::empty(),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            cols.set(names[next].as_str(), false);
            proof! {
                let to = texts(fields).take(next + 1);
                assert(to.drop_last() =~= texts(fields).take(next as int));
                assert(to.last() == (names@[next as int]@, false));
                reveal_with_fuel(flow::layouts::sets_in, 1);
                assert(cols.kept().0 =~= Set::<Text>::empty());
            }
            next += 1;
        }
        cols.set(name.as_str(), true);
        // No later stage reads the order of the rows, which no column has.
        cols.lose_order();
        proof! {
            assert(texts(fields).take(next as int) =~= texts(fields));
            assert(top_to(fields, name@).drop_last() =~= texts(fields));
            reveal_with_fuel(flow::layouts::sets_in, 1);
            assert(cols.kept().0 =~= Set::<Text>::empty());
        }
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let args = args_of(*call);
            let t = flow.shape(query);
            assert(t.cols == flow::layouts::sets_in(gathered(), top_to(fields, name@)));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(t.by == flow::ways::by_keys(Seq::empty(), false));
            assert forall|g: crate::told::plans::Ground, row: Record| #[trigger] (t.also)(g, row) by {}
            assert(fields.len() == names@.len());
            assert forall|k: int| 0 <= k < fields.len() implies (#[trigger] fields[k]).len() > 0
                && fields[k] != name@ && column_of(fields[k]) != count@ && column_of(fields[k]) != estimate@
                && column_of(fields[k]) != groups@ && fields[k] != aggregates::count_as() by {
                assert(fields[k] == names@[k]@);
            }
            assert(flow::folds_list::own_names(fields.push(name@))) by {
                let all = fields.push(name@);
                assert forall|a: int, b: int| 0 <= a < all.len() && 0 <= b < all.len() && a != b
                    implies all[a] != all[b] by {
                    if a < fields.len() && b < fields.len() {
                        assert(fields.no_duplicates());
                    }
                }
            }
            lemma_plans_vendors(*self);
            assert forall|g: crate::told::plans::Ground| #[trigger] (plans.given)(g) implies
                crate::cql::seen::estimates_counts(g.env) by {
                assert(flow::vendors(g));
            }
            assert(flow::aggregates::top_flows::top_node(
                node,
                was.plan.formal(),
                plans,
                s,
                was.said@,
                fields,
                column_of(name@),
                count@,
                estimate@,
                groups@,
                _most as nat,
            ));
            let read = top_read(args, call.stray);
            let three = seq!["field"@, "as"@, "limit"@];
            reveal_strlit("field");
            reveal_strlit("as");
            reveal_strlit("limit");
            reveal_strlit("rest");
            reveal_strlit("error");
            reveal_strlit("percent");
            reveal_strlit("sum");
            reveal_strlit("max");
            assert("rest"@.len() == 4 && "error"@.len() == 5 && "percent"@.len() == 7 && "sum"@.len() == 3
                && "max"@.len() == 3);
            assert("field"@.len() == 5 && "limit"@.len() == 5 && "as"@.len() == 2);
            assert("field"@[0] == 'f' && "limit"@[0] == 'l' && "error"@[0] == 'e');
            assert(!three.contains("rest"@) && !three.contains("error"@) && !three.contains("percent"@)
                && !three.contains("sum"@) && !three.contains("max"@));
            lemma_not_given(args, three, "rest"@);
            lemma_not_given(args, three, "error"@);
            lemma_not_given(args, three, "percent"@);
            lemma_not_given(args, three, "sum"@);
            lemma_not_given(args, three, "max"@);
            let more = seq!["field"@, "as"@, "error"@, "limit"@, "max"@, "percent"@, "rest"@, "sum"@];
            assert(of_parameters(args, more)) by {
                assert forall|i: int| 0 <= i < args.len() implies more.contains((#[trigger] args[i]).0) by {
                    assert(three.contains(args[i].0));
                    assert(more[0] == "field"@ && more[1] == "as"@ && more[3] == "limit"@);
                }
            }
            assert(argument(args, "field"@) is Some);
            assert(crate::cql::stages::read::aggregates::fields_in(args, "field"@) == Some(fields));
            assert(crate::cql::stages::read::aggregates::result_named(args, aggregates::count_as()) == Some(name@)) by {
                reveal_strlit("_count");
                assert(aggregates::count_as() =~= "_count"@);
            }
            assert(read is Some);
            let reading = read->Some_0;
            assert(reading.columns == top_to(fields, name@));
            lemma_top_flows(
                node,
                was.plan.formal(),
                plans,
                s,
                was.said@,
                t,
                fields,
                name@,
                count@,
                estimate@,
                groups@,
                _most as nat,
                reading,
            );
            let stage = in_any_order(true, alone(reading));
            flow.said@ = flow::behind(was.said@, stage);
            lemma_behind_closed(was.said@, stage);
            assert(flow.told(query, plans));
            assert(crate::cql::flow::ways::columns(Seq::<crate::cql::flow::ways::Way>::empty()) =~= Seq::empty());
            assert(staged(*flow));
            reveal_strlit("top");
            reveal_strlit("groupBy");
            reveal_strlit("appendAggregation");
            reveal_strlit("count");
            reveal_strlit("sum");
            reveal_strlit("avg");
            reveal_strlit("min");
            reveal_strlit("max");
            reveal_strlit("range");
            reveal_strlit("stdDev");
            reveal_strlit("percentile");
            reveal_strlit("collect");
            reveal_strlit("selectLast");
            reveal_strlit("selectFromMax");
            reveal_strlit("selectFromMin");
            reveal_strlit("array:union");
            reveal_strlit("array:intersection");
            reveal_strlit("head");
            reveal_strlit("tail");
            reveal_strlit("sort");
            reveal_strlit("table");
            reveal_strlit("stats");
            reveal_with_fuel(called_reading, 2);
            assert("top"@.len() == 3 && "sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm'
                && "max"@[0] == 'm' && "top"@[0] == 't');
            assert(called_reading(layout, call.name@, args, call.stray, old(self).depth as nat) == read);
            assert(call.name@ != "appendAggregation"@);
            assert(aggregate_means(query, layout, *call, old(self).depth as nat, stage, flow.cols.layout()));
            assert(flow.may() == flow::behind(was.may(), stage));
        }
        true
    }
}

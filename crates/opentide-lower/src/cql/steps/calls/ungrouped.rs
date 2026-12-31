//! `groupBy([])` that counts: with no field to tell events apart, all of them are one group,
//! so the node is the one that `count()` makes (`folds::count_rows`). It is proved for the
//! default function, `count()` with what it takes but `distinct`, and either of them in a
//! list of its own, with any limit that the page allows.
//!
//! A count of some events is one row, and `meaning`'s `group_by` gives it for the one group.
//! A count of no events is one row or none: no rows are those of no group, and the one row is
//! that of the one group whose function sees no events (`no_group_of_none`).
//!
//! Every other function of `groupBy([])` goes to `aggregate_rest`, which is not proved yet.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, Function};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, alone, as_function, called_reading, count_reading, function_read, group_by_read,
    item_reading, number_in,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::aggregate_means;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, once_each};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked, Events};
use super::super::super::{DEPTH, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::count_asked;
#[cfg(verus_keep_ghost)]
use super::super::folds::{counts_as_read, written_of};
use super::super::written::{each_once, given, items_in, names_written};
#[cfg(verus_keep_ghost)]
use super::group_counts::{counts_as, lemma_count_function, lemma_list_of_one};
use super::groups::groups_written;

verus! {

/// Where a function gives one row for some events, and one or none for no event, its rows are
/// those of `groupBy()` of no field.
pub proof fn lemma_group_of_none(q: Asked, before: Events, of: Function, limit: nat, after: Events)
    requires
        of(before, after),
        after.len() == 1 || (before.len() == 0 && after.len() == 0),
        limit >= 1,
    ensures
        aggregates::group_by(q, before, Seq::empty(), of, limit, after),
{
    let fields = Seq::<Text>::empty();
    let inputs = if after.len() == 0 {
        Seq::<Events>::empty()
    } else {
        seq![before]
    };
    let labels = Seq::new(inputs.len(), |i: int| aggregates::nothing());
    let given_rows = Seq::new(inputs.len(), |i: int| after);
    assert(given_rows.flatten() =~= after) by {
        reveal_with_fuel(Seq::flatten, 3);
        if after.len() > 0 {
            assert(given_rows.drop_first() =~= Seq::<Events>::empty());
        }
    }
    assert(aggregates::group_rows(inputs, labels, of, given_rows, given_rows)) by {
        assert forall|g: int| 0 <= g < inputs.len() implies aggregates::gives(
            of,
            inputs[g],
            #[trigger] given_rows[g],
        ) && aggregates::labelled(labels[g], given_rows[g], given_rows[g]) by {
            assert forall|i: int| 0 <= i < after.len() implies aggregates::combined(
                seq![labels[g], aggregates::filled(after)[i]],
                #[trigger] after[i],
            ) by {
                let parts = seq![labels[g], aggregates::filled(after)[i]];
                assert(parts[1] == after[i]);
            }
        }
    }
    assert(aggregates::per_group(inputs, labels, of, after));
    if before.len() == 0 && after.len() > 0 {
        assert(labels =~= seq![aggregates::nothing()]);
        assert(aggregates::no_group_of_none(before, fields, of, after));
    } else {
        let groups = Seq::new(inputs.len(), |g: int| Seq::new(before.len(), |i: int| i));
        assert(groups.map_values(|s: Seq<int>| aggregates::at_places(before, s)) =~= inputs) by {
            if after.len() > 0 {
                assert(aggregates::at_places(before, groups[0]) =~= before);
            }
        }
        let kinds = Seq::new(inputs.len(), |g: int| before[0]);
        assert(aggregates::all_of_kinds(before, fields, kinds)) by {
            assert forall|k: int| 0 <= k < before.len() implies aggregates::of_a_kind(
                #[trigger] before[k],
                fields,
                kinds,
            ) by {
                assert(aggregates::same_keys(before[k], kinds[0], fields));
            }
        }
        assert(aggregates::fits(before, fields, limit));
        assert(aggregates::complete(before, groups)) by {
            assert forall|k: int| 0 <= k < before.len() implies #[trigger] aggregates::in_a_group(
                groups,
                k,
            ) by {
                assert(groups[0][k] == k);
                assert(groups[0].contains(k));
            }
        }
        assert(aggregates::grouped(before, fields, limit, groups, labels));
    }
}

/// A call named `groupBy` is read as `groupBy()` is.
proof fn lemma_called_group_by(cols: Layout, args: Seq<(Text, Arg)>, stray: bool, depth: nat)
    ensures
        called_reading(cols, "groupBy"@, args, stray, depth) == group_by_read(
            cols,
            args,
            stray,
            depth,
        ),
{
    reveal_strlit("groupBy");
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
    assert("groupBy"@[0] == 'g' && "collect"@[0] == 'c');
    reveal_with_fuel(called_reading, 2);
}

/// `function=` that is one call of `count()`, alone or in a list.
pub open spec fn one_count(arg: Arg, call: Call) -> bool {
    &&& items_of(arg).len() == 1
    &&& items_of(arg)[0].is matches Given::Expr(x) && x.is == Kind::Call(call)
    &&& call.name@ == "count"@
    &&& !call.negated
}

} // verus!

/// The call of a `function=` that is one `count()`.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> one_count(*arg, *of),
)]
fn count_of(arg: &Arg) -> Option<&Call> {
    let one = match items_in(arg) {
        Some(items) => {
            if items.len() != 1 {
                return None;
            }
            &items[0]
        }
        None => arg,
    };
    match &one.is {
        Given::Expr(x) => match &x.is {
            Kind::Call(c) => {
                if c.name.as_str() == "count" && !c.negated {
                    Some(c)
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// `groupBy([])` that counts. Where the call is not of that form, the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            call.name@ == "groupBy"@,
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow)) && exists|
                s: flow::Stage,
            |
                aggregate_means(
                    self.query@,
                    old(flow).cols.layout(),
                    *call,
                    self.depth as nat,
                    s,
                    final(flow).cols.layout(),
                ) && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn group_all_step(
        &self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        proof! {
            reveal_strlit("field");
            reveal_strlit("limit");
            reveal_strlit("function");
        }
        let parameters = ["field", "function", "limit"];
        if call.stray || !each_once(call, &parameters) || given(call, "field").is_none() {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "function"@, "limit"@]);
        }
        let Some(names) = names_written(call, "field") else {
            return false;
        };
        if !names.is_empty() {
            return false;
        }
        proof_decl! { let ghost mut most: nat = aggregates::group_limit_default(); }
        if let Some(arg) = given(call, "limit") {
            // With no field there is one group, which every limit that the page allows keeps.
            let Some(n) = groups_written(arg) else {
                return false;
            };
            proof! { most = n as nat; }
            let _ = n;
        }
        proof_decl! {
            let ghost (query, layout, depth) = (self.query@, flow.cols.layout(), self.depth as nat);
            let ghost args = args_of(*call);
        }
        let (name, of, written) = match given(call, "function") {
            None => {
                proof! { reveal_strlit("_count"); }
                ("_count".to_owned(), None, call.at)
            }
            Some(arg) => {
                if self.depth >= DEPTH {
                    return false;
                }
                let Some(inner) = count_of(arg) else {
                    return false;
                };
                let Some((name, of)) = count_asked(inner) else {
                    return false;
                };
                proof! {
                    let one = count_reading(*inner)->Some_0;
                    let first = items_of(*arg)[0];
                    reveal_with_fuel(called_reading, 2);
                    reveal_with_fuel(item_reading, 2);
                    assert(item_reading(layout, first, depth) == Some(one));
                    lemma_list_of_one(layout, items_of(*arg), depth, one);
                }
                (name, of, inner.at)
            }
        };
        proof_decl! {
            let ghost counted = written_of(of);
            let ghost column = name@;
            let ghost function = function_read(layout, args, depth);
        }
        proof! {
            if argument(args, "function"@) is None {
                lemma_count_function(layout, args, depth);
                assert(counts_as(function->Some_0));
                assert(column =~= aggregates::count_as());
            }
            assert(function is Some && function->0.columns == seq![(column, true)]);
        }
        proof_decl! {
            let ghost inner_reading = function->Some_0;
            let ghost read = group_by_read(layout, args, call.stray, depth);
        }
        proof! {
            assert(texts_of(names@) =~= Seq::empty());
            assert(number_in(
                args,
                "limit"@,
                aggregates::group_limit_default(),
                1,
                Some(1000000),
                Some(1000000),
            ) == Some(most));
            assert(read is Some);
        }
        proof_decl! { let ghost reading: Reading = read->Some_0; }
        proof! {
            assert forall|q: Asked, before: Events, after: Events|
                aggregates::count(q, before, counted, false, column, after) implies #[trigger] (
            reading.gives)(q, before, after) by {
                assert((inner_reading.gives)(q, before, after));
                assert(after.len() == 1 || (before.len() == 0 && after.len() == 0));
                lemma_group_of_none(q, before, as_function(q, inner_reading), most, after);
                assert(texts_of(names@) =~= Seq::empty());
            }
        }
        let before = flow.cols.clone();
        proof_with! { Ghost(reading) }
        self.count_rows(name, of, written, flow, at);
        // The rows from here on have columns of their own.
        self.closes(&before);
        proof! {
            lemma_called_group_by(layout, args, call.stray, depth);
            let stage = alone(reading);
            assert(aggregate_means(query, layout, *call, depth, stage, flow.cols.layout()));
        }
        true
    }
}

//! `groupBy()` by named fields with its default function, `count()`: the form that half of
//! the vendor's published queries use.
//!
//! It is one `group` node, which `cql::flow::aggregates::groups` says is what `meaning`'s
//! `group_by` says: a key for each field, its text, so 5 and "5" are one and the events that
//! lack a field are a group; a count of rows; and the limit of groups, the query's or the
//! page's 20,000, past which a group may count fewer events than it has.
//!
//! Every other form goes to `aggregate_rest`, which is not proved yet: another function, a
//! field that holds a number (its key stays a number, and that two numbers have two texts is
//! not proved), a field named twice or named `_count`, and `groupBy([])`.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, value_at};
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, From, Keys, Limit, Plan};
use crate::placed;
use crate::words::{MissingKey, OnEmpty, PastGroups};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::{
    counting, lemma_grouped_flows, tally, text_said,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument, column_of};
use super::super::super::names::Names;
use super::super::super::names::chars_of;
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::read::{known_number, lemma_known_number};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    alone, called_reading, count_read, gathered, group_by_read, number_in,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::aggregate_means;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, once_each, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::counted;
use super::super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::sorts::lemma_no_count;
use super::super::written::{each_once, given, names_written, text_written};

/// The groups `groupBy()` keeps unless told, and the most it keeps (functions-groupby).
#[verus_verify]
const UNLESS_TOLD: u32 = 20_000;
#[verus_verify]
const MOST: u32 = 1_000_000;

/// The number of groups that an argument of `limit` asks for.
#[expect(clippy::manual_range_contains, reason = "what Verus reads")]
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> 1 <= n && forall|args: Seq<(Text, Arg)>|
            argument(args, "limit"@) == Some(*arg) ==> #[trigger] number_in(
                args,
                "limit"@,
                aggregates::group_limit_default(),
                1,
                Some(1000000),
                Some(1000000),
            ) == Some(n as nat),
)]
fn groups_written(arg: &Arg) -> Option<u32> {
    proof! { reveal_strlit("max"); }
    let text = text_written(arg)?;
    if text.as_str() == "max" {
        return Some(MOST);
    }
    let all = chars_of(text.as_str());
    if all.is_empty() {
        return None;
    }
    // The count so far, held at one above the most, which is past every limit.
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
    Some(n)
}

/// The columns behind a grouping of named fields that counts the rows.
#[verus_spec(r =>
    ensures
        r.layout().elements == Map::<Text, Text>::empty(),
        r.layout().lists == Set::<Text>::empty(),
        r.layout().changed,
        r.layout().no_time,
        r.layout().numbers == Set::<Text>::empty().insert(tally()),
        forall|c: Text| #[trigger] r.layout().made.contains(c) <==> c == tally() || exists|f: int|
            0 <= f < names@.len() && c == column_of((#[trigger] names@[f])@),
        r.kept().0 == Set::<Text>::empty().insert("_count"@),
        r.kept().1.len() == 0,
)]
fn counted_columns(names: &[String]) -> super::super::super::Columns {
    proof! { reveal_strlit("_count"); }
    let mut cols = grouped_columns();
    let mut next = 0;
    proof! {
        assert(cols.layout().made =~= Set::empty());
        assert(cols.layout().numbers =~= Set::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= names@.len(),
            cols.layout().elements == Map::<Text, Text>::empty(),
            cols.layout().lists == Set::<Text>::empty(),
            cols.layout().changed,
            cols.layout().no_time,
            cols.layout().numbers == Set::<Text>::empty(),
            forall|c: Text| #[trigger] cols.layout().made.contains(c) <==> exists|k: int|
                0 <= k < next && c == column_of((#[trigger] names@[k])@),
            cols.kept().0 == Set::<Text>::empty(),
            cols.kept().1.len() == 0,
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        proof_decl! { let ghost less = cols.layout(); }
        cols.set(names[next].as_str(), false);
        proof! {
            let c = column_of(names@[next as int]@);
            assert(cols.layout().numbers =~= Set::empty());
            assert(cols.kept().0 =~= Set::empty());
            assert forall|d: Text| #[trigger] cols.layout().made.contains(d) <==> exists|k: int|
                0 <= k < next + 1 && d == column_of((#[trigger] names@[k])@) by {
                assert(cols.layout().made == less.made.insert(c));
                if cols.layout().made.contains(d) {
                    if d == c {
                        assert(d == column_of(names@[next as int]@));
                    } else {
                        assert(less.made.contains(d));
                    }
                }
            }
        }
        next += 1;
    }
    proof_decl! { let ghost keys_only = cols.layout(); }
    cols.set("_count", true);
    let count = vec!["_count".to_owned()];
    cols.present = Names::of_all(&count);
    proof! {
        assert(tally() =~= column_of("_count"@));
        assert(cols.layout().numbers =~= Set::empty().insert(tally()));
        assert forall|c: Text| #[trigger] cols.layout().made.contains(c) <==> c == tally() || exists|f: int|
            0 <= f < names@.len() && c == column_of((#[trigger] names@[f])@) by {
            assert(cols.layout().made == keys_only.made.insert(tally()));
        }
        assert(cols.kept().0 =~= Set::empty().insert("_count"@)) by {
            assert(texts_of(count@) =~= seq!["_count"@]);
            assert(seq!["_count"@].to_set() =~= Set::empty().insert("_count"@)) by {
                assert(seq!["_count"@][0] == "_count"@);
            }
        }
    }
    cols
}

#[verus_verify]
impl Lowerer<'_> {
    /// Whether every one of some names is a field that the proved form groups by: not empty,
    /// named once, not `_count`, and not one that holds a number.
    #[verus_spec(r =>
        ensures
            r ==> names@.len() > 0 && texts_of(names@).no_duplicates() && (forall|k: int|
                0 <= k < names@.len() ==> (#[trigger] names@[k])@.len() > 0 && names@[k]@
                    != aggregates::count_as() && !known_number(cols.layout(), names@[k]@)),
    )]
    fn grouped_texts(
        &self,
        names: &[String],
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> bool {
        proof! { reveal_strlit("_count"); }
        if names.is_empty() {
            return false;
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                forall|a: int, b: int| 0 <= a < b < next ==> (#[trigger] names@[a])@ != (#[trigger] names@[b])@,
                forall|k: int| 0 <= k < next ==> (#[trigger] names@[k])@.len() > 0 && names@[k]@
                    != aggregates::count_as() && !known_number(cols.layout(), names@[k]@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = names[next].as_str();
            if name.is_empty() || name == "_count" {
                return false;
            }
            let mut before = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    before <= next < names@.len(),
                    name@ == names@[next as int]@,
                    forall|a: int| 0 <= a < before ==> (#[trigger] names@[a])@ != name@,
                decreases next - before,
            ))]
            while before < next {
                if names[before].as_str() == name {
                    return false;
                }
                before += 1;
            }
            let (_, numeric) = self.read(name, cols, at);
            proof! {
                let q = flow::asked(arbitrary(), self.query@, cols.layout(), Seq::empty());
                lemma_known_number(q, name@);
                assert(numeric == crate::cql::meaning::is_number(q, name@));
            }
            if numeric {
                return false;
            }
            next += 1;
        }
        proof! {
            assert(texts_of(names@).no_duplicates()) by {
                assert forall|a: int, b: int|
                    0 <= a < texts_of(names@).len() && 0 <= b < texts_of(names@).len() && a != b
                        implies texts_of(names@)[a] != texts_of(names@)[b] by {
                    if a < b {
                        assert(names@[a]@ != names@[b]@);
                    } else {
                        assert(names@[b]@ != names@[a]@);
                    }
                }
            }
        }
        true
    }

    /// The key of one field.
    #[verus_spec(r =>
        requires
            !known_number(cols.layout(), name@),
        ensures
            r.0@ == column_of(name@),
            flow::worth_there(self.plans(), self.query@, cols.layout(), r.1, text_said(name@)),
    )]
    fn named_key(
        &self,
        name: &str,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> (String, crate::form::Term) {
        let value = self.key(name, cols, at);
        proof! {
            lemma_plans_vendors(*self);
            lemma_worth_there(self.plans(), self.query@, cols.layout(), value, text_said(name@));
        }
        (stored(name), value)
    }

    /// The key of each field: its text.
    #[verus_spec(r =>
        requires
            forall|k: int| 0 <= k < names@.len() ==> !known_number(cols.layout(), (#[trigger] names@[k])@),
        ensures
            r@.len() == names@.len(),
            forall|k: int| 0 <= k < names@.len() ==> (#[trigger] r@[k]).0@ == column_of(names@[k]@)
                && flow::worth_there(self.plans(), self.query@, cols.layout(), r@[k].1, text_said(names@[k]@)),
    )]
    fn named_keys(
        &self,
        names: &[String],
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> Vec<(String, crate::form::Term)> {
        proof_decl! { let ghost (query, plans, layout) = (self.query@, self.plans(), cols.layout()); }
        let mut pairs: Vec<(String, crate::form::Term)> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                pairs@.len() == next,
                plans == self.plans(),
                query == self.query@,
                layout == cols.layout(),
                forall|k: int| 0 <= k < names@.len() ==> !known_number(layout, (#[trigger] names@[k])@),
                forall|k: int| 0 <= k < next ==> (#[trigger] pairs@[k]).0@ == column_of(names@[k]@)
                    && flow::worth_there(plans, query, layout, pairs@[k].1, text_said(names@[k]@)),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let one = self.named_key(names[next].as_str(), cols, at);
            pairs.push(one);
            next += 1;
        }
        pairs
    }

    /// `groupBy()` by named fields with its default function. Where the call is not of that
    /// form, the flow is as it was.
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
    pub(in crate::cql) fn group_count_step(
        &self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        proof! {
            reveal_strlit("field");
            reveal_strlit("limit");
            reveal_strlit("function");
            reveal_strlit("_count");
        }
        let parameters = ["field", "limit"];
        if call.stray || !each_once(call, &parameters) {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "limit"@]);
        }
        if given(call, "function").is_some() || given(call, "field").is_none() {
            return false;
        }
        let Some(names) = names_written(call, "field") else {
            return false;
        };
        if !self.grouped_texts(&names, &flow.cols, at) {
            return false;
        }
        let (limit, _most) = match given(call, "limit") {
            None => (Limit::by(From::Default, UNLESS_TOLD), UNLESS_TOLD),
            Some(arg) => {
                let Some(most) = groups_written(arg) else {
                    return false;
                };
                (Limit::stated(most), most)
            }
        };
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost layout = was.cols.layout();
            let ghost fields = texts_of(names@);
            let ghost limited = limit.formal();
        }
        let pairs = self.named_keys(&names, &flow.cols, at);
        let column = stored("_count");
        let aggregate = Aggregate::new(&column, Agg::Rows);
        proof_decl! { let ghost made = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(call.at), self.s.via());
        proof_decl! { let ghost counted_json = aggregate.formal(); }
        proof_decl! { let ghost keyed = pairs@; }
        let keys = Keys::by(pairs, MissingKey::Same);
        proof_decl! { let ghost (listed_keys, options) = (keys.of(), keys.options()); }
        let aggs = vec![aggregate];
        proof_decl! { let ghost aggs_listed = aggs@; }
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let grouped = input.group(keys, aggs, OnEmpty::None);
        proof_decl! { let ghost bare_node = grouped.formal(); }
        let group = grouped.at_most(limit, PastGroups::Partial);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(column@ =~= tally());
            assert(listed =~= seq![counted_json]);
            assert(keyed.len() > 0);
            assert(listed_keys == keyed);
            assert(options =~= seq![("missing_key"@, crate::words::MissingKey::Same.formal())]);
            let base = seq![
                ("input"@, under),
                ("keys"@, crate::made::each_pair(keyed)),
                ("missing_key"@, crate::words::MissingKey::Same.formal()),
                ("aggs"@, opentide_semantics::json::Json::List(seq![counted_json])),
            ];
            assert(crate::made::nodes::is_node(bare_node, "group"@, base)) by {
                assert(crate::made::each(aggs_listed) =~= opentide_semantics::json::Json::List(
                    seq![counted_json],
                ));
                assert(seq![("input"@, under), ("keys"@, crate::made::each_pair(listed_keys))]
                    + options + seq![("aggs"@, crate::made::each(aggs_listed))] + Seq::empty()
                    =~= base);
            }
            assert(limited == _most.formal() || limited == crate::made::nodes::by_whom(
                _most.formal(),
                From::Default,
            ));
            let more = seq![
                ("max_groups"@, limited),
                ("past"@, crate::words::PastGroups::Partial.formal()),
            ];
            assert(crate::made::nodes::is_node(node, "group"@, base + more));
            assert(base + more =~= seq![
                ("input"@, under),
                ("keys"@, crate::made::each_pair(keyed)),
                ("missing_key"@, crate::words::MissingKey::Same.formal()),
                ("aggs"@, opentide_semantics::json::Json::List(seq![counted_json])),
                ("max_groups"@, limited),
                ("past"@, crate::words::PastGroups::Partial.formal()),
            ]);
        }
        flow.plan = placed::plan(&self.s, group, at);
        self.closes(&flow.cols);
        let cols = counted_columns(&names);
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let args = args_of(*call);
            let inner = count_read(Seq::empty(), false);
            assert(inner is Some);
            let t = flow.shape(query);
            assert(t.cols == flow.cols.layout());
            assert forall|c: Text| #[trigger] t.cols.made.contains(c) <==> c == tally() || exists|f: int|
                0 <= f < fields.len() && c == column_of(#[trigger] fields[f]) by {
                if exists|k: int| 0 <= k < names@.len() && c == column_of((#[trigger] names@[k])@) {
                    let k = choose|k: int| 0 <= k < names@.len() && c == column_of((#[trigger] names@[k])@);
                    assert(fields[k] == names@[k]@);
                }
                if exists|f: int| 0 <= f < fields.len() && c == column_of(#[trigger] fields[f]) {
                    let f = choose|f: int| 0 <= f < fields.len() && c == column_of(#[trigger] fields[f]);
                    assert(fields[f] == names@[f]@);
                }
            }
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(t.by == flow::ways::by_keys(Seq::empty(), false));
            assert(tally() =~= column_of("_count"@)) by {
                reveal_strlit("_count");
            }
            assert forall|g: crate::told::plans::Ground, row: Record| #[trigger]
                (t.also)(g, row) == !(value_at(row, tally()) is Missing) by {
                assert(flow.cols.kept().0.contains("_count"@));
            }
            // The call has a reading, and it is that of `group_by`.
            assert(of_parameters(args, seq!["field"@, "function"@, "limit"@])) by {
                assert forall|i: int| 0 <= i < args.len() implies seq![
                    "field"@,
                    "function"@,
                    "limit"@,
                ].contains((#[trigger] args[i]).0) by {
                    assert(seq!["field"@, "limit"@].contains(args[i].0));
                    assert(seq!["field"@, "function"@, "limit"@][0] == "field"@);
                    assert(seq!["field"@, "function"@, "limit"@][2] == "limit"@);
                }
            }
            assert(number_in(
                args,
                "limit"@,
                aggregates::group_limit_default(),
                1,
                Some(1000000),
                Some(1000000),
            ) == Some(_most as nat));
            let read = group_by_read(layout, args, call.stray, self.depth as nat);
            assert(read is Some);
            let reading = read->Some_0;
            assert forall|q: crate::cql::stages::Asked, before: crate::cql::stages::Events, after: crate::cql::stages::Events|
                aggregates::group_by(q, before, fields, counting(q), _most as nat, after)
                    implies #[trigger] (reading.gives)(q, before, after) by {
                let one = inner->Some_0;
                assert(crate::cql::stages::read::aggregates::as_function(q, one) =~= counting(q));
            }
            lemma_grouped_flows(
                node,
                under,
                plans,
                s,
                was.said@,
                t,
                fields,
                keyed,
                counted_json,
                limited,
                _most,
                reading,
            );
            let behind = flow::behind(was.said@, alone(reading));
            lemma_as_flows(flow.plan.formal(), node, plans, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            assert(staged(*flow));
            reveal_strlit("appendAggregation");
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
            assert(called_reading(layout, call.name@, args, call.stray, self.depth as nat) == read);
            let stage = alone(reading);
            assert(aggregate_means(query, layout, *call, self.depth as nat, stage, flow.cols.layout()));
            assert(flow.may() == flow::behind(was.may(), stage));
        }
        true
    }
}

//! `array:sort()` of the texts of an array that is one column, into another that is one too.
//!
//! Three nodes: the sorted texts in a column of the module's own, the column of the other
//! array with its own elements behind them, and the scratch column gone.
use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::super::super::names::listed;
use super::super::super::{Flow, Lowerer};
use crate::called::{plain_call, size};
use crate::form::{Plan, Term};
use crate::placed;
use crate::words::Dir;
#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::appended_stage::lemma_own_column;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::sort_written::{lemma_sorted_into, lemma_sorted_texts_turned, sorted_values};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{lemma_column_of_the_name, lemma_still_sound, list_set};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::merged::merged;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_columns_apart, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::mapped_by::{lemma_rows_flow, row_for_row};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_drops, lemma_sets, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{all_own, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Shape, alike, asked, behind, changes, each_by, event_of, fit, flat, sound, vendors};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, column_of, field, list_column};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_seen};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::sort_does;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use super::array_filter::{elements_of, lemma_column_reads, lemma_reads_column};
#[cfg(verus_keep_ghost)]
use super::sort_built::{by_texts, sorts_texts};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::expanded::elements;
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_some, set_on, some_of_row, with_some_values};
#[cfg(verus_keep_ghost)]
use crate::words::Maps;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of_value, one, own, value_at};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use super::array_filter::{behind_value, flat_items, lemma_rest_worth};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::sort_written::in_turn;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_reads;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::unnumbered;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::arranged;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use crate::form::{Order, Value as _};

#[verus_verify]
impl Lowerer<'_> {
    /// The written values with what the array held past them behind.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, f: Value, from: Value|
                #![trigger worth(w, written, s, f), worth(w, old, s, from)]
                worth(w, written, s, f) && worth(w, old, s, from) && !(f is Missing)
                    && !(from is Missing) && flat_items(items_of_value(f))
                    && flat_items(items_of_value(from)) ==> worth(w, r, s,
                    Value::List(behind_value(items_of_value(f), items_of_value(from)))),
    )]
    pub(in crate::cql) fn behind_written(&self, written: Term, old: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (given, source) = (written, old); }
        let once = written.again();
        proof_decl! { let ghost measured = once; }
        let count = size(once);
        proof_decl! { let ghost counted = count; }
        let count = placed::term(&self.s, count, at);
        proof_decl! { let ghost placed_count = count; }
        let args = vec![old, count];
        proof_decl! { let ghost cut_of = args@; }
        proof! {
            reveal_strlit("slice");
            reveal_strlit("list_concat");
            reveal_strlit("split");
            reveal_strlit("get");
            reveal_strlit("join");
            reveal_strlit("size");
            reveal_strlit("list");
            reveal_strlit("least");
            reveal_strlit("list_sort");
            reveal_strlit("list_distinct");
        }
        let rest = plain_call("slice", args);
        proof_decl! { let ghost cut = rest; }
        let rest = placed::term(&self.s, rest, at);
        proof_decl! { let ghost placed_rest = rest; }
        let args = vec![written, rest];
        proof_decl! { let ghost both_of = args@; }
        let both = plain_call("list_concat", args);
        proof_decl! { let ghost joined = both; }
        let r = placed::term(&self.s, both, at);
        proof! {
            assert(cut_of =~= seq![source, placed_count]);
            assert(both_of =~= seq![given, placed_rest]);
            assert forall|w: World, s: Scope, f: Value, from: Value|
                #![trigger worth(w, given, s, f), worth(w, source, s, from)]
                worth(w, given, s, f) && worth(w, source, s, from) && !(f is Missing)
                    && !(from is Missing) && flat_items(items_of_value(f))
                    && flat_items(items_of_value(from)) implies worth(w, r, s,
                    Value::List(behind_value(items_of_value(f), items_of_value(from)))) by {
                assert(worth(w, measured, s, f));
                assert(worth(w, placed_count, s, crate::called::how_many(f)));
                lemma_rest_worth(w, s, source, placed_count, cut, given, placed_rest, joined, r,
                    from, items_of_value(from), f, items_of_value(f));
            }
        }
        r
    }

    /// The list of the other array is set to the sorted texts of the array, with its own
    /// elements behind them. The texts are first in a column of the module's own, which
    /// holds each row's choice among the orders that the page allows.
    #[verus_spec(
        with Ghost(call_at): Ghost<ByteSpan>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            old(flow).cols.layout().lists.contains(list_column(name@)),
            old(flow).cols.layout().lists.contains(list_column(out@)),
            out@ != name@,
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == list_in(old(flow).cols.layout(), out@),
            final(flow).may() == behind(old(flow).may(), each_by(sort_does(self.query@,
                old(flow).cols.layout(), name@, false, order is Desc, out@, call_at))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    pub(super) fn sort_into(&self, name: &str, out: &str, order: Dir, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (names, cols) = (self.plans(), flow.cols.layout());
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
        }
        let values = self.elements_of_column(name, &flow.cols, at);
        proof_decl! { let ghost of_values = values.formal(); let ghost read_as = values; }
        let sorted = self.sorted_texts(values, order, at);
        proof_decl! { let ghost subquery = sorted; }
        let scratch = "$written".to_owned();
        proof_decl! { let ghost of1 = seq![(scratch, sorted)]; }
        let set = vec![(scratch, sorted)];
        proof! { assert(set@ =~= of1); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        proof_decl! { let ghost node1 = node.formal(); }
        let one = self.plan_placed(node, at);
        proof_decl! { let ghost j1 = one.formal(); }
        let written = self.column_of_row("$written", at);
        proof_decl! { let ghost read_written = written; }
        let old = self.elements_of_column(out, &flow.cols, at);
        proof_decl! { let ghost read_old = old; }
        let merged = self.behind_written(written, old, at);
        proof_decl! { let ghost both = merged; }
        flow.cols.set_list(out);
        let column = listed(out);
        proof_decl! { let ghost of2 = seq![(column, merged)]; }
        let set = vec![(column, merged)];
        proof! { assert(set@ =~= of2); }
        let node = one.map(set);
        proof_decl! { let ghost node2 = node.formal(); }
        let two = self.plan_placed(node, at);
        proof_decl! { let ghost j2 = two.formal(); }
        let scratch = vec!["$written".to_owned()];
        proof_decl! { let ghost gone = scratch@; }
        let node = two.without(scratch);
        proof_decl! { let ghost node3 = node.formal(); }
        flow.plan = self.plan_placed(node, at);
        proof! {
            reveal_strlit("$written");
            let w_col = "$written"@;
            let (c, d) = (list_column(name@), list_column(out@));
            let t = flow.shape(query);
            let down = order is Desc;
            let does = sort_does(query, cols, name@, false, down, out@, call_at);
            let none = Seq::<Text>::empty();
            let (plan, by) = choose|plan: formal::Json, by: Order| #[trigger]
                sorts_texts(plan, by.formal(), of_values, subquery.formal()) && by_texts(by, order);
            lemma_column_of_the_name(name@);
            lemma_column_of_the_name(out@);
            lemma_by_keys(start.cols.kept().1, false);
            let keys = columns(start.cols.kept().1);
            assert(!keys.contains(d)) by {
                if keys.contains(d) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == d;
                    assert(own(start.cols.kept().1[i].0));
                }
            }
            assert(!keys.contains(w_col)) by {
                if keys.contains(w_col) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == w_col;
                    assert(own(start.cols.kept().1[i].0));
                }
            }
            assert(w_col != d);
            assert forall|p: means::Plan| #[trigger] says_plan(node1, p) implies says_map(p, under, of1, None, none) by {
                lemma_sets(node1, under, of1, p);
            }
            assert forall|p: means::Plan| #[trigger] says_plan(node2, p) implies says_map(p, j1, of2, None, none) by {
                lemma_sets(node2, j1, of2, p);
            }
            assert forall|p: means::Plan| #[trigger] says_plan(node3, p) implies says_map(p, j2, Seq::empty(), None, gone.map_values(|n: String| n@)) by {
                lemma_drops(node3, j2, gone, p);
            }
            assert(gone.map_values(|n: String| n@) =~= seq![w_col]);
            assert(t.cols == list_in(s.cols, out@));
            let under3 = |p: means::Plan|
                match p {
                    means::Plan::Map { input: q, .. } => match *q {
                        means::Plan::Map { input: r, .. } => match *r {
                            means::Plan::Map { input: base, .. } => *base,
                            _ => p,
                        },
                        _ => p,
                    },
                    _ => p,
                };
            let below = |here: Scope| here.part(0).part(0).part(0);
            // What the three make of a row: a sound row of the flow behind, which stands to
            // the one read as the stage says.
            let rel = |w: World, p: means::Plan, row: Record, new: Record| {
                &&& fit(ground(w), t, new)
                &&& changes(
                    ground(w),
                    does,
                    event_of(ground(w), s.query, s.cols, row),
                    event_of(ground(w), t.query, t.cols, new),
                )
                &&& forall|k: Text| #[trigger] keys.contains(k) ==> value_at(new, k) == value_at(row, k)
            };
            assert forall|w: World, p: means::Plan| #[trigger]
                says_plan(node3, p) && #[trigger] has_plans(w, names) implies {
                    &&& says_plan(under, under3(p))
                    &&& forall|here: Scope|
                        #[trigger] row_for_row(w, p, under3(p), here, below(here), s, rel)
                } by {
                let g = ground(w);
                super::super::super::lemma_plans_vendors(*self);
                assert(vendors(g));
                assert(says_map(p, j2, Seq::empty(), None, seq![w_col]));
                let two_p = *p->Map_input;
                assert(says_map(two_p, j1, of2, None, none));
                let one_p = *two_p->Map_input;
                assert(says_map(one_p, under, of1, None, none));
                let base = *one_p->Map_input;
                assert(under3(p) == base);
                let set1 = one_p->Map_set;
                let set2 = two_p->Map_set;
                let set3 = p->Map_set;
                let good = |row: Record| fit(g, s, row);
                assert forall|here: Scope| #[trigger] row_for_row(w, p, base, here, below(here), s, rel) by {
                    if table(w, base, below(here)) matches Ok(rows) && (forall|i: int|
                        0 <= i < rows.len() ==> fit(g, s, #[trigger] rows[i].row)) {
                        let rows = table(w, base, below(here))->Ok_0;
                        // The sorted texts, in their column.
                        let may1 = |row: Record, k: int, v: Value|
                            sorted_values(g, query, cols, row, name@, down, v);
                        assert forall|here: Scope, k: int|
                            good(here.row) && 0 <= k < set1.len() implies (#[trigger] term(
                            w,
                            set1[k].1,
                            here,
                        ) matches Ok(v) && may1(here.row, k, v)) by {
                            assert(k == 0);
                            let row = here.row;
                            let asks = asked(g, query, cols, row);
                            assert(sound(g, query, cols, row));
                            assert((Place { query, cols }).sees(asks, w, here));
                            lemma_seen(Place { query, cols }, asks, w, here);
                            let held = if crate::cql::meaning::read(asks, c) is Missing {
                                Value::List(Seq::empty())
                            } else {
                                crate::cql::meaning::read(asks, c)
                            };
                            assert(worth(w, read_as, here, held));
                            lemma_column_reads(g, query, cols, row, name@);
                            let items = elements_of(asks, name@);
                            assert forall|m: Maps| #[trigger] elements(held, m) == items by {
                                let raw = crate::cql::meaning::read(asks, c);
                                if raw matches Value::Map(_) {
                                    assert(items_of_value(raw) =~= seq![raw]);
                                    assert(items[0] == raw);
                                }
                                assert(elements(held, m) =~= items);
                            }
                            assert forall|y: means::Term, there: Scope|
                                says_term(of_values, y) && #[trigger] crate::told::alike(there, here) implies #[trigger] term(
                                w,
                                y,
                                there,
                            ) == Ok::<Value, Stop>(held) by {
                                assert(gives(w, y, here, held));
                                reveal(gives);
                            }
                            assert(says_term(of1[0].1.formal(), set1[0].1));
                            lemma_sorted_texts_turned(g, w, query, cols, row, name@, order, by,
                                of_values, subquery.formal(), set1[0].1, held, here);
                        }
                        assert(table(w, *one_p->Map_input, here.part(0).part(0).part(0)) == table(w, base, below(here)));
                        lemma_map_some(w, one_p, here.part(0).part(0), may1, good);
                        let first = table(w, one_p, here.part(0).part(0))->Ok_0;
                        let holds = |row: Record| {
                            exists|read: Record, v: Value| {
                                &&& #[trigger] set_on(read, set1, one_p->Map_keep, one_p->Map_drop, seq![v]) == row
                                &&& fit(g, s, read)
                                &&& sorted_values(g, query, cols, read, name@, down, v)
                            }
                        };
                        assert forall|i: int| 0 <= i < first.len() implies holds(#[trigger] first[i].row) by {
                            assert(with_some_values(first[i], rows[i], set1, one_p->Map_keep, one_p->Map_drop, may1));
                            let values = choose|values: Seq<Value>| #[trigger]
                                some_of_row(first[i], rows[i], set1, one_p->Map_keep, one_p->Map_drop, may1, values);
                            assert(values =~= seq![values[0]]);
                            assert(may1(rows[i].row, 0, values[0]));
                            assert(good(rows[i].row));
                            assert(set_on(rows[i].row, set1, one_p->Map_keep, one_p->Map_drop, seq![values[0]]) == first[i].row);
                        }
                        // The elements of the other array behind them.
                        let value2 = |row: Record| {
                            let asks = asked(g, query, cols, row);
                            Value::List(behind_value(
                                items_of_value(crate::cql::meaning::read(asks, w_col)),
                                elements_of(asks, out@),
                            ))
                        };
                        let may2 = |row: Record, k: int, v: Value| v == value2(row);
                        assert forall|here: Scope, k: int|
                            holds(here.row) && 0 <= k < set2.len() implies (#[trigger] term(
                            w,
                            set2[k].1,
                            here,
                        ) matches Ok(v) && may2(here.row, k, v)) by {
                            assert(k == 0);
                            let row = here.row;
                            let (read, v) = choose|read: Record, v: Value| {
                                &&& #[trigger] set_on(read, set1, one_p->Map_keep, one_p->Map_drop, seq![v]) == row
                                &&& fit(g, s, read)
                                &&& sorted_values(g, query, cols, read, name@, down, v)
                            };
                            assert(one_p->Map_drop.names =~= Seq::<Text>::empty());
                            assert(one_p->Map_drop == means::Naming { names: Seq::empty(), like: Seq::empty() });
                            lemma_written(g, query, cols, read, row, name@, out@, v, set1);
                            let asks = asked(g, query, cols, row);
                            assert((Place { query, cols }).sees(asks, w, here));
                            lemma_seen(Place { query, cols }, asks, w, here);
                            let f = crate::cql::meaning::read(asks, w_col);
                            assert(worth(w, read_written, here, f));
                            let from = if crate::cql::meaning::read(asks, d) is Missing {
                                Value::List(Seq::empty())
                            } else {
                                crate::cql::meaning::read(asks, d)
                            };
                            assert(worth(w, read_old, here, from));
                            lemma_column_reads(g, query, cols, row, out@);
                            assert(items_of_value(from) =~= elements_of(asks, out@));
                            assert(worth(w, both, here, value2(row)));
                            assert(says_term(of2[0].1.formal(), set2[0].1));
                            reveal(gives);
                            assert(gives(w, set2[0].1, here, value2(row)));
                            assert(crate::told::alike(here, here));
                        }
                        assert(table(w, *two_p->Map_input, here.part(0).part(0)) == table(w, one_p, here.part(0).part(0)));
                        lemma_map_some(w, two_p, here.part(0), may2, holds);
                        let second = table(w, two_p, here.part(0))->Ok_0;
                        let made = |row: Record| {
                            exists|before: Record| {
                                &&& holds(before)
                                &&& #[trigger] set_on(before, set2, two_p->Map_keep, two_p->Map_drop, seq![value2(before)]) == row
                            }
                        };
                        assert forall|i: int| 0 <= i < second.len() implies {
                            &&& made(#[trigger] second[i].row)
                            &&& second[i].row == set_on(first[i].row, set2, two_p->Map_keep, two_p->Map_drop, seq![value2(first[i].row)])
                        } by {
                            assert(with_some_values(second[i], first[i], set2, two_p->Map_keep, two_p->Map_drop, may2));
                            let values = choose|values: Seq<Value>| #[trigger]
                                some_of_row(second[i], first[i], set2, two_p->Map_keep, two_p->Map_drop, may2, values);
                            assert(may2(first[i].row, 0, values[0]));
                            assert(values =~= seq![value2(first[i].row)]);
                            assert(holds(first[i].row));
                        }
                        // The scratch column is gone.
                        let may3 = |row: Record, k: int, v: Value| true;
                        let any = |row: Record| true;
                        assert(table(w, *p->Map_input, here.part(0)) == table(w, two_p, here.part(0)));
                        lemma_map_some(w, p, here, may3, any);
                        let last = table(w, p, here)->Ok_0;
                        assert forall|i: int| #![trigger last[i]] 0 <= i < rows.len() implies rel(w, p, rows[i].row, last[i].row) by {
                            assert(with_some_values(last[i], second[i], set3, p->Map_keep, p->Map_drop, may3));
                            let values = choose|values: Seq<Value>| #[trigger]
                                some_of_row(last[i], second[i], set3, p->Map_keep, p->Map_drop, may3, values);
                            assert(values =~= Seq::<Value>::empty());
                            assert(with_some_values(first[i], rows[i], set1, one_p->Map_keep, one_p->Map_drop, may1));
                            let sorted = choose|values: Seq<Value>| #[trigger]
                                some_of_row(first[i], rows[i], set1, one_p->Map_keep, one_p->Map_drop, may1, values);
                            assert(sorted =~= seq![sorted[0]]);
                            assert(may1(rows[i].row, 0, sorted[0]));
                            let v = sorted[0];
                            let row = rows[i].row;
                            let middle = first[i].row;
                            let after = second[i].row;
                            let new = last[i].row;
                            assert(good(row));
                            lemma_written(g, query, cols, row, middle, name@, out@, v, set1);
                            let list = value2(middle);
                            assert forall|other: Text| #[trigger] value_at(after, other) == if other == d {
                                list
                            } else {
                                value_at(middle, other)
                            } by {
                                lemma_then_holds(middle, set2, of2.map_values(|o: (String, Term)| o.0@), seq![list], None, none, other);
                                assert(of2.map_values(|o: (String, Term)| o.0@) =~= seq![d]);
                                reveal_with_fuel(crate::cql::flow::maps::last_of, 3);
                                assert(seq![d].drop_last() =~= Seq::empty());
                            }
                            assert forall|other: Text| #[trigger] value_at(new, other) == if other == w_col {
                                Value::Missing
                            } else {
                                value_at(after, other)
                            } by {
                                lemma_then_holds(after, set3, Seq::empty(), Seq::empty(), None, seq![w_col], other);
                                reveal_with_fuel(crate::cql::flow::maps::last_of, 3);
                                assert(seq![w_col][0] == w_col);
                                if other == w_col {
                                    assert(seq![w_col].contains(other));
                                }
                            }
                            lemma_sorted_row(g, query, cols, row, middle, after, new, name@, out@, down, call_at, v, list, set2);
                            assert(all_there(start.cols.kept().0, row));
                            assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies !(value_at(new, column_of(n)) is Missing) by {
                                assert(start.cols.kept().0.contains(n) && n != out@ + seq!['[', ']']);
                                lemma_columns_apart(n, out@ + seq!['[', ']']);
                                lemma_columns_apart(n, n);
                                assert(column_of(n) != w_col);
                                assert(column_of(n) != d);
                            }
                            assert(all_there(flow.cols.kept().0, new));
                            assert forall|k: Text| #[trigger] keys.contains(k) implies value_at(new, k) == value_at(row, k) by {
                                assert(k != d && k != w_col);
                            }
                        }
                    }
                }
            }
            assert forall|w: World, p: means::Plan| #[trigger]
                says_plan(node3, p) && #[trigger] has_plans(w, names) implies {
                    &&& forall|row: Record, new: Record| #[trigger]
                        rel(w, p, row, new) && fit(ground(w), s, row) ==> {
                            &&& fit(ground(w), t, new)
                            &&& changes(
                                ground(w),
                                does,
                                event_of(ground(w), s.query, s.cols, row),
                                event_of(ground(w), t.query, t.cols, new),
                            )
                        }
                    &&& forall|a: Record, b: Record, x: Record, y: Record|
                        #![trigger rel(w, p, a, x), rel(w, p, b, y)]
                        fit(ground(w), s, a) && fit(ground(w), s, b) && rel(w, p, a, x) && rel(w, p, b, y)
                            ==> (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b)
                } by {}
            lemma_rows_flow(node3, under, names, s, t, was, does, under3, below, rel);
            lemma_behind_closed(was, each_by(does));
            flow.said@ = behind(was, each_by(does));
            lemma_as_flows(flow.plan.formal(), node3, names, t, behind(was, each_by(does)));
        }
    }
}

verus! {

/// The row behind the first node: sound, every column but the scratch one as it was, and
/// the scratch one reading as the sorted texts.
proof fn lemma_written(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    name: Text,
    out: Text,
    v: Value,
    set: Seq<(Text, means::Term)>,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(name)),
        cols.lists.contains(list_column(out)),
        set.len() == 1,
        set[0].0 == "$written"@,
        new == set_on(row, set, None, means::Naming { names: Seq::empty(), like: Seq::empty() },
            seq![v]),
        flat(v),
    ensures
        forall|c: Text| c != "$written"@ ==> #[trigger] value_at(new, c) == value_at(row, c),
        value_at(new, "$written"@) == v,
        sound(g, query, cols, new),
        crate::cql::meaning::read(asked(g, query, cols, new), "$written"@) == one(v),
        elements_of(asked(g, query, cols, new), out) == elements_of(asked(g, query, cols, row), out),
        elements_of(asked(g, query, cols, new), name) == elements_of(
            asked(g, query, cols, row),
            name,
        ),
{
    reveal_strlit("$written");
    let c = "$written"@;
    let names = seq![c];
    let none = Seq::<Text>::empty();
    assert forall|other: Text| #[trigger] value_at(new, other) == if other == c {
        v
    } else {
        value_at(row, other)
    } by {
        lemma_then_holds(row, set, names, seq![v], None, none, other);
        reveal_with_fuel(crate::cql::flow::maps::last_of, 3);
        assert(names.drop_last() =~= Seq::empty());
    }
    lemma_own_column(g, query, cols, row, new, c);
    lemma_column_of_the_name(name);
    lemma_column_of_the_name(out);
    assert(list_column(name) != c && list_column(out) != c);
    lemma_column_reads(g, query, cols, row, name);
    lemma_column_reads(g, query, cols, new, name);
    lemma_column_reads(g, query, cols, row, out);
    lemma_column_reads(g, query, cols, new, out);
    lemma_reads(g, query, cols, new, c);
}

/// The row behind the three nodes, of the row read and the sorted texts `v` that the first
/// wrote: sound with the list set, and what the stage says of the one read.
proof fn lemma_sorted_row(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    middle: Record,
    after: Record,
    new: Record,
    name: Text,
    out: Text,
    down: bool,
    at: ByteSpan,
    v: Value,
    list: Value,
    set: Seq<(Text, means::Term)>,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(name)),
        cols.lists.contains(list_column(out)),
        out != name,
        sorted_values(g, query, cols, row, name, down, v),
        list == Value::List(
            behind_value(
                items_of_value(one(v)),
                elements_of(asked(g, query, cols, row), out),
            ),
        ),
        forall|c: Text| c != "$written"@ ==> #[trigger] value_at(middle, c) == value_at(row, c),
        forall|c: Text| c != list_column(out) ==> #[trigger] value_at(after, c) == value_at(middle, c),
        value_at(after, list_column(out)) == list,
        forall|c: Text| c != "$written"@ ==> #[trigger] value_at(new, c) == value_at(after, c),
        value_at(new, "$written"@) is Missing,
        set.len() == 1,
        set[0].0 == list_column(out),
    ensures
        sound(g, query, list_in(cols, out), new),
        changes(
            g,
            sort_does(query, cols, name, false, down, out, at),
            event_of(g, query, cols, row),
            event_of(g, query, list_in(cols, out), new),
        ),
{
    hide(arranged);
    reveal_strlit("$written");
    let w_col = "$written"@;
    let d = list_column(out);
    let cols_after = list_in(cols, out);
    let items = elements_of(asked(g, query, cols, row), name);
    let old = elements_of(asked(g, query, cols, row), out);
    let turn = choose|turn: Seq<int>|
        {
            &&& #[trigger] is_order(turn, items.len())
            &&& arranged(rows_asked(g), in_turn(items, turn), false, down)
            &&& v == one(Value::List(in_turn(items, turn)))
        };
    let sorted = in_turn(items, turn);
    lemma_column_reads(g, query, cols, row, name);
    lemma_column_reads(g, query, cols, row, out);
    assert(flat_items(sorted)) by {
        assert forall|i: int| 0 <= i < sorted.len() implies !(#[trigger] sorted[i] is Map) && !(
        sorted[i] is List) && !(sorted[i] is Missing) by {
            assert(0 <= turn[i] < items.len());
            assert(sorted[i] == items[turn[i]]);
        }
    }
    assert(items_of_value(one(v)) =~= sorted) by {
        reveal_with_fuel(one, 3);
        if sorted.len() == 1 {
            assert(!(sorted[0] is List) && !(sorted[0] is Missing));
        }
    }
    // The row with the list set and the scratch column as it was.
    let names = seq![d];
    let none = Seq::<Text>::empty();
    let listed_row = set_on(row, set, None, means::Naming { names: none, like: Seq::empty() },
        seq![list]);
    assert forall|other: Text| #[trigger] value_at(listed_row, other) == if other == d {
        list
    } else {
        value_at(row, other)
    } by {
        lemma_then_holds(row, set, names, seq![list], None, none, other);
        reveal_with_fuel(crate::cql::flow::maps::last_of, 3);
        assert(names.drop_last() =~= Seq::empty());
    }
    assert(list_set(row, listed_row, out, list));
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, cols_after, listed_row);
    assert(flat(list)) by {
        let all = behind_value(sorted, old);
        assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Map) && !(
        all[i] is List) && !(all[i] is Missing) by {
            let skipped = if sorted.len() < old.len() {
                sorted.len() as int
            } else {
                old.len() as int
            };
            if i < sorted.len() {
                assert(all[i] == sorted[i]);
            } else {
                assert(all[i] == old[skipped + (i - sorted.len())]);
            }
        }
    }
    if unnumbered(x, name) || unnumbered(x, out) {
        // Of such arrays nothing is said.
        lemma_still_sound(g, query, cols, row, listed_row, out, list);
        assert(sort_does(query, cols, name, false, down, out, at)(g, x, y));
    } else {
        lemma_reads_column(g, query, cols, row, name);
        assert(list == Value::List(merged(sorted, old)));
        lemma_sorted_into(g, query, cols, row, listed_row, name, false, down, out, at, turn);
    }
    assert(sound(g, query, cols_after, listed_row));
    assert forall|c: Text| c != w_col implies value_at(new, c) == #[trigger] value_at(
        listed_row,
        c,
    ) by {
        if c == d {
            assert(value_at(after, d) == list);
        }
    }
    lemma_own_column(g, query, cols_after, listed_row, new, w_col);
    let z = event_of(g, query, cols_after, new);
    assert(alike(y, z)) by {
        assert forall|n: Text| n.len() > 0 implies #[trigger] y(n) == #[trigger] z(n) by {
            assert(field(asked(g, query, cols_after, new), n) == field(
                asked(g, query, cols_after, listed_row),
                n,
            ));
        }
    }
    let made = choose|made: Event| #[trigger]
        sort_does(query, cols, name, false, down, out, at)(g, x, made) && alike(made, y);
    assert(alike(made, z)) by {
        assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == #[trigger] z(n) by {
            assert(made(n) == y(n));
            assert(y(n) == z(n));
        }
    }
}

} // verus!

//! `array:sort()` of the texts of an array that is one column, into itself.
use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::sort_written::{lemma_sorted_texts_gives, sorted_in_place};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{lemma_column_of_the_name, list_set};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_columns_apart, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::mapped_by::{allowed, lemma_mapped_by, maps_some};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_sets, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{all_own, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Shape, asked, behind, each_by, event_of, fit, sound, vendors};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{column_of, list_column};
use super::super::super::names::listed;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_seen};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::sort_does;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
use super::super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use super::array_filter::{elements_of, lemma_column_reads};
#[cfg(verus_keep_ghost)]
use super::sort_built::{by_texts, sorts_texts};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::{Order, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::expanded::elements;
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::set_on;
use crate::words::Dir;
#[cfg(verus_keep_ghost)]
use crate::words::Maps;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Stop;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of_value, own, value_at};

#[verus_verify]
impl Lowerer<'_> {
    /// The list of the array is set to what the subquery of the sorted texts gives of its
    /// elements, which is each row's own choice among the orders that the page allows.
    #[verus_spec(
        with Ghost(call_at): Ghost<ByteSpan>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            old(flow).cols.layout().lists.contains(list_column(name@)),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == list_in(old(flow).cols.layout(), name@),
            final(flow).may() == behind(old(flow).may(), each_by(sort_does(self.query@,
                old(flow).cols.layout(), name@, false, order is Desc, name@, call_at))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    pub(super) fn sort_itself(&self, name: &str, order: Dir, flow: &mut Flow, at: ByteSpan) {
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
        flow.cols.set_list(name);
        let column = listed(name);
        proof_decl! { let ghost of = seq![(column, sorted)]; }
        let set = vec![(column, sorted)];
        proof! { assert(set@ =~= of); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            let c = list_column(name@);
            let t = flow.shape(query);
            let none = Seq::<Text>::empty();
            let down = order is Desc;
            let does = sort_does(query, cols, name@, false, down, name@, call_at);
            let may_be = |g: Ground, row: Record, k: int, v: Value|
                sorted_in_place(g, query, cols, row, name@, down, call_at, v);
            let (plan, by) = choose|plan: formal::Json, by: Order| #[trigger]
                sorts_texts(plan, by.formal(), of_values, subquery.formal()) && by_texts(by, order);
            assert(all_own(start.cols.kept().1));
            assert(t.cols == list_in(s.cols, name@));
            assert forall|p: means::Plan| #[trigger] says_plan(node.formal(), p) implies says_map(p, under, of, None, none) by {
                lemma_sets(node.formal(), under, of, p);
            }
            lemma_column_of_the_name(name@);
            lemma_by_keys(start.cols.kept().1, false);
            let keys = columns(start.cols.kept().1);
            assert(!keys.contains(c)) by {
                if keys.contains(c) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == c;
                    assert(own(start.cols.kept().1[i].0));
                }
            }
            assert forall|w: World, p: means::Plan| #[trigger]
                says_plan(node.formal(), p) && #[trigger] has_plans(w, names) implies maps_some(
                    w,
                    p,
                    under,
                    s,
                    t,
                    does,
                    may_be,
                ) by {
                let g = ground(w);
                super::super::super::lemma_plans_vendors(*self);
                assert(vendors(g));
                assert(says_map(p, under, of, None, none));
                if let means::Plan::Map { input: q, set: made, keep, drop } = p {
                    assert(says_term(of[0].1.formal(), made[0].1));
                    let names_of = of.map_values(|one: (String, Term)| one.0@);
                    assert(names_of =~= seq![c]);
                    assert forall|here: Scope, k: int|
                        fit(g, s, here.row) && 0 <= k < made.len() implies (#[trigger] term(
                            w,
                            made[k].1,
                            here,
                        ) matches Ok(v) && may_be(g, here.row, k, v)) by {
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
                        assert(crate::told::worth(w, read_as, here, held));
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
                        lemma_sorted_texts_gives(g, w, query, cols, row, name@, call_at, order, by,
                            of_values, subquery.formal(), made[0].1, held, here);
                    }
                    assert forall|row: Record, values: Seq<Value>|
                        #![trigger set_on(row, made, keep, drop, values)]
                        fit(g, s, row) && allowed(g, may_be, row, values, made.len()) implies {
                            &&& fit(g, t, set_on(row, made, keep, drop, values))
                            &&& crate::cql::flow::changes(
                                g,
                                does,
                                event_of(g, s.query, s.cols, row),
                                event_of(g, t.query, t.cols, set_on(row, made, keep, drop, values)),
                            )
                        } by {
                        let new = set_on(row, made, keep, drop, values);
                        let v = values[0];
                        assert(may_be(g, row, 0, v));
                        assert(values =~= seq![v]);
                        assert forall|other: Text| #[trigger] value_at(new, other) == if other == c {
                            v
                        } else {
                            value_at(row, other)
                        } by {
                            lemma_then_holds(row, made, names_of, values, None, none, other);
                            reveal_with_fuel(crate::cql::flow::maps::last_of, 3);
                            assert(names_of.drop_last() =~= Seq::empty());
                        }
                        assert(list_set(row, new, name@, v));
                        assert(sound(g, query, list_in(cols, name@), new));
                        assert(all_there(start.cols.kept().0, row));
                        assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies !(value_at(new, column_of(n)) is Missing) by {
                            assert(start.cols.kept().0.contains(n) && n != name@ + seq!['[', ']']);
                            lemma_columns_apart(n, name@ + seq!['[', ']']);
                        }
                        assert(all_there(flow.cols.kept().0, new));
                    }
                    assert forall|a: Record, b: Record, x: Seq<Value>, y: Seq<Value>|
                        #![trigger (t.by)(g, set_on(a, made, keep, drop, x), set_on(b, made, keep, drop, y))]
                        fit(g, s, a) && fit(g, s, b) && allowed(g, may_be, a, x, made.len())
                            && allowed(g, may_be, b, y, made.len()) implies (t.by)(
                            g,
                            set_on(a, made, keep, drop, x),
                            set_on(b, made, keep, drop, y),
                        ) == (s.by)(g, a, b) by {
                        let (one, two) = (set_on(a, made, keep, drop, x), set_on(b, made, keep, drop, y));
                        assert forall|k: Text| #[trigger] keys.contains(k) implies value_at(one, k) == value_at(a, k)
                            && value_at(two, k) == value_at(b, k) by {
                            lemma_then_holds(a, made, names_of, x, None, none, k);
                            lemma_then_holds(b, made, names_of, y, None, none, k);
                            reveal_with_fuel(crate::cql::flow::maps::last_of, 3);
                            assert(names_of.drop_last() =~= Seq::empty());
                        }
                    }
                }
            }
            lemma_mapped_by(node.formal(), under, names, s, t, was, does, may_be);
            lemma_behind_closed(was, each_by(does));
            flow.said@ = behind(was, each_by(does));
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, behind(was, each_by(does)));
        }
    }
}

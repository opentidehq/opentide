//! `array:filter()` of an array that is one column: a `map` sets the list column of the
//! output array to the elements for which the function holds. Every other case is left to
//! the code behind the entry: an array held as fields, a function that is not one of tests
//! that write no field, and a call without `var`.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
use opentide_cql::reading::{
    Arg, Asks, Call, Filter, Given, Kind, Operand, Stage as Written, Step,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of_value, own, value_at};
use vstd::prelude::*;

use super::super::super::elements::flat;
use super::super::super::expr::filters;
use super::super::super::names::{bare, listed};
use super::super::super::steps::written::{each_once, given, text_written};
use super::super::super::{DEPTH, Flow, Lowerer};
use crate::called::filtered;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_kept_worth;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate};
use crate::placed::{self, term};

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::elements::holds_elements;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_column_of_the_name, lemma_element_name, lemma_parts_set, lemma_still_sound,
    list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_flat_one, lemma_lists, lemma_reads, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::nth as nth_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{
    does_as, is_behind, last_of, lemma_mapped, lemma_sets, says_map, then_holds,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{all_own, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    Shape, alike, asked, behind, changes, each_by, event_of, fit, flat as flat_value, is_row,
    sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, Layout, bound, column_of, field, item, list_column, list_of, passes_condition, read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    array_filter_means, array_in, array_means, but_for_the_name, capture_free, filter_args,
    filter_does, parts_written, plain_test, read_test, unnumbered,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::row_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{rows_asked, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{self, passing as passing_of, written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth, set, there};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_all, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_settle_tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// What the column of a list holds, of each row.
#[cfg(verus_keep_ghost)]
pub(super) type Says = spec_fn(Asked) -> Value;

/// What a stage asks of an event and the one behind it.
#[cfg(verus_keep_ghost)]
pub(super) type Does = spec_fn(Ground, Event, Event) -> bool;

/// What the meaning reads of the row's list column, as the elements of the array.
pub(super) open spec fn elements_of(q: Asked, array: Text) -> Seq<Value> {
    if read(q, list_column(array)) is Missing {
        Seq::empty()
    } else {
        items_of_value(read(q, list_column(array)))
    }
}

/// The elements of the list that a column holds: none where it holds nothing.
pub(super) open spec fn held(raw: Value) -> Seq<Value> {
    if raw is Missing {
        Seq::empty()
    } else {
        items_of_value(raw)
    }
}

/// The elements of the column of a row, as it reads.
pub(super) proof fn lemma_column_reads(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
    ensures
        elements_of(asked(g, query, cols, row), array) == held(value_at(row, list_column(array))),
        flat_items(elements_of(asked(g, query, cols, row), array)),
{
    let c = list_column(array);
    lemma_column_of_the_name(array);
    lemma_reads(g, query, cols, row, c);
    lemma_one_flat(value_at(row, c));
}

/// Whether the function holds for an element.
spec fn holds_for(q: Asked, var: Text, function: Arg, depth: nat) -> spec_fn(Value) -> bool {
    |v: Value| passes_condition(bound(q, var, v), function, depth)
}

/// A `map` of the one column of an array sets that column alone.
pub(super) proof fn lemma_one_column(
    row: Record,
    new: Record,
    of: Seq<(String, crate::form::Term)>,
    to: Text,
    v: Value,
)
    requires
        of.len() == 1,
        of[0].0@ == list_column(to),
        is_behind(row, new, of, seq![v], None, Seq::empty()),
    ensures
        list_set(row, new, to, v),
{
    let set = of.map_values(|one: (String, crate::form::Term)| one.0@);
    assert(set =~= seq![list_column(to)]);
    assert forall|c: Text| #[trigger]
        value_at(new, c) == if c == list_column(to) {
            v
        } else {
            value_at(row, c)
        } by {
        assert(value_at(new, c) == then_holds(row, set, seq![v], None, Seq::empty(), c));
        reveal_with_fuel(last_of, 3);
        assert(set.drop_last() =~= Seq::empty());
    }
}

/// The values of an array that is one column end where the list does.
pub(super) proof fn lemma_reads_column(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        !unnumbered(event_of(g, query, cols, row), array),
    ensures
        rows::reads(
            event_of(g, query, cols, row),
            array,
            elements_of(asked(g, query, cols, row), array),
        ),
        elements_of(asked(g, query, cols, row), array).len() <= i64::MAX,
        flat_items(elements_of(asked(g, query, cols, row), array)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let items = elements_of(q, array);
    lemma_column_reads(g, query, cols, row, array);
    if items.len() > i64::MAX {
        lemma_element_read(g, query, cols, row, array, i64::MAX as nat);
        assert(x(nth(array, i64::MAX as nat)) == items[i64::MAX as int]);
        assert(there(x(nth(array, i64::MAX as nat))));
    }
    assert forall|i: int| 0 <= i < items.len() implies there(#[trigger] items[i]) && items[i] == x(
        nth(array, i as nat),
    ) by {
        lemma_element_read(g, query, cols, row, array, i as nat);
    }
    lemma_element_read(g, query, cols, row, array, items.len());
}

/// Each is a value that a field holds, and there.
pub(super) open spec fn flat_items(items: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is Map) && !(items[i] is List) && !(
        items[i] is Missing)
}

/// A flat value reads as one with the same elements.
proof fn lemma_one_flat(raw: Value)
    requires
        flat_value(raw),
    ensures
        flat_items(held(raw)),
        opentide_semantics::value::one(raw) is Missing <==> raw is Missing,
        !(raw is Missing) ==> items_of_value(opentide_semantics::value::one(raw)) == items_of_value(
            raw,
        ),
{
    reveal_with_fuel(opentide_semantics::value::one, 3);
    if let Value::List(items) = raw {
        if items.len() == 1 {
            assert(!(items[0] is List) && !(items[0] is Missing));
            assert(items_of_value(items[0]) =~= items);
        }
    }
}

/// What the field of an element of such a row holds.
pub(super) proof fn lemma_element_read(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    i: nat,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
    ensures
        event_of(g, query, cols, row)(nth(array, i)) == if i < elements_of(
            asked(g, query, cols, row),
            array,
        ).len() && i <= i64::MAX {
            elements_of(asked(g, query, cols, row), array)[i as int]
        } else {
            Value::Missing
        },
{
    let q = asked(g, query, cols, row);
    let name = nth(array, i);
    let c = list_column(array);
    let raw = value_at(row, c);
    lemma_element_name(array, i);
    assert(flat_value(raw)) by {
        lemma_column_of_the_name(array);
    }
    lemma_column_reads(g, query, cols, row, array);
    let items = held(raw);
    assert(cols.elements == Map::<Text, Text>::empty());
    assert(list_of(q, name) == Some(array));
    lemma_lists(g, query, cols, row, array);
    if i <= i64::MAX {
        assert(field(q, name) == item(q, array, i));
        let at = Value::Int(i as int);
        reveal_with_fuel(opentide_semantics::value::one, 2);
        assert(opentide_semantics::value::one(at) == at);
        if i < items.len() {
            assert(get(raw, at) == items[i as int]);
            lemma_flat_one(items[i as int]);
        } else {
            assert(get(raw, at) is Missing);
        }
    }
}

/// The event of such a row is what the meaning asks behind the one before.
proof fn lemma_filter_gives(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        list_set(
            row,
            new,
            to,
            Value::List(
                elements_of(asked(g, query, cols, row), array).filter(
                    holds_for(asked(g, query, cols, row), var, function, depth + 1),
                ),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            filter_does(query, cols, depth, array, var, to, function)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let items = elements_of(q, array);
    let hold = holds_for(q, var, function, depth + 1);
    let kept = items.filter(hold);
    let v = Value::List(kept);
    lemma_column_reads(g, query, cols, row, array);
    assert(flat_value(v)) by {
        assert forall|i: int| 0 <= i < kept.len() implies !(#[trigger] kept[i] is Map) && !(
        kept[i] is List) && !(kept[i] is Missing) by {
            assert(kept.contains(kept[i]));
            items.lemma_filter_contains_rev(hold, kept[i]);
        }
    }
    lemma_still_sound(g, query, cols, row, new, to, v);
    let does = filter_does(query, cols, depth, array, var, to, function);
    if unnumbered(x, array) {
        assert(does(g, x, y));
    } else {
        lemma_reads_column(g, query, cols, row, array);
        items.lemma_filter_len(hold);
        assert(holds_parts(v, kept));
        lemma_parts_set(g, query, cols, row, new, to, v, kept);
        let parted = choose|parted: Event| #[trigger]
            parts_written(x, parted, to, kept) && alike(parted, y);
        let stays = choose|stays: bool|
            forall|name: Text|
                name != to + seq!['[', ']'] ==> #[trigger] parted(name) == (#[trigger] written(
                    x,
                    to,
                    0,
                    kept,
                    stays,
                ))(name);
        let wrote = written(x, to, 0, kept, stays);
        let e = |e: Event| passes_condition(bound(q, var, e(var)), function, depth + 1);
        assert(passing_of(x, items, var, e) =~= kept) by {
            assert((|v: Value| e(set(x, var, v))) =~= hold) by {
                assert forall|v: Value| #[trigger] e(set(x, var, v)) == hold(v) by {
                    assert(set(x, var, v)(var) == v);
                }
            }
        }
        assert(rows::array_filter(rows_asked(g), x, array, var, e, to, wrote));
        assert(but_for_the_name(wrote, parted, to));
        assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
        assert(does(g, x, parted));
    }
}

/// Whether a filter has no regular expression ([`capture_free`]).
spec fn no_step_writes(steps: Seq<Step>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> plain_test(#[trigger] steps[i])
}

} // verus!

/// Whether a filter has no regular expression.
#[verus_spec(r =>
    requires
        depth <= DEPTH,
    ensures
        r ==> capture_free(*filter, depth as nat),
    decreases DEPTH - depth,
)]
fn without_regex(filter: &Filter, depth: usize) -> bool {
    if depth >= DEPTH {
        return false;
    }
    match &filter.is {
        Asks::And(of) | Asks::Or(of) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    depth < DEPTH,
                    i <= of@.len(),
                    forall|j: int| 0 <= j < i ==> capture_free(#[trigger] of@[j], depth as nat + 1),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                if !without_regex(&of[i], depth + 1) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Asks::Not(of) => without_regex(of, depth + 1),
        Asks::Field(c) => !matches!(c.value, Operand::Regex(_)),
        Asks::Free(o) => !matches!(o, Operand::Regex(_)),
        Asks::Bool(_) => true,
        _ => false,
    }
}

/// Whether a stage of a function is a test that writes no field.
#[verus_spec(r => ensures r ==> plain_test(*step))]
fn writes_none(step: &Step) -> bool {
    match &step.is {
        Written::Filter(filter) => without_regex(filter, 0),
        Written::Call(call) | Written::Not(call) => {
            filters(call.name.as_str()) && call.name.as_str() != "regex"
        }
        _ => false,
    }
}

/// Whether the function is one of tests that the meaning reads.
#[verus_spec(r => ensures r ==> read_test(*function))]
fn of_tests(function: &Arg) -> bool {
    let Given::Expr(expr) = &function.is else {
        return false;
    };
    match &expr.is {
        Kind::Subquery(Some(pipeline)) => {
            let steps = pipeline.steps.as_slice();
            let n = steps.len();
            if n == 0
                || !matches!(
                    &steps[n - 1].is,
                    Written::Filter(_) | Written::Call(_) | Written::Not(_)
                )
            {
                return false;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == steps@.len(),
                    n > 0,
                    i <= n - 1,
                    no_step_writes(steps@, i as int),
                decreases n - i,
            ))]
            while i < n - 1 {
                if !writes_none(&steps[i]) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Kind::Call(call) => filters(call.name.as_str()),
        _ => false,
    }
}

/// The array, the name of an element, the output array and the function of a call of this
/// form.
#[verus_spec(r =>
    ensures
        r matches Some((array, var, to, function)) ==> filter_args(*call) == Some((array@, var@, to@, *function))
            && var@.len() > 0,
)]
fn filter_asked(call: &Call) -> Option<(String, String, String, &Arg)> {
    let parameters = ["array", "asArray", "function", "var"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let array = given(call, "array")?;
    let name = flat(text_written(array)?.as_str())?;
    let function = given(call, "function")?;
    if !of_tests(function) {
        return None;
    }
    let var = bare(text_written(given(call, "var")?)?.as_str());
    if var.as_str().unicode_len() == 0 {
        return None;
    }
    let to = match given(call, "asArray") {
        Some(other) => flat(text_written(other)?.as_str())?,
        None => name.clone(),
    };
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["array"@, "asArray"@, "function"@, "var"@]);
        assert(array_in(*array) == Some(name@));
    }
    Some((name, var, to, function))
}

#[verus_verify]
impl Lowerer<'_> {
    /// `array:filter()` of an array that is one column, where it is proved; else the flow
    /// is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:filter"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)),
            r ==> exists|s: Stage|
                array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn filter_listed(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, var, to, function)) = filter_asked(call) else {
            return false;
        };
        if self.depth >= DEPTH - 1 || !flow.cols.lists.contains(&name) || flow.cols.taken(&var) {
            return false;
        }
        proof_decl! { let ghost (place, cols) = (self.place(flow.cols), flow.cols); }
        // The arguments of the function stand one deeper than the call.
        self.depth += 1;
        let test = self.element_filter(function, &var, &flow.cols);
        self.depth -= 1;
        let Some(test) = test else {
            return false;
        };
        proof_decl! { let ghost passes = test; }
        let settled = Predicate::settle(test);
        proof_decl! { let ghost made = settled; }
        let settled = placed::put(&self.s, settled, at);
        let list = self.elements_of_column(&name, &flow.cols, at);
        proof_decl! { let ghost source = list; }
        let kept = filtered(list, var.as_str(), settled);
        proof_decl! { let ghost called = kept; }
        let kept = term(&self.s, kept, at);
        proof! {
            let depth = old(self).depth as nat;
            let (query, layout) = (self.query@, flow.cols.layout());
            assert forall|w: World, s: Scope| #[trigger] place.sees(asked(ground(w), query, layout, s.row), w, s)
                && sound(ground(w), query, layout, s.row)
                implies worth(w, kept, s, Value::List(elements_of(asked(ground(w), query, layout, s.row), name@).filter(
                    holds_for(asked(ground(w), query, layout, s.row), var@, *function, depth + 1)))) by {
                let g = ground(w);
                let q = asked(g, query, layout, s.row);
                let c = list_column(name@);
                let from = if read(q, c) is Missing { Value::List(Seq::empty()) } else { read(q, c) };
                assert(worth(w, source, s, from));
                let hold = holds_for(q, var@, *function, depth + 1);
                let items = elements_of(q, name@);
                assert(items_of_value(from) =~= items);
                lemma_column_reads(g, query, layout, s.row, name@);
                assert forall|i: int| 0 <= i < items_of_value(from).len() implies true_when(
                    w,
                    settled,
                    s.element(0, var@, #[trigger] items_of_value(from)[i]),
                    hold(items_of_value(from)[i]),
                ) by {
                    let u = items[i];
                    let here = s.element(0, var@, u);
                    assert(one_string(u));
                    assert(crate::told::alike(s, s));
                    assert(true_when(w, passes, here, passes_condition(bound(q, var@, u), *function, depth + 1)));
                    assert forall|p: means::Predicate| #[trigger] says(settled.formal(), p) implies crate::told::tells(w, p, here, hold(u)) by {
                        assert(says(made.formal(), p));
                        let of = *p->Settle_0;
                        assert(says(passes.formal(), of));
                        lemma_settle_tells(w, of, here, hold(u));
                    }
                }
                lemma_kept_worth(w, called, source, var@, settled, s, from, hold);
                assert(worth(w, called, s, Value::List(items.filter(hold))));
            }
        }
        proof_decl! {
            let ghost (query, layout, depth) = (self.query@, flow.cols.layout(), old(self).depth as nat);
            let ghost says: spec_fn(Asked) -> Value = |q: Asked| Value::List(elements_of(q, name@).filter(holds_for(q, var@, *function, depth + 1)));
            let ghost does = filter_does(query, layout, depth, name@, var@, to@, *function);
        }
        proof! {
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger list_set(row, new, to@, says(asked(g, query, layout, row))), sound(g, query, layout, row)]
                sound(g, query, layout, row) && list_set(row, new, to@, says(asked(g, query, layout, row)))
                    implies sound(g, query, list_in(layout, to@), new) && exists|made: Event| #[trigger]
                    does(g, event_of(g, query, layout, row), made) && alike(
                        made,
                        event_of(g, query, list_in(layout, to@), new),
                    ) by {
                lemma_filter_gives(g, query, layout, row, new, depth, name@, var@, to@, *function);
            }
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.list_node(flow, &to, kept, at);
        proof! {
            let layout = cols.layout();
            let s = each_by(filter_does(self.query@, layout, self.depth as nat, name@, var@, to@, *function));
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:filter");
            assert("split"@.len() != "array:filter"@.len());
            assert("splitString"@.len() != "array:filter"@.len());
            assert(array_filter_means(self.query@, layout, *call, self.depth as nat, s));
            assert(array_means(self.query@, layout, *call, self.depth as nat, s, flow.cols.layout()));
        }
        true
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The `map` that sets the list column of an array: `kept` is worth what `says` does of
    /// each row, and a row that has that is what `does` asks behind the one before.
    #[verus_spec(
        with Ghost(says): Ghost<Says>, Ghost(does): Ghost<Does>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            forall|w: World, s: Scope| #[trigger] self.place(old(flow).cols).sees(asked(ground(w), self.query@, old(flow).cols.layout(), s.row), w, s)
                && sound(ground(w), self.query@, old(flow).cols.layout(), s.row)
                ==> worth(w, kept, s, says(asked(ground(w), self.query@, old(flow).cols.layout(), s.row))),
            gives_as(self.query@, old(flow).cols.layout(), to@, says, does),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == list_in(old(flow).cols.layout(), to@),
            final(flow).may() == behind(old(flow).may(), each_by(does)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn list_node(
        &self,
        flow: &mut Flow,
        to: &str,
        kept: crate::form::Term,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (names, cols) = (self.plans(), flow.cols.layout());
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
        }
        flow.cols.set_list(to);
        let column = listed(to);
        proof_decl! { let ghost of = seq![(column, kept)]; }
        let set = vec![(column, kept)];
        proof! { assert(set@ =~= of); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            let c = list_column(to@);
            let t = flow.shape(query);
            let values: spec_fn(Asked) -> Seq<Value> = |q: Asked| seq![says(q)];
            let none = Seq::<Text>::empty();
            assert(all_own(start.cols.kept().1));
            assert(t.cols == list_in(s.cols, to@));
            assert forall|p: means::Plan| #[trigger] says_plan(node.formal(), p) implies says_map(p, under, of, None, none) by {
                lemma_sets(node.formal(), under, of, p);
            }
            assert forall|k: int| 0 <= k < of.len() implies worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of[k]).1,
                nth_of(values, k),
            ) by {
                assert(k == 0);
                assert forall|w: World, here: Scope|
                    has_plans(w, names) && #[trigger] sound(ground(w), s.query, s.cols, here.row)
                        implies #[trigger] worth(w, of[k].1, here, nth_of(values, k)(asked(ground(w), s.query, s.cols, here.row))) by {
                    let q = asked(ground(w), s.query, s.cols, here.row);
                    assert(q.env == w.env);
                    assert((Place { query, cols }).sees(q, w, here));
                    assert(worth(w, kept, here, says(q)));
                }
            }
            lemma_column_of_the_name(to@);
            lemma_by_keys(start.cols.kept().1, false);
            let keys = columns(start.cols.kept().1);
            assert(!keys.contains(c)) by {
                if keys.contains(c) {
                    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == c;
                    assert(own(start.cols.kept().1[i].0));
                }
            }
            assert(does_as(s, t, of, None, none, names, values, does)) by {
                assert forall|w: World, row: Record, new: Record|
                    #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
                    has_plans(w, names) && fit(ground(w), s, row) && is_behind(
                        row,
                        new,
                        of,
                        values(asked(ground(w), s.query, s.cols, row)),
                        None,
                        none,
                    ) implies fit(ground(w), t, new) && changes(
                        ground(w),
                        does,
                        event_of(ground(w), s.query, s.cols, row),
                        event_of(ground(w), t.query, t.cols, new),
                    ) by {
                    let g = ground(w);
                    let q = asked(g, query, cols, row);
                    assert((s.also)(g, row));
                    assert(sound(g, query, cols, row));
                    lemma_one_column(row, new, of, to@, says(q));
                    assert(sound(g, query, list_in(cols, to@), new));
                    assert(all_there(start.cols.kept().0, row));
                    assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies !(value_at(new, column_of(n)) is Missing) by {
                        assert(start.cols.kept().0.contains(n) && n != to@ + seq!['[', ']']);
                        lemma_columns_apart(n, to@ + seq!['[', ']']);
                    }
                    assert(all_there(flow.cols.kept().0, new));
                }
                assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
                    #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
                    {
                        &&& has_plans(w, names)
                        &&& fit(ground(w), s, a)
                        &&& fit(ground(w), s, b)
                        &&& is_behind(a, x, of, values(asked(ground(w), s.query, s.cols, a)), None, none)
                        &&& is_behind(b, y, of, values(asked(ground(w), s.query, s.cols, b)), None, none)
                    } implies (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b) by {
                    lemma_one_column(a, x, of, to@, says(asked(ground(w), s.query, s.cols, a)));
                    lemma_one_column(b, y, of, to@, says(asked(ground(w), s.query, s.cols, b)));
                    assert forall|k: Text| #[trigger] keys.contains(k) implies value_at(x, k) == value_at(a, k)
                        && value_at(y, k) == value_at(b, k) by {}
                }
            }
            lemma_mapped(node.formal(), under, of, None, none, names, s, t, was, values, does);
            lemma_behind_closed(was, each_by(does));
            flow.said@ = behind(was, each_by(does));
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, behind(was, each_by(does)));
        }
    }
}

verus! {

/// Whether a row that has what `says` does in the list column of `to` is one of the flow
/// behind, and what `does` asks behind the one before.
pub(super) open spec fn gives_as(
    query: Text,
    cols: Layout,
    to: Text,
    says: spec_fn(Asked) -> Value,
    does: spec_fn(Ground, Event, Event) -> bool,
) -> bool {
    forall|g: Ground, row: Record, new: Record|
        #![trigger list_set(row, new, to, says(asked(g, query, cols, row))), sound(g, query, cols, row)]
        sound(g, query, cols, row) && list_set(row, new, to, says(asked(g, query, cols, row)))
            ==> sound(g, query, list_in(cols, to), new) && exists|made: Event| #[trigger]
            does(g, event_of(g, query, cols, row), made) && alike(
                made,
                event_of(g, query, list_in(cols, to), new),
            )
}

} // verus!

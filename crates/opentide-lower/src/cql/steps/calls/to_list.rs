//! `splitString()` without an `index`: a list, which `split()` may take apart. A `map` sets the
//! array's list column to the parts of the field's text. Every other form, and an array that
//! already is one column, is a box.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
use vstd::prelude::*;

use super::super::super::names::{bare, listed};
use super::super::super::steps::written::{each_once, given, text_written};
use super::super::super::values::plain_pattern;
use super::super::super::{Flow, Lowerer};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
use crate::placed::{plain_term, term};
#[cfg(verus_keep_ghost)]
use crate::words::BoxRows;

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::edits::parts::{lemma_split_out, parts_of};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::split_written::{
    holds_parts, lemma_column_of_the_name, lemma_others, lemma_parts_set, lemma_still_sound,
    list_set,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_columns_apart, list_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::nth;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{does_as, is_behind, lemma_mapped, lemma_sets};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{last_of, says_map, then_holds};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::named::lemma_kept_all;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{all_own, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    Shape, alike, all_alike, asked, behind, changes, each_by, event_of, fit, is_row, sound,
    worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::texts::written_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::values::{field_value, plain_text, split_string_parts};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, args_of, argument, column_of, field, list_column, unticked,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::Place;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::lemma_field_seen;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{array_means, but_for_the_array, parts_written};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    split_string_args, split_string_gives, split_string_means,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::zero_or_one;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{each_zero_or_one, row_asked};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::boxes::left_open;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::written;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, nth as element};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_all, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::own;

verus! {

/// The call of `split` of a value and a text is the parts of the value.
#[verifier::spinoff_prover]
proof fn lemma_cut_worth(w: World, cut: Term, args: Seq<Term>, s: Scope, v: Value, by: Text)
    requires
        made_call(cut, means::Function::Split, args),
        args.len() == 2,
        super::super::super::seen::one_string(v),
        worth(w, args[0], s, v),
        worth(w, args[1], s, Value::Str(by)),
    ensures
        worth(w, cut, s, parts_of(v, by)),
{
    let values = seq![v, Value::Str(by)];
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        s,
        values[i],
    ) by {}
    lemma_split_out(w.env, v, by);
    lemma_call_worth(w, cut, means::Function::Split, args, s, values, parts_of(v, by));
}

/// What a call of this form reads: the field, and the text between its parts.
spec fn reads_as(call: Call, from: Text, by: Text) -> bool {
    &&& written_of(args_of(call), "by"@) matches Some(w) && plain_text(w) == Some(by)
    &&& match argument(args_of(call), "field"@) {
        None => from == "@rawstring"@,
        Some(arg) => arg_written(arg) matches Some(raw) && from == unticked(raw),
    }
}

/// The parts that the meaning takes of a field's text are the ones that the module cuts, or
/// are not said.
proof fn lemma_meant_parts(q: Asked, call: Call, from: Text, by: Text)
    requires
        reads_as(call, from, by),
    ensures
        split_string_parts(q, args_of(call)) matches Some(Value::List(items)) ==> parts_of(
            field(q, from),
            by,
        ) == Value::List(items),
        split_string_parts(q, args_of(call)) matches Some(Value::Missing) ==> parts_of(
            field(q, from),
            by,
        ) is Missing,
{
}

/// A `map` of the one column of an array sets that column alone.
proof fn lemma_one_column(row: Record, new: Record, of: Seq<(String, Term)>, to: Text, v: Value)
    requires
        of.len() == 1,
        of[0].0@ == list_column(to),
        is_behind(row, new, of, seq![v], None, Seq::empty()),
    ensures
        list_set(row, new, to, v),
{
    let set = of.map_values(|one: (String, Term)| one.0@);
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

/// An event with the parts that the module cuts is what the meaning gives of the one before.
proof fn lemma_gives(
    g: Ground,
    query: Text,
    cols: Layout,
    call: Call,
    from: Text,
    by: Text,
    to: Text,
    x: Event,
    made: Event,
    q: Asked,
    cut: Seq<Value>,
)
    requires
        reads_as(call, from, by),
        row_asked(g, query, cols, x, q),
        cut == (match parts_of(field(q, from), by) {
            Value::List(items) => items,
            _ => Seq::empty(),
        }),
        cut.len() <= i64::MAX,
        parts_written(x, made, to, cut),
    ensures
        split_string_gives(query, cols, call, to)(g, x, Some(made)),
{
    lemma_meant_parts(q, call, from, by);
    let stays = choose|stays: bool|
        forall|name: Text|
            name != to + seq!['[', ']'] ==> #[trigger] made(name) == (#[trigger] written(
                x,
                to,
                0,
                cut,
                stays,
            ))(name);
    assert forall|name: Text|
        name.len() > 0 && name != to + seq!['[', ']'] && !(exists|i: nat|
            name == #[trigger] element(to, i)) implies #[trigger] made(name) == x(name) by {
        assert(made(name) == written(x, to, 0, cut, stays)(name));
        assert forall|i: nat| name != #[trigger] element(to, 0 + i) by {
            assert(element(to, 0 + i) == element(to, i));
        }
    }
    assert(but_for_the_array(x, made, to));
}

} // verus!

/// The field, the text between the parts and the array of a call of this form.
#[verus_spec(r =>
    ensures
        r matches Some((from, by, to)) ==> split_string_args(*call) == Some(to@)
            && reads_as(*call, from@, by@),
)]
fn split_list_asked(call: &Call) -> Option<(String, String, String)> {
    let parameters = ["as", "by", "field"];
    if call.stray || !each_once(call, &parameters) || given(call, "index").is_some() {
        return None;
    }
    let by = plain_pattern(given(call, "by")?.literal()?.as_str())?;
    let from = match given(call, "field") {
        // Backticks quote a name and are no part of it.
        Some(field) => bare(field.literal()?.as_str()),
        None => "@rawstring".to_owned(),
    };
    let to = match given(call, "as") {
        Some(name) => bare(text_written(name)?.as_str()),
        None => "_splitstring".to_owned(),
    };
    if to.as_str().unicode_len() == 0 {
        return None;
    }
    proof! {
        reveal_strlit("_splitstring");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["as"@, "by"@, "field"@]);
    }
    Some((from, by, to))
}

#[verus_verify]
impl Lowerer<'_> {
    /// `splitString()` without an `index`.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "splitString"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(super) fn split_list_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (was, before) = (flow.may(), flow.cols.layout());
        }
        if let Some((from, by, to)) = split_list_asked(call) {
            // The page does not say whether the elements past those written stay.
            if !flow.cols.lists.contains(&to) {
                self.split_list_map(call, flow, &from, &by, &to, at);
                proof! {
                    let s = each_zero_or_one(split_string_gives(self.query@, before, *call, to@));
                    reveal_strlit("split");
                    reveal_strlit("splitString");
                    assert("split"@.len() != "splitString"@.len());
                    assert(split_string_means(self.query@, before, *call, s));
                    assert(array_means(self.query@, before, *call, self.depth as nat, s, flow.cols.layout()));
                }
                return;
            }
        }
        self.box_call(call, flow, at);
        proof! {
            let (name, rows, fields) = choose|name: Text, rows: BoxRows, fields: Option<Set<Text>>|
                flow.may() == behind(was, #[trigger] left_open(name, rows, fields));
            let s = left_open(name, rows, fields);
            assert(is_box(s));
            lemma_behind_closed(was, s);
        }
    }

    /// The `map` of [`Lowerer::split_list_entry`].
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            reads_as(*call, from@, by@),
            to@.len() > 0,
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == list_in(old(flow).cols.layout(), to@),
            final(flow).may() == behind(
                old(flow).may(),
                each_zero_or_one(split_string_gives(self.query@, old(flow).cols.layout(), *call, to@)),
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only its proof reads `call`")
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof")]
    fn split_list_map(
        &self,
        call: &Call,
        flow: &mut Flow,
        from: &str,
        by: &str,
        to: &str,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, names, cols) = (self.plans(), self.plans(), flow.cols.layout());
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
        }
        let parts = self.split_term(from, by, &flow.cols, at);
        flow.cols.set_list(to);
        let column = listed(to);
        proof_decl! { let ghost of = seq![(column, parts)]; }
        let set = vec![(column, parts)];
        proof! { assert(set@ =~= of); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            let c = list_column(to@);
            let t = flow.shape(query);
            let gives = split_string_gives(query, cols, *call, to@);
            let does = |g: Ground, x: Event, y: Event| gives(g, x, Some(y));
            let says: spec_fn(Asked) -> Value = |q: Asked| parts_of(field(q, from@), by@);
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
                nth(values, k),
            ) by {
                assert(k == 0);
                assert forall|w: World, here: Scope|
                    has_plans(w, names) && #[trigger] sound(ground(w), s.query, s.cols, here.row)
                        implies #[trigger] worth(w, of[k].1, here, nth(values, k)(asked(ground(w), s.query, s.cols, here.row))) by {
                    let q = asked(ground(w), s.query, s.cols, here.row);
                    assert(q.env == w.env);
                    assert((Place { query, cols }).sees(q, w, here));
                    assert(worth(w, parts, here, says(q)));
                }
            }
            lemma_columns_apart(to@, to@);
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
                    let v = says(q);
                    assert(q.env == w.env);
                    lemma_one_column(row, new, of, to@, v);
                    let cut = match v {
                        Value::List(items) => items,
                        _ => Seq::empty(),
                    };
                    assert(holds_parts(v, cut));
                    let x = event_of(g, query, cols, row);
                    assert(is_row(g, q, x) && row_asked(g, query, cols, x, q));
                    lemma_meant_parts(q, *call, from@, by@);
                    assert(all_there(start.cols.kept().0, row));
                    assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies !(value_at(new, column_of(n)) is Missing) by {
                        assert(start.cols.kept().0.contains(n) && n != to@ + seq!['[', ']']);
                        lemma_columns_apart(n, to@ + seq!['[', ']']);
                    }
                    assert(all_there(flow.cols.kept().0, new));
                    if cut.len() <= i64::MAX {
                        lemma_parts_set(g, query, cols, row, new, to@, v, cut);
                        let made = choose|made: Event| #[trigger]
                            parts_written(x, made, to@, cut) && alike(made, event_of(g, query, t.cols, new));
                        lemma_gives(g, query, cols, *call, from@, by@, to@, x, made, q, cut);
                        assert(does(g, x, made));
                    } else {
                        lemma_still_sound(g, query, cols, row, new, to@, v);
                        let y = event_of(g, query, t.cols, new);
                        let made = |name: Text| if name.len() == 0 { x(name) } else { y(name) };
                        lemma_others(g, query, cols, row, new, to@, v);
                        assert(but_for_the_array(x, made, to@));
                        assert(gives(g, x, Some(made)));
                        assert(alike(made, y));
                        assert(does(g, x, made));
                    }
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
            let stage = each_zero_or_one(gives);
            let narrow = behind(was, each_by(does));
            let wide = behind(was, stage);
            assert forall|g: Ground, a: Events| #[trigger] narrow(g, a) implies wide(g, a) by {
                let (first, made) = choose|first: Events, made: Events| #[trigger]
                    was(g, first) && #[trigger] each_by(does)(g, first, made) && all_alike(made, a);
                let some = made.map_values(|e: Event| Some(e));
                lemma_kept_all(made);
                let each = |x: Event, y: Option<Event>| gives(g, x, y);
                assert forall|i: int| 0 <= i < first.len() implies each(first[i], #[trigger] some[i]) by {
                    assert(does(g, first[i], made[i]));
                }
                assert(zero_or_one(first, each, made));
                assert(stage(g, first, made));
            }
            lemma_weaker(node.formal(), names, t, narrow, wide);
            lemma_behind_closed(was, stage);
            flow.said@ = wide;
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, wide);
        }
    }

    /// The parts of the text of a field, cut at another text.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                ==> worth(w, r, s, parts_of(field(q, from@), by@)),
    )]
    fn split_term(
        &self,
        from: &str,
        by: &str,
        cols: &super::super::super::Columns,
        at: ByteSpan,
    ) -> Term {
        let read = self.read(from, cols, at).0;
        let by_text = Term::text(by);
        proof_decl! { let ghost written = by_text; }
        let by_term = plain_term(&self.s, by_text, at);
        proof_decl! { let ghost first = seq![read, by_term]; }
        proof! { reveal_strlit("split"); reveal_strlit("get"); reveal_strlit("join"); reveal_strlit("size"); reveal_strlit("list"); }
        let parts = plain_call("split", vec![read, by_term]);
        proof_decl! { let ghost cut = parts; }
        let r = term(&self.s, parts, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies worth(w, r, s, parts_of(field(q, from@), by@)) by {
                lemma_field_seen(self.place(*cols), q, w, s, from@);
                lemma_text_worth(w, written, s, by@);
                lemma_cut_worth(w, cut, first, s, field(q, from@), by@);
            }
        }
        r
    }
}

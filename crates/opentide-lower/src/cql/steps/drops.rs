//! What a stage takes away: fields of the query's, and columns of the module's own.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

use crate::esql::value::stored;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;

#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::flow::drops::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::{array_of, lemma_seen, seen};
#[cfg(verus_keep_ghost)]
use super::super::flow::maps::{lemma_drops, says_map};
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::{columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, Shape, alike, changes, each_by, event_of, fit, sound};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, args_of, argument, column_of, items_of};
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
use super::super::names::{bare, has_char};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, rows};
use super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

/// The field that an argument names; none where it names none, or is a pattern.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> name_in(*arg) == Some(name@),
)]
fn field_written(arg: &Arg) -> Option<String> {
    let text = match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Text(of) | Kind::Number(of) | Kind::Signed(of) | Kind::Name(of) => of,
            Kind::Bool(_, of) => of,
            _ => return None,
        },
        Given::Word(_, of) => of,
        _ => return None,
    };
    if has_char(text.as_str(), '*') {
        return None;
    }
    Some(bare(text.as_str()))
}

/// The names written for a parameter that takes several; none where one of them is no
/// name, or is a pattern.
#[verus_spec(r =>
    ensures
        r matches Some(names) ==> names_given(args_of(*call), parameter@) == Some(texts_of(names@)),
)]
fn names_written(call: &Call, parameter: &str) -> Option<Vec<String>> {
    proof_decl! { let ghost args = args_of(*call); }
    let mut names = Vec::new();
    let mut next = 0;
    proof! {
        assert(args.take(0) =~= Seq::empty());
        assert(texts_of(names@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            args == args_of(*call),
            names_of_items(items_given(args.take(next as int), parameter@), texts_of(names@)),
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        proof_decl! { let ghost less = items_given(args.take(next as int), parameter@); }
        proof! {
            assert(args.take(next + 1).drop_last() =~= args.take(next as int));
            assert(args.take(next + 1).last() == args[next as int]);
        }
        let (of, arg) = &call.args[next];
        if of.as_str() == parameter {
            let items = match &arg.is {
                Given::Expr(x) => match &x.is {
                    Kind::Array(items) => Some(items),
                    _ => None,
                },
                _ => None,
            };
            match items {
                Some(items) => {
                    let mut at = 0;
                    proof! { assert(less + items@.take(0) =~= less); }
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            at <= items@.len(),
                            names_of_items(less + items@.take(at as int), texts_of(names@)),
                        decreases items@.len() - at,
                    ))]
                    while at < items.len() {
                        let name = field_written(&items[at])?;
                        proof_decl! { let ghost was = names@; }
                        names.push(name);
                        proof! {
                            assert(less + items@.take(at + 1) =~= (less + items@.take(at as int)).push(items@[at as int]));
                            assert(texts_of(names@) =~= texts_of(was).push(name@));
                        }
                        at += 1;
                    }
                    proof! {
                        assert(items@.take(at as int) =~= items@);
                        assert(items_of(args[next as int].1) == items@);
                    }
                }
                None => {
                    let name = field_written(arg)?;
                    proof_decl! { let ghost was = names@; }
                    names.push(name);
                    proof! {
                        assert(items_of(args[next as int].1) =~= seq![*arg]);
                        assert(less + seq![*arg] =~= less.push(*arg));
                        assert(texts_of(names@) =~= texts_of(was).push(name@));
                    }
                }
            }
        }
        next += 1;
    }
    proof! {
        assert(args.take(next as int) =~= args);
        lemma_names_given(args, parameter@, texts_of(names@));
    }
    Some(names)
}

/// Whether every argument of a call is of one parameter.
#[verus_spec(r =>
    ensures
        r ==> forall|i: int| 0 <= i < args_of(*call).len() ==> (#[trigger] args_of(*call)[i]).0 == parameter@,
)]
fn all_of(call: &Call, parameter: &str) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            forall|i: int| 0 <= i < next ==> (#[trigger] args_of(*call)[i]).0 == parameter@,
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        if call.args[next].0.as_str() != parameter {
            return false;
        }
        next += 1;
    }
    true
}

#[verus_verify]
impl Lowerer<'_> {
    /// Takes some fields of the query's out of the rows, and some columns of the
    /// module's own, which no field and no order reads.
    #[verus_spec(
        with Ghost(does): Ghost<flow::Does>
        requires
            old(flow).told(self.query@, self.plans()),
            takes(self.plans(), old(flow).shape(self.query@), texts_of(fields@), does),
            forall|i: int| 0 <= i < fields@.len()
                ==> droppable(old(flow).cols.layout(), #[trigger] fields@[i]@),
            forall|i: int| 0 <= i < mine@.len() ==> own((#[trigger] mine@[i])@)
                && !of_the_event(mine@[i]@) && !columns(old(flow).cols.kept().1).contains(mine@[i]@),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), each_by(does)),
            final(flow).cols.layout() == drop_all(old(flow).cols.layout(), texts_of(fields@)),
            final(flow).cols.kept().0
                == old(flow).cols.kept().0.difference(texts_of(fields@).to_set()),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.kept().2 == old(flow).cols.kept().2,
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn forget(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        fields: Vec<String>,
        mut mine: Vec<String>,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost more = mine@;
            let ghost to = texts_of(fields@);
        }
        let mut dropped: Vec<String> = Vec::with_capacity(fields.len());
        let mut next = 0;
        proof! {
            assert(to.take(0) =~= Seq::empty());
            assert(to.take(0).to_set() =~= Set::empty());
            assert(was.cols.kept().0.difference(Set::empty()) =~= was.cols.kept().0);
            assert(texts_of(dropped@) =~= dropped_columns(to.take(0)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= fields@.len(),
                to == texts_of(fields@),
                mine@ == more,
                flow.plan == was.plan,
                flow.said == was.said,
                texts_of(dropped@) == dropped_columns(to.take(next as int)),
                flow.cols.layout() == drop_all(was.cols.layout(), to.take(next as int)),
                flow.cols.kept().0 == was.cols.kept().0.difference(to.take(next as int).to_set()),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
            decreases fields@.len() - next,
        ))]
        while next < fields.len() {
            proof! {
                let i = next as int;
                let (less, all) = (to.take(i), to.take(i + 1));
                assert(all.drop_last() =~= less);
                assert(all =~= less.push(fields@[i]@));
                assert forall|n: Text| #[trigger] all.to_set().contains(n)
                    == (less.to_set().contains(n) || n == fields@[i]@) by {
                    lemma_pushed(less, fields@[i]@, n);
                }
                assert(was.cols.kept().0.difference(all.to_set())
                    =~= was.cols.kept().0.difference(less.to_set()).remove(fields@[i]@));
                assert(dropped_columns(all) =~= dropped_columns(less).push(column_of(fields@[i]@)));
            }
            flow.cols.drop(&fields[next]);
            let column = stored(&fields[next]);
            proof_decl! { let ghost before = dropped@; }
            dropped.push(column);
            proof! { assert(texts_of(dropped@) =~= texts_of(before).push(column@)); }
            next += 1;
        }
        proof! { assert(to.take(next as int) =~= to); }
        proof_decl! { let ghost theirs = dropped@; }
        dropped.append(&mut mine);
        proof! {
            assert(texts_of(dropped@) =~= texts_of(theirs) + texts_of(more));
        }
        if dropped.is_empty() {
            proof! {
                assert(to =~= Seq::empty());
                lemma_drops_nothing(was.plan.formal(), self.plans(), was.shape(self.query@), was.said@, does);
                let made = flow::behind(was.said@, each_by(does));
                flow.said@ = made;
                assert(to.to_set() =~= Set::empty());
                assert(was.cols.kept().0.difference(Set::empty()) =~= was.cols.kept().0);
                assert(flow.shape(self.query@) == was.shape(self.query@));
            }
            return;
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost all = dropped@; }
        let node = input.without(dropped);
        flow.plan = self.placed(node, at);
        proof! {
            let made = flow::behind(was.said@, each_by(does));
            flow.said@ = made;
            let (plans, s) = (self.plans(), was.shape(self.query@));
            let gone = texts_of(all);
            assert forall|p: opentide_semantics::module::Plan| #[trigger]
                says_plan(node.formal(), p) implies says_map(p, input.formal(), Seq::empty(), None, gone) by {
                lemma_drops(node.formal(), input.formal(), all, p);
                assert(all.map_values(|n: String| n@) =~= gone);
            }
            assert forall|c: Text| #[trigger] gone.contains(c)
                == (dropped_columns(to).contains(c) || texts_of(more).contains(c)) by {
                lemma_joined(dropped_columns(to), texts_of(more), c);
            }
            let keys = columns(was.cols.kept().1);
            lemma_by_keys(was.cols.kept().1, false);
            assert forall|i: int| 0 <= i < keys.len() implies own(#[trigger] keys[i]) by {
                assert(keys[i] == was.cols.kept().1[i].0);
            }
            assert forall|i: int| 0 <= i < to.len() implies droppable(s.cols, #[trigger] to[i]) by {
                assert(to[i] == fields@[i]@);
            }
            let ours = texts_of(more);
            assert forall|i: int| 0 <= i < ours.len() implies own(#[trigger] ours[i])
                && !of_the_event(ours[i]) && !keys.contains(ours[i]) by {
                assert(ours[i] == more[i]@);
            }
            let also = flow.shape(self.query@).also;
            assert forall|g: crate::told::plans::Ground, row: Record, new: Record|
                #![trigger (s.also)(g, row), also(g, new)]
                (s.also)(g, row) && (forall|c: Text| #[trigger] value_at(new, c) == if gone.contains(c) {
                    Value::Missing
                } else {
                    value_at(row, c)
                }) implies also(g, new) by {
                lemma_still_there(was.cols.kept().0, to, texts_of(more), gone, row, new);
            }
            lemma_forget_flows(node.formal(), input.formal(), gone, plans, s, also, was.said@, keys, to, ours, does);
            lemma_as_flows(flow.plan.formal(), node.formal(), plans, flow.shape(self.query@), made);
        }
    }
    /// `drop()`. `false` where the call is not lowered, and the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> drop_stage(*call) is Some
                && final(flow).told(final(self).query@, final(self).plans())
                && final(flow).may() == flow::behind(old(flow).may(), drop_stage(*call)->0),
    )]
    pub(in crate::cql) fn dropping(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some(names) = names_written(call, "fields") else {
            return false;
        };
        if names.is_empty() || !all_of(call, "fields") {
            return false;
        }
        // An element of an array that is one column cannot be taken out of it.
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                forall|i: int| 0 <= i < next ==> !in_array(flow.cols.layout(), (#[trigger] names@[i])@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            if flow.cols.in_list(&names[next]) {
                return false;
            }
            next += 1;
        }
        proof_decl! {
            let ghost all = texts_of(names@);
            let ghost cols = flow.cols.layout();
            let ghost does = |g: Ground, x: Event, y: Event|
                y == rows::drop_fields(rows_asked(g), x, gone(all, false));
        }
        let mut dropped: Vec<String> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                all == texts_of(names@),
                cols == flow.cols.layout(),
                *flow == *old(flow),
                self.query == old(self).query,
                self.plans() == old(self).plans(),
                forall|i: int| 0 <= i < names@.len() ==> !in_array(cols, (#[trigger] names@[i])@),
                forall|i: int| 0 <= i < dropped@.len() ==> droppable(cols, #[trigger] dropped@[i]@)
                    && all.contains(dropped@[i]@),
                forall|i: int| 0 <= i < next ==> no_field(cols, (#[trigger] all[i]))
                    || texts_of(dropped@).contains(all[i]),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = &names[next];
            proof! {
                assert(all[next as int] == name@);
                lemma_columns_of_list(flow.cols, name@);
            }
            // The vendor has no field of the name of an array, nor of a name that
            // only begins as an element of one.
            if flow.cols.lists.contains(name) || flow.cols.within(name) {
                self.s
                    .leave_out(at, "an array has no field of its own name to drop");
            } else {
                proof_decl! { let ghost was = dropped@; }
                dropped.push(name.clone());
                proof! {
                    assert(texts_of(dropped@) =~= texts_of(was).push(name@));
                    assert forall|n: Text| texts_of(was).contains(n) implies #[trigger] texts_of(dropped@).contains(n) by {
                        lemma_pushed(texts_of(was), name@, n);
                    }
                    lemma_pushed(texts_of(was), name@, name@);
                }
            }
            next += 1;
        }
        proof! {
            assert(drop_stage(*call) == Some(each_by(does))) by {
                lemma_drop_read(*call, all);
            }
            lemma_takes_dropped(self.plans(), flow.shape(self.query@), all, texts_of(dropped@), does);
            assert forall|i: int| 0 <= i < dropped@.len() implies droppable(cols, #[trigger] dropped@[i]@) by {}
        }
        proof_with! { Ghost(does) }
        self.forget(flow, at, dropped, Vec::new());
        true
    }
}

verus! {

/// The names of the items given, one by one.
spec fn names_of_items(items: Seq<Arg>, names: Seq<Text>) -> bool {
    &&& items.len() == names.len()
    &&& forall|i: int| 0 <= i < items.len() ==> name_in(#[trigger] items[i]) == Some(names[i])
}

proof fn lemma_names_given(args: Seq<(Text, Arg)>, parameter: Text, names: Seq<Text>)
    requires
        names_of_items(items_given(args, parameter), names),
    ensures
        names_given(args, parameter) == Some(names),
{
    let items = items_given(args, parameter);
    assert forall|i: int| 0 <= i < items.len() implies name_in(#[trigger] items[i]) is Some by {}
    assert(Seq::new(items.len(), |i: int| name_in(items[i])->0) =~= names);
}

/// What `drop()` of these names is read as, where `fields` alone are given.
proof fn lemma_drop_read(call: Call, named: Seq<Text>)
    requires
        names_given(args_of(call), "fields"@) == Some(named),
        named.len() > 0,
        forall|i: int|
            0 <= i < args_of(call).len() ==> (#[trigger] args_of(call)[i]).0 == "fields"@,
    ensures
        drop_stage(call) == Some(
            each_by(
                |g: Ground, x: Event, y: Event|
                    y == rows::drop_fields(rows_asked(g), x, gone(named, false)),
            ),
        ),
{
    let args = args_of(call);
    reveal_strlit("fields");
    reveal_strlit("mode");
    lemma_no_argument(args, "mode"@);
    assert(of_parameters(args, seq!["fields"@, "mode"@])) by {
        assert forall|i: int| 0 <= i < args.len() implies seq!["fields"@, "mode"@].contains(
            (#[trigger] args[i]).0,
        ) by {
            assert(seq!["fields"@, "mode"@][0] == "fields"@);
        }
    }
}

/// Where no argument is of a parameter, it has none.
proof fn lemma_no_argument(args: Seq<(Text, Arg)>, name: Text)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0 != name,
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 != name by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_no_argument(rest, name);
    }
}

/// An element of an array that is one column: what its name has before the last `[`
/// is that array, and it ends with `]`.
spec fn in_array(cols: Layout, name: Text) -> bool {
    name.len() > 0 && name.last() == ']' && array_of(cols, name) is Some
}

/// A name that no event of a flow has a field of: that of an array that is one column,
/// or one that only begins as an element of it.
spec fn no_field(cols: Layout, name: Text) -> bool {
    (cols.lists.contains(column_of(name)) && array_of(cols, name) is None) || (array_of(
        cols,
        name,
    ) is Some && !(name.len() > 0 && name.last() == ']'))
}

/// The names of the lists, as their columns.
proof fn lemma_columns_of_list(cols: super::super::Columns, name: Text)
    ensures
        cols.layout().lists.contains(column_of(name)) == cols.lists_named().contains(name),
{
    super::super::lemma_columns_of(cols.lists_named(), name);
}

/// Taking the others away takes these away too: no event has a field of the rest.
proof fn lemma_takes_dropped(
    names: Names,
    s: Shape,
    all: Seq<Text>,
    dropped: Seq<Text>,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        does == (|g: Ground, x: Event, y: Event|
            y == rows::drop_fields(rows_asked(g), x, gone(all, false))),
        forall|i: int| 0 <= i < dropped.len() ==> all.contains(#[trigger] dropped[i]),
        forall|i: int|
            0 <= i < all.len() ==> no_field(s.cols, #[trigger] all[i]) || dropped.contains(all[i]),
    ensures
        takes(names, s, dropped, does),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies changes(
        ground(w),
        does,
        event_of(ground(w), s.query, s.cols, row),
        without(event_of(ground(w), s.query, s.cols, row), dropped),
    ) by {
        let g = ground(w);
        let was = event_of(g, s.query, s.cols, row);
        let made = rows::drop_fields(rows_asked(g), was, gone(all, false));
        assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == without(was, dropped)(
            n,
        ) by {
            if all.contains(n) && !dropped.contains(n) {
                let i = choose|i: int| 0 <= i < all.len() && all[i] == n;
                assert(no_field(s.cols, all[i]));
                lemma_no_field(g, s.query, s.cols, row, n);
            }
            if dropped.contains(n) {
                let i = choose|i: int| 0 <= i < dropped.len() && dropped[i] == n;
                assert(all.contains(dropped[i]));
            }
        }
        assert(does(g, was, made));
        assert(alike(made, without(was, dropped)));
    }
}

/// Such a name holds nothing.
proof fn lemma_no_field(g: Ground, query: Text, cols: Layout, row: Record, name: Text)
    requires
        sound(g, query, cols, row),
        no_field(cols, name),
        name.len() > 0,
    ensures
        event_of(g, query, cols, row)(name) is Missing,
{
    lemma_seen(g, query, cols, row);
    assert(event_of(g, query, cols, row)(name) == seen(cols, row, name));
}

/// What one sequence behind another has.
proof fn lemma_joined<A>(a: Seq<A>, b: Seq<A>, x: A)
    ensures
        (a + b).contains(x) == (a.contains(x) || b.contains(x)),
{
    let all = a + b;
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert(all[i] == x);
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert(all[a.len() + i] == x);
    }
    if all.contains(x) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
        if i < a.len() {
            assert(a[i] == x);
        } else {
            assert(b[i - a.len()] == x);
        }
    }
}

/// The fields that every row had, but for those that went, are there still.
proof fn lemma_still_there(
    present: Set<Text>,
    fields: Seq<Text>,
    mine: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
    new: Record,
)
    requires
        super::super::all_there(present, row),
        forall|c: Text| #[trigger]
            gone.contains(c) == (dropped_columns(fields).contains(c) || mine.contains(c)),
        forall|i: int| 0 <= i < mine.len() ==> own(#[trigger] mine[i]),
        forall|c: Text| #[trigger]
            value_at(new, c) == if gone.contains(c) {
                Value::Missing
            } else {
                value_at(row, c)
            },
    ensures
        super::super::all_there(present.difference(fields.to_set()), new),
{
    let left = present.difference(fields.to_set());
    assert forall|name: Text| #[trigger] left.contains(name) implies !(value_at(
        new,
        column_of(name),
    ) is Missing) by {
        let c = column_of(name);
        lemma_columns_apart(name, name);
        assert(present.contains(name) && !fields.contains(name));
        assert(!gone.contains(c)) by {
            if dropped_columns(fields).contains(c) {
                let i = choose|i: int|
                    0 <= i < dropped_columns(fields).len() && dropped_columns(fields)[i] == c;
                lemma_columns_apart(fields[i], name);
            }
            if mine.contains(c) {
                let i = choose|i: int| 0 <= i < mine.len() && mine[i] == c;
                assert(own(mine[i]));
            }
        }
    }
}

} // verus!

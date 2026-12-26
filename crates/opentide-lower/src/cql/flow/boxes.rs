//! A box over a flow: what may come out of it, by what is known of its rows.
//!
//! A box that answers for each row gives that row again, with the columns it may write
//! set from the answer, or none where it may leave a row out. One that answers all at
//! once gives any rows. What the vendor answers is taken for granted only so far as
//! [`vendors`](super::vendors) says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Ask, Fate, Reply, Scope, Stop, Table, Tuple, each, each_row, is_order,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::value_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, added, answered, arguments, present_rows, reply, said_of_all, said_of_one, table,
    tables, term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, holds, listed, one, over, own, place, value_at,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{BoxRows, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed, Plan, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{box_node_says, is_node, lemma_box_says};
#[cfg(verus_keep_ghost)]
use crate::made::{arguments_say, box_says, each as listed_json, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_each;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};

#[cfg(verus_keep_ghost)]
use super::super::Kept;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::boxes::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_columns_apart, lemma_own_columns, set_in};
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_seen, seems, seen, sets_in};
#[cfg(verus_keep_ghost)]
use super::orders::*;
#[cfg(verus_keep_ghost)]
use super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::ways::{all_own, by_keys, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- Arguments
/// Whether no argument of a box stops a row or a run, wherever it is asked.
pub open spec fn never_stop(names: Names, args: Seq<Argument>) -> bool {
    forall|w: World, here: Scope, xs: Seq<means::Argument>|
        has_plans(w, names) && arguments_say(args, xs) ==> #[trigger] arguments(w, xs, here) is Ok
}

/// The text of a stage as the one argument of its box stops nothing.
pub proof fn lemma_a_text(names: Names, args: Seq<Argument>, text: Text)
    requires
        args.len() == 1,
        args[0] matches Argument::Of(t) && crate::made::plainly(t.formal()) && forall|
            x: means::Term,
        | #[trigger]
            says_term(t.formal(), x) ==> x == means::Term::Const(Value::Str(text)),
    ensures
        never_stop(names, args),
{
    assert forall|w: World, here: Scope, xs: Seq<means::Argument>|
        has_plans(w, names) && arguments_say(args, xs) implies #[trigger] arguments(
        w,
        xs,
        here,
    ) is Ok by {
        reveal(arguments);
        reveal(term);
        assert(crate::made::argument_says(args[0], xs[0]));
        assert(xs.len() == 1 && crate::made::argument_says(args[0], xs[0]));
        assert forall|f: spec_fn(int) -> Fate<Value>| f(0) is Ok implies #[trigger] each(
            1,
            f,
        ) is Ok by {
            lemma_each(1, f);
        }
    }
}

// ---- The node
/// The members of a box of one plan, with the columns it may write.
pub open spec fn box_members(
    of: Boxed,
    input: Plan,
    rows: BoxRows,
    sets: Option<Seq<String>>,
) -> Seq<(Text, formal::Json)> {
    of.says().insert(1, ("inputs"@, listed_json(seq![input]))).push(("rows"@, rows.formal()))
        + match sets {
        Some(names) => seq![("sets"@, listed_json(names))],
        None => Seq::empty(),
    }
}

/// The names of columns that a box may write.
pub open spec fn texts(sets: Option<Seq<String>>) -> Option<Seq<Text>> {
    match sets {
        Some(names) => Some(names.map_values(|n: String| n@)),
        None => None,
    }
}

/// The word for what is known of a box's rows is read as it.
proof fn lemma_rows(rows: BoxRows)
    ensures
        opentide_semantics::form::word_of::<BoxRows>(rows.formal()) == Some(rows),
{
    reveal_strlit("each");
    reveal_strlit("some");
    reveal_strlit("any");
    assert forall|other: BoxRows| #[trigger] other.word() == rows.word() implies other == rows by {
        assert("each"@[0] != "some"@[0]);
    }
    assert(value_of(rows.formal()) == rows.word());
    lemma_word(rows, rows.formal());
}

/// What a box node of one plan is read as.
pub proof fn lemma_box_node(
    j: formal::Json,
    of: Boxed,
    input: Plan,
    rows: BoxRows,
    sets: Option<Seq<String>>,
    p: means::Plan,
)
    requires
        is_node(j, "box"@, box_members(of, input, rows, sets)),
        says_plan(j, p),
    ensures
        p matches means::Plan::Opaque { call, inputs, rows: kind, sets: names } && box_says(
            of,
            call,
        ) && inputs.len() == 1 && says_plan(input.formal(), inputs[0]) && kind == rows && names
            == texts(sets),
{
    let more = match sets {
        Some(names) => Some(listed_json(names)),
        None => None,
    };
    let inputs = listed_json(seq![input]);
    let list = of.says().insert(1, ("inputs"@, inputs)).push(("rows"@, rows.formal()));
    assert(list + match more {
        Some(v) => seq![("sets"@, v)],
        None => Seq::empty(),
    } =~= box_members(of, input, rows, sets));
    lemma_box_says(of, inputs, rows.formal(), more, j, p);
    lemma_rows(rows);
    assert(box_node_says(of, j, p));
    let under = seq![("node"@, formal::Json::Str("box"@))] + box_members(of, input, rows, sets);
    lemma_members(j, of, input, rows, sets);
    if let means::Plan::Opaque { call, inputs: plans, rows: kind, sets: names } = p {
        assert(inputs->List_0[0] == input.formal());
        if let Some(of) = sets {
            lemma_names(of);
        }
    }
}

/// What is under the names of the node's inputs, rows and columns.
proof fn lemma_members(
    j: formal::Json,
    of: Boxed,
    input: Plan,
    rows: BoxRows,
    sets: Option<Seq<String>>,
)
    requires
        is_node(j, "box"@, box_members(of, input, rows, sets)),
    ensures
        opentide_semantics::canonical::get(j, "inputs"@) == Some(listed_json(seq![input])),
        opentide_semantics::canonical::get(j, "rows"@) == Some(rows.formal()),
        sets matches Some(names) ==> opentide_semantics::canonical::get(j, "sets"@) == Some(
            listed_json(names),
        ),
        sets is None ==> opentide_semantics::canonical::get(j, "sets"@) is None,
{
    reveal_strlit("node");
    reveal_strlit("box");
    reveal_strlit("inputs");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_strlit("rows");
    reveal_strlit("sets");
    let members = box_members(of, input, rows, sets);
    let n = of.says().len() as int;
    assert(3 <= n <= 6);
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0 != "node"@ by {}
    crate::told::plans::lemma_node(j, "box"@, members);
    assert(members[1].0 == "inputs"@);
    assert(members[n + 1].0 == "rows"@);
    assert forall|i: int| 1 < i < members.len() implies (#[trigger] members[i]).0 != "inputs"@ by {}
    assert forall|i: int| n + 1 < i < members.len() implies (#[trigger] members[i]).0
        != "rows"@ by {}
    if sets is Some {
        assert(members[n + 2].0 == "sets"@);
        assert(members.len() == n + 3);
    } else {
        assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0
            != "sets"@ by {}
    }
}

/// The names in a list of texts, where each is one.
proof fn lemma_names(of: Seq<String>)
    ensures
        opentide_semantics::form::names(listed_json(of)) matches Some(names) ==> names
            == of.map_values(|n: String| n@),
{
    if let Some(names) = opentide_semantics::form::names(listed_json(of)) {
        assert forall|i: int| 0 <= i < of.len() implies names[i] == #[trigger] of[i]@ by {
            assert(listed_json(of)->List_0[i] == of[i].formal());
        }
        assert(names =~= of.map_values(|n: String| n@));
    }
}

// ---- Tables
/// Rows that may be said less of are a flow of that too.
proof fn lemma_sits_less(g: Ground, s: Shape, may: May, more: May, rows: Table)
    requires
        sits(g, s, may, rows),
        forall|after: Events| #[trigger] may(g, after) ==> more(g, after),
    ensures
        sits(g, s, more, rows),
{
    assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies more(
        g,
        arranged(events(g, s, rows), order),
    ) by {
        assert(may(g, arranged(events(g, s, rows), order)));
    }
}

/// Each row changed, and the order kept, is each event changed.
proof fn lemma_each_sits(
    g: Ground,
    s: Shape,
    t: Shape,
    may: May,
    does: Does,
    rows: Table,
    out: Table,
)
    requires
        sits(g, s, may, rows),
        out.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> {
                &&& fit(g, t, (#[trigger] out[i]).row)
                &&& changes(
                    g,
                    does,
                    event_of(g, s.query, s.cols, rows[i].row),
                    event_of(g, t.query, t.cols, out[i].row),
                )
            },
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < rows.len() ==> (t.by)(
                g,
                (#[trigger] out[i]).row,
                (#[trigger] out[k]).row,
            ) == (s.by)(g, rows[i].row, rows[k].row),
    ensures
        sits(g, t, behind(may, each_by(does)), out),
{
    let stage = each_by(does);
    let (old, new) = (events(g, s, rows), events(g, t, out));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, out, order) implies behind(
        may,
        stage,
    )(g, arranged(new, order)) by {
        assert forall|i: int, k: int| 0 <= i < k < order.len() implies (s.by)(
            g,
            rows[#[trigger] order[i]].row,
            rows[#[trigger] order[k]].row,
        ) by {
            assert(0 <= order[i] < rows.len() && 0 <= order[k] < rows.len());
            assert((t.by)(g, out[order[i]].row, out[order[k]].row));
        }
        let (before, after) = (arranged(old, order), arranged(new, order));
        assert(in_turn(g, s.by, rows, order));
        assert(may(g, before));
        let made = Seq::new(
            before.len(),
            |i: int| choose|e: Event| #[trigger] does(g, before[i], e) && alike(e, after[i]),
        );
        assert forall|i: int| 0 <= i < before.len() implies does(g, before[i], #[trigger] made[i])
            && alike(made[i], after[i]) by {
            assert(0 <= order[i] < rows.len());
            assert(fit(g, t, out[order[i]].row));
            assert(changes(g, does, old[order[i]], new[order[i]]));
        }
        assert(may(g, before) && stage(g, before, made) && all_alike(made, after));
    }
    let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    assert(in_turn(g, t.by, out, was)) by {
        assert forall|i: int, k: int| 0 <= i < k < was.len() implies (t.by)(
            g,
            out[#[trigger] was[i]].row,
            out[#[trigger] was[k]].row,
        ) by {
            assert(0 <= was[i] < rows.len() && 0 <= was[k] < rows.len());
        }
    }
}

/// The rows at the places that `stay` says, each once.
pub open spec fn picked(rows: Table, stay: spec_fn(int) -> bool) -> Table {
    Seq::new(rows.len(), |i: int| i).filter(stay).map_values(|i: int| rows[i])
}

/// A part of the rows is a part of the events. An order they may stand in is what is
/// left of one that all may stand in.
proof fn lemma_part_sits(g: Ground, s: Shape, may: May, rows: Table, stay: spec_fn(int) -> bool)
    requires
        sits(g, s, may, rows),
        an_order(s.by),
    ensures
        sits(g, s, behind(may, a_part()), picked(rows, stay)),
{
    let out = picked(rows, stay);
    let n = rows.len();
    let (all, few) = (events(g, s, rows), events(g, s, out));
    let p = |i: int| 0 <= i < n && stay(i);
    let not = |i: int| !p(i);
    let le = |i: int, j: int| (s.by)(g, rows[i].row, rows[j].row);
    assert(a_line(le));
    let numbers = Seq::new(n, |i: int| i);
    let below = |i: int, j: int| i < j;
    assert(in_line(numbers, below));
    lemma_filter_in_line(numbers, below, stay);
    let places = numbers.filter(stay);
    assert(out == places.map_values(|i: int| rows[i]));
    assert forall|x: int| #[trigger] numbers.contains(x) <==> 0 <= x < n by {
        if 0 <= x < n {
            assert(numbers[x] == x);
        }
    }
    let m = out.len();
    assert forall|k: int| 0 <= k < m implies p(#[trigger] places[k]) && out[k] == rows[places[k]]
        && few[k] == all[places[k]] by {
        assert(places.contains(places[k]));
    }
    assert forall|i: int| 0 <= i < m implies fit(g, s, (#[trigger] out[i]).row) by {
        assert(out[i] == rows[places[i]]);
    }
    let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    assert(in_line(was, le));
    assert(was.no_duplicates());
    assert forall|x: int| #[trigger] was.contains(x) <==> 0 <= x < n by {
        if 0 <= x < n {
            lemma_order_has(was, n, x);
        }
    }
    lemma_filter_in_line(was, le, p);
    lemma_filter_in_line(was, le, not);
    let lost = was.filter(not);
    let stayed = was.filter(p);
    let at = |x: int| choose|k: int| 0 <= k < m && #[trigger] places[k] == x;
    let first = stayed.map_values(at);
    assert forall|i: int| 0 <= i < stayed.len() implies 0 <= #[trigger] first[i] < m
        && places[first[i]] == stayed[i] by {
        assert(stayed.contains(stayed[i]));
        assert(places.contains(stayed[i]));
    }
    assert forall|x: int| #[trigger] first.contains(x) <==> 0 <= x < m by {
        if 0 <= x < m {
            assert(places.contains(places[x]));
            assert(stayed.contains(places[x]));
            let i = choose|i: int| 0 <= i < stayed.len() && stayed[i] == places[x];
            assert(places[first[i]] == places[x]);
            assert(first[i] == x);
        }
    }
    assert(first.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies first[i] != first[j] by {
            assert(stayed[i] != stayed[j]);
            assert(places[first[i]] == stayed[i] && places[first[j]] == stayed[j]);
        }
    }
    lemma_is_order(first, m);
    assert(in_turn(g, s.by, out, first)) by {
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies (s.by)(
            g,
            out[#[trigger] first[i]].row,
            out[#[trigger] first[j]].row,
        ) by {
            assert(le(stayed[i], stayed[j]));
        }
    }
    assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, out, order) implies behind(
        may,
        a_part(),
    )(g, arranged(few, order)) by {
        let a = order.map_values(|k: int| places[k]);
        assert forall|i: int| 0 <= i < a.len() implies p(#[trigger] a[i]) && 0 <= order[i] < m by {}
        assert(a.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < a.len() implies a[i] != a[j] by {
                assert(order[i] != order[j]);
                assert(places[order[i]] != places[order[j]]);
            }
        }
        assert(in_line(a, le)) by {
            assert forall|i: int, j: int| 0 <= i < j < a.len() implies le(
                #[trigger] a[i],
                #[trigger] a[j],
            ) by {
                assert((s.by)(g, out[order[i]].row, out[order[j]].row));
            }
        }
        assert forall|i: int| 0 <= i < lost.len() implies !p(#[trigger] lost[i]) by {
            assert(lost.contains(lost[i]));
        }
        lemma_merged(a, lost, le, p);
        let whole = merged(a, lost, le);
        assert forall|x: int| #[trigger] whole.contains(x) <==> 0 <= x < n by {
            if a.contains(x) {
                let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
                assert(p(a[i]));
            }
            if 0 <= x < n {
                assert(was.contains(x));
                if p(x) {
                    assert(places.contains(x));
                    let k = choose|k: int| 0 <= k < m && places[k] == x;
                    lemma_order_has(order, m, k);
                    let i = choose|i: int| 0 <= i < m && order[i] == k;
                    assert(a[i] == x);
                } else {
                    assert(lost.contains(x));
                }
            }
            if lost.contains(x) {
                assert(was.contains(x));
            }
        }
        lemma_is_order(whole, n);
        assert(in_turn(g, s.by, rows, whole));
        let before = arranged(all, whole);
        assert(may(g, before));
        let after = arranged(few, order);
        // Where each of those that stay stands in the whole.
        let count = Seq::new(n, |i: int| i);
        let here = |k: int| p(whole[k]);
        assert(in_line(count, below));
        lemma_filter_in_line(count, below, here);
        let found = count.filter(here);
        assert(count.map_values(|k: int| whole[k]) =~= whole);
        lemma_filter_made(count, |k: int| whole[k], p, here);
        assert(found.map_values(|k: int| whole[k]) == a);
        assert(rising(found, before.len())) by {
            assert forall|i: int| 0 <= i < found.len() implies 0 <= #[trigger] found[i] < n by {
                assert(found.contains(found[i]));
                assert(count.contains(found[i]));
            }
            assert forall|i: int, k: int| 0 <= i < k < found.len() implies #[trigger] found[i]
                < #[trigger] found[k] by {
                assert(below(found[i], found[k]));
            }
        }
        assert(after =~= found.map_values(|i: int| before[i])) by {
            assert(found.len() == a.len());
            assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i]
                == before[found[i]] by {
                assert(0 <= order[i] < m);
                assert(found.map_values(|k: int| whole[k])[i] == a[i]);
                assert(found.contains(found[i]));
                assert(count.contains(found[i]));
                assert(after[i] == few[order[i]]);
            }
        }
        assert(part_of(before, after));
        assert(may(g, before) && a_part()(g, before, after) && all_alike(after, after));
    }
}

/// A part of the events, and then each of them changed, is a part of them changed.
proof fn lemma_part_then_each(may: May, does: Does, g: Ground, after: Events)
    requires
        behind(behind(may, a_part()), each_by(does))(g, after),
        forall|x: Event, z: Event, y: Event|
            alike(z, x) && #[trigger] does(g, x, y) ==> #[trigger] does(g, z, y),
    ensures
        behind(may, some_by(does))(g, after),
{
    let (middle, made) = choose|middle: Events, made: Events| #[trigger]
        behind(may, a_part())(g, middle) && #[trigger] each_by(does)(g, middle, made) && all_alike(
            made,
            after,
        );
    let (before, some) = choose|before: Events, some: Events| #[trigger]
        may(g, before) && #[trigger] a_part()(g, before, some) && all_alike(some, middle);
    let each_of = |x: Event, y: Event| does(g, x, y);
    assert forall|i: int| 0 <= i < some.len() implies each_of(some[i], #[trigger] made[i]) by {
        assert(alike(some[i], middle[i]));
        assert(each_of(middle[i], made[i]));
    }
    assert(part_of(before, some));
    assert(some_by(does)(g, before, made));
}

// ---- Rows that a box answers
/// The columns a box sets are of the answer, under names that are not the module's own.
proof fn lemma_added(v: Value, names: Option<Seq<Text>>, c: Text)
    requires
        answers_rows(v),
    ensures
        holds(added(v, names), c) ==> !own(c) && flat(value_at(added(v, names), c)) && (
        names matches Some(of) ==> of.contains(c)),
{
    let found = added(v, names);
    if holds(found, c) {
        lemma_place_of(found, c);
        let at = place(found, c);
        let x = found[at];
        assert(found.contains(x));
        if let Value::Map(r) = one(v) {
            if let Some(of) = names {
                let is = |c: (Text, Value)| of.contains(c.0);
                r.lemma_filter_contains_rev(is, x);
                r.lemma_filter_pred(is, at);
            }
            assert(r.contains(x));
            let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
            assert(!own(r[i].0) && flat(r[i].1));
        }
    }
}

/// Where a record has a name, it is at its place.
proof fn lemma_place_of(r: Record, name: Text)
    requires
        holds(r, name),
    ensures
        0 <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_place_of(r.drop_last(), name);
    }
}

/// The columns of fields that a box may write.
pub open spec fn stored_as(fields: Seq<Text>) -> Seq<Text> {
    fields.map_values(|n: Text| column_of(n))
}

/// Fields as they are set, none of them a number.
pub open spec fn unnumbered(fields: Seq<Text>) -> Seq<(Text, bool)> {
    fields.map_values(|n: Text| (n, false))
}

/// What setting fields that each can be set leaves of the columns.
pub proof fn lemma_set_all(cols: Layout, fields: Seq<Text>)
    requires
        forall|i: int| 0 <= i < fields.len() ==> can_set(cols, #[trigger] fields[i]),
    ensures
        ({
            let after = sets_in(cols, unnumbered(fields));
            &&& after.lists == cols.lists
            &&& after.changed == cols.changed
            &&& after.no_time == cols.no_time
            &&& after.elements == cols.elements
            &&& forall|c: Text| #[trigger]
                after.numbers.contains(c) <==> cols.numbers.contains(c) && !stored_as(
                    fields,
                ).contains(c)
            &&& forall|c: Text| #[trigger]
                after.made.contains(c) <==> cols.made.contains(c) || stored_as(fields).contains(c)
        }),
    decreases fields.len(),
{
    if fields.len() > 0 {
        let less = fields.drop_last();
        let last = fields.last();
        assert(unnumbered(fields).drop_last() =~= unnumbered(less));
        assert(unnumbered(fields).last() == (last, false));
        assert forall|i: int| 0 <= i < less.len() implies can_set(cols, #[trigger] less[i]) by {
            assert(less[i] == fields[i]);
        }
        lemma_set_all(cols, less);
        let (was, after) = (sets_in(cols, unnumbered(less)), sets_in(cols, unnumbered(fields)));
        assert(after == set_in(was, last, false));
        assert(can_set(cols, fields[fields.len() - 1]));
        assert(after.lists =~= cols.lists);
        assert(stored_as(fields) =~= stored_as(less).push(column_of(last)));
        assert forall|c: Text| #[trigger]
            stored_as(fields).contains(c) <==> stored_as(less).contains(c) || c == column_of(
                last,
            ) by {
            if stored_as(less).contains(c) {
                let i = choose|i: int| 0 <= i < less.len() && stored_as(less)[i] == c;
                assert(stored_as(fields)[i] == c);
            }
            assert(stored_as(fields)[less.len() as int] == column_of(last));
        }
    }
}

/// A row that a box answers for, with what it sets, is sound, and its fields are those
/// it was, but for those the box may write.
pub proof fn lemma_answered_row(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    v: Value,
    fields: Seq<Text>,
)
    requires
        sound(g, query, cols, row),
        answers_rows(v),
        forall|i: int| 0 <= i < fields.len() ==> can_set(cols, #[trigger] fields[i]),
    ensures
        ({
            let after = sets_in(cols, unnumbered(fields));
            let new = over(row, added(v, Some(stored_as(fields))));
            &&& sound(g, query, after, new)
            &&& but_for(
                event_of(g, query, cols, row),
                event_of(g, query, after, new),
                Some(fields.to_set()),
            )
            &&& forall|c: Text|
                own(c) || !stored_as(fields).contains(c) ==> #[trigger] value_at(new, c)
                    == value_at(row, c)
        }),
{
    let after = sets_in(cols, unnumbered(fields));
    let names = Some(stored_as(fields));
    let new = over(row, added(v, names));
    lemma_set_all(cols, fields);
    lemma_own_columns();
    assert forall|c: Text| #[trigger] stored_as(fields).contains(c) implies !own(c) by {
        let i = choose|i: int| 0 <= i < fields.len() && stored_as(fields)[i] == c;
        lemma_columns_apart(fields[i], fields[i]);
    }
    assert forall|c: Text| own(c) || !stored_as(fields).contains(c) implies #[trigger] value_at(
        new,
        c,
    ) == value_at(row, c) by {
        lemma_over(row, added(v, names), c);
        lemma_added(v, names, c);
    }
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(new, c)) by {
        lemma_over(row, added(v, names), c);
        lemma_added(v, names, c);
    }
    lemma_seen(g, query, cols, row);
    lemma_seen(g, query, after, new);
    assert(seems(cols, row));
    assert(seems(after, new)) by {
        assert forall|c: Text| #[trigger] after.numbers.contains(c) implies !own(c)
            && after.made.contains(c) && !after.lists.contains(c) && (super::super::held::numeral(
            one(value_at(new, c)),
        ) || one(value_at(new, c)) is Missing) by {
            assert(cols.numbers.contains(c));
            assert(value_at(new, c) == value_at(row, c));
        }
        reveal_strlit("$id");
        assert(own("$id"@));
        assert(value_at(new, "$id"@) == value_at(row, "$id"@));
    }
    let (was, is) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    assert forall|name: Text|
        name.len() > 0 && !fields.to_set().contains(name) implies #[trigger] is(name) == was(
        name,
    ) by {
        let c = column_of(name);
        assert(!stored_as(fields).contains(c)) by {
            if stored_as(fields).contains(c) {
                let i = choose|i: int| 0 <= i < fields.len() && stored_as(fields)[i] == c;
                lemma_columns_apart(fields[i], name);
                assert(fields.contains(name));
            }
        }
        assert(value_at(new, c) == value_at(row, c));
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("$id");
        assert(own("$time"@) && own("$arrived"@) && own("$id"@));
        assert(value_at(new, "$time"@) == value_at(row, "$time"@));
        assert(value_at(new, "$arrived"@) == value_at(row, "$arrived"@));
        assert(value_at(new, "$id"@) == value_at(row, "$id"@));
        let at = super::super::meaning::last_open(name);
        if 0 <= at && cols.lists.contains(column_of(name.take(at))) {
            let l = column_of(name.take(at));
            assert(!stored_as(fields).contains(l)) by {
                if stored_as(fields).contains(l) {
                    let i = choose|i: int| 0 <= i < fields.len() && stored_as(fields)[i] == l;
                    assert(can_set(cols, fields[i]));
                    lemma_columns_apart(fields[i], name.take(at));
                }
            }
            assert(value_at(new, l) == value_at(row, l));
        }
    }
}

/// The columns left where nothing says which a box writes.
pub open spec fn unknown_of(cols: Layout) -> Layout {
    Layout { numbers: Set::empty(), lists: Set::empty(), ..cols }
}

/// The same of a box that may write any column of LogScale's.
pub proof fn lemma_answered_any(g: Ground, query: Text, cols: Layout, row: Record, v: Value)
    requires
        sound(g, query, cols, row),
        answers_rows(v),
    ensures
        ({
            let new = over(row, added(v, None));
            &&& sound(g, query, unknown_of(cols), new)
            &&& forall|c: Text| own(c) ==> #[trigger] value_at(new, c) == value_at(row, c)
        }),
{
    let after = unknown_of(cols);
    let new = over(row, added(v, None));
    assert forall|c: Text| own(c) implies #[trigger] value_at(new, c) == value_at(row, c) by {
        lemma_over(row, added(v, None), c);
        lemma_added(v, None, c);
    }
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(new, c)) by {
        lemma_over(row, added(v, None), c);
        lemma_added(v, None, c);
    }
    lemma_seen(g, query, cols, row);
    lemma_seen(g, query, after, new);
    assert(seems(cols, row));
    assert(seems(after, new)) by {
        reveal_strlit("$id");
        assert(own("$id"@));
        assert(value_at(new, "$id"@) == value_at(row, "$id"@));
    }
}

} // verus!

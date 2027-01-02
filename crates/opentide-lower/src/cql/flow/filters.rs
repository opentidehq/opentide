//! A filter node as the stage that keeps what a condition holds of.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says, says_function, says_plan, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_less};
#[cfg(verus_keep_ghost)]
use crate::told::{tells, true_when, worth};

#[cfg(verus_keep_ghost)]
use super::super::Kept;
#[cfg(verus_keep_ghost)]
use super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{Captures, first_there, genuine, passing, row_of, takes};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::steps::Field;
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_columns_apart};
#[cfg(verus_keep_ghost)]
use super::fields::{fields_of, may_put, nth, put_says};
#[cfg(verus_keep_ghost)]
use super::layouts::{columns_of, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// Whether the terms of named groups are what the groups take of a row that fits, and
/// each is what a field may hold.
pub open spec fn captures_fit(
    names: Names,
    query: Text,
    cols: Layout,
    extracts: Seq<(String, Term)>,
    of: Captures,
) -> bool {
    &&& extracts.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> {
            &&& (#[trigger] extracts[i]).0@ == of[i].0
            &&& worth_there(names, query, cols, extracts[i].1, of[i].1)
            &&& holds_field(names, query, cols, of[i].1, false)
        }
}

/// `coalesce` of two values is the first of them that is one.
pub proof fn lemma_coalesce(
    names: Names,
    query: Text,
    cols: Layout,
    r: Term,
    first: Term,
    then: Term,
    a: Says,
    b: Says,
)
    requires
        worth_there(names, query, cols, first, a),
        worth_there(names, query, cols, then, b),
        r.formal() == call_json("coalesce"@, each(seq![first, then])),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![first, then]),
                xs,
            ) && says_function(call_json("coalesce"@, each(seq![first, then])), f)),
    ensures
        worth_there(names, query, cols, r, |q: Asked| or_else(a(q), b(q))),
{
    let is = |q: Asked| or_else(a(q), b(q));
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, r, here, is(asked(ground(w), query, cols, here.row))) by {
        let q = asked(ground(w), query, cols, here.row);
        assert(worth(w, first, here, a(q)));
        assert(worth(w, then, here, b(q)));
        lemma_first_there(w, r, first, then, here, a(q), b(q));
    }
}

/// What the field of each name holds once its group is taken.
pub open spec fn group_says(one: Captures) -> Seq<Says> {
    Seq::new(one.len(), |i: int| |q: Asked| or_else(one[i].1(q), field(q, one[i].0)))
}

/// The values of those fields.
pub open spec fn group_values(one: Captures) -> Each {
    |q: Asked| Seq::new(one.len(), |i: int| or_else(one[i].1(q), field(q, one[i].0)))
}

/// Setting the fields of the named groups is a put of those fields.
pub(in crate::cql) proof fn lemma_group_put(
    names: Names,
    s: Shape,
    kept: Kept,
    fields: Seq<Field>,
    one: Captures,
    of: Captures,
)
    requires
        as_one(one, of),
        fields.len() == one.len(),
        forall|i: int|
            0 <= i < fields.len() ==> {
                &&& (#[trigger] fields[i]).name@ == one[i].0
                &&& !fields[i].number
                &&& can_set(s.cols, one[i].0)
                &&& worth_there(names, s.query, s.cols, fields[i].value, group_says(one)[i])
                &&& holds_field(names, s.query, s.cols, group_says(one)[i], false)
            },
    ensures
        may_put(s, kept, fields, Seq::empty()),
        put_says(names, s, fields, Seq::empty(), group_values(one), takes(s.query, s.cols, of)),
{
    let values = group_values(one);
    let to = fields_of(fields);
    assert(to =~= one.map_values(|c: (Text, spec_fn(Asked) -> Value)| (c.0, false)));
    lemma_sets_captured(names, s, one, of, values);
    assert forall|k: int| 0 <= k < fields.len() implies can_set(
        s.cols,
        (#[trigger] fields[k]).name@,
    ) by {}
    assert forall|k: int| 0 <= k < fields.len() implies worth_there(
        names,
        s.query,
        s.cols,
        (#[trigger] fields[k]).value,
        nth(values, k),
    ) by {
        assert(nth(values, k) =~= group_says(one)[k]);
    }
    assert forall|k: int| 0 <= k < fields.len() implies holds_field(
        names,
        s.query,
        s.cols,
        #[trigger] nth(values, k),
        false,
    ) by {
        assert(fields[k].name@ == one[k].0);
        assert(nth(values, k) =~= group_says(one)[k]);
    }
}

/// Whether each name stands once.
pub open spec fn once_each(of: Captures) -> bool {
    forall|i: int, k: int|
        0 <= i < of.len() && 0 <= k < of.len() && (#[trigger] of[i]).0 == (#[trigger] of[k]).0 ==> i
            == k
}

/// The same groups, each name once: every name takes what it took.
pub open spec fn as_one(one: Captures, of: Captures) -> bool {
    &&& once_each(one)
    &&& forall|name: Text, q: Asked| #[trigger]
        first_there(one, name, q) == first_there(of, name, q)
    &&& forall|i: int|
        0 <= i < one.len() ==> exists|k: int|
            0 <= k < of.len() && (#[trigger] of[k]).0 == (#[trigger] one[i]).0
}

/// Where each name stands once, a name takes what its one group takes, and a name
/// without a group takes nothing.
pub proof fn lemma_one_takes(of: Captures, name: Text, q: Asked)
    requires
        once_each(of),
    ensures
        forall|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name ==> first_there(of, name, q)
                == of[i].1(q),
        (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != name) ==> first_there(
            of,
            name,
            q,
        ) is Missing,
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] == of[i] by {}
        assert(once_each(less));
        lemma_one_takes(less, name, q);
        assert(of.last() == of[of.len() - 1]);
        if of.last().0 == name {
            assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).0 != name by {
                assert(less[i] == of[i]);
            }
        }
        assert forall|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == name implies first_there(
            of,
            name,
            q,
        ) == of[i].1(q) by {
            if i < less.len() {
                assert(less[i] == of[i]);
            }
        }
        if forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != name {
            assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).0 != name by {
                assert(less[i] == of[i]);
            }
        }
    }
}

/// Another group of a name that is there is taken where those before take nothing.
pub proof fn lemma_as_one_more(
    one: Captures,
    of: Captures,
    more: (Text, spec_fn(Asked) -> Value),
    at: int,
    made: Captures,
)
    requires
        as_one(one, of),
        0 <= at < one.len(),
        one[at].0 == more.0,
        made.len() == one.len(),
        forall|i: int| 0 <= i < one.len() && i != at ==> #[trigger] made[i] == one[i],
        made[at].0 == more.0,
        forall|q: Asked| #[trigger] made[at].1(q) == or_else(one[at].1(q), more.1(q)),
    ensures
        as_one(made, of.push(more)),
{
    assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0 == one[i].0 by {}
    assert(once_each(made)) by {
        assert forall|i: int, k: int|
            0 <= i < made.len() && 0 <= k < made.len() && (#[trigger] made[i]).0 == (
            #[trigger] made[k]).0 implies i == k by {
            assert(one[i].0 == one[k].0);
        }
    }
    assert(of.push(more).drop_last() =~= of);
    assert forall|name: Text, q: Asked| #[trigger]
        first_there(made, name, q) == first_there(of.push(more), name, q) by {
        lemma_one_takes(made, name, q);
        lemma_one_takes(one, name, q);
        assert(first_there(one, name, q) == first_there(of, name, q));
        if name == more.0 {
            assert(made[at].0 == name);
            assert(one[at].0 == name);
        } else if exists|i: int| 0 <= i < one.len() && (#[trigger] one[i]).0 == name {
            let i = choose|i: int| 0 <= i < one.len() && (#[trigger] one[i]).0 == name;
            assert(made[i] == one[i]);
        } else {
            assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0 != name by {
                assert(one[i].0 == made[i].0);
            }
        }
    }
    assert forall|i: int| 0 <= i < made.len() implies exists|k: int|
        0 <= k < of.push(more).len() && (#[trigger] of.push(more)[k]).0 == (
        #[trigger] made[i]).0 by {
        let k = choose|k: int| 0 <= k < of.len() && (#[trigger] of[k]).0 == (#[trigger] one[i]).0;
        assert(of.push(more)[k].0 == made[i].0);
    }
}

/// A group of a name that was not there is added.
pub proof fn lemma_as_one_new(one: Captures, of: Captures, more: (Text, spec_fn(Asked) -> Value))
    requires
        as_one(one, of),
        forall|i: int| 0 <= i < one.len() ==> (#[trigger] one[i]).0 != more.0,
    ensures
        as_one(one.push(more), of.push(more)),
{
    let made = one.push(more);
    assert(once_each(made)) by {
        assert forall|i: int, k: int|
            0 <= i < made.len() && 0 <= k < made.len() && (#[trigger] made[i]).0 == (
            #[trigger] made[k]).0 implies i == k by {
            if i < one.len() {
                assert(made[i] == one[i]);
            }
            if k < one.len() {
                assert(made[k] == one[k]);
            }
        }
    }
    assert(of.push(more).drop_last() =~= of);
    assert(made.drop_last() =~= one);
    assert forall|name: Text, q: Asked| #[trigger]
        first_there(made, name, q) == first_there(of.push(more), name, q) by {
        assert(first_there(one, name, q) == first_there(of, name, q));
    }
    assert forall|i: int| 0 <= i < made.len() implies exists|k: int|
        0 <= k < of.push(more).len() && (#[trigger] of.push(more)[k]).0 == (
        #[trigger] made[i]).0 by {
        if i < one.len() {
            let k = choose|k: int|
                0 <= k < of.len() && (#[trigger] of[k]).0 == (#[trigger] one[i]).0;
            assert(of.push(more)[k].0 == made[i].0);
        } else {
            assert(of.push(more)[of.len() as int].0 == made[i].0);
        }
    }
}

/// Setting each name of the groups to what it takes, or to what it held, is what the
/// groups make of an event.
pub proof fn lemma_sets_captured(
    names: Names,
    s: Shape,
    one: Captures,
    of: Captures,
    values: spec_fn(Asked) -> Seq<Value>,
)
    requires
        as_one(one, of),
        forall|q: Asked, i: int|
            0 <= i < one.len() ==> (#[trigger] values(q)[i]) == or_else(
                one[i].1(q),
                field(q, one[i].0),
            ),
    ensures
        sets_as(
            names,
            s,
            one.map_values(|c: (Text, spec_fn(Asked) -> Value)| (c.0, false)),
            values,
            takes(s.query, s.cols, of),
        ),
{
    let to = one.map_values(|c: (Text, spec_fn(Asked) -> Value)| (c.0, false));
    let does = takes(s.query, s.cols, of);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(
            ground(w),
            does,
            was,
            with_all(was, to, values(asked(ground(w), s.query, s.cols, row))),
        )
    } by {
        let g = ground(w);
        let q = asked(g, s.query, s.cols, row);
        let was = event_of(g, s.query, s.cols, row);
        let made = with_all(was, to, values(q));
        lemma_genuine(g, s.query, s.cols, row);
        assert forall|name: Text| name.len() > 0 implies #[trigger] made(name)
            == super::super::stages::rows::assigned(was, name, first_there(of, name, q))(name) by {
            let c = column_of(name);
            let columns = columns_of(to);
            let at = last_of(columns, c);
            lemma_last_of(columns, c);
            assert forall|i: int| 0 <= i < columns.len() implies (#[trigger] columns[i] == c) == (
            one[i].0 == name) by {
                lemma_columns_apart(one[i].0, name);
            }
            lemma_one_takes(one, name, q);
            assert(first_there(one, name, q) == first_there(of, name, q));
            assert(was(name) == field(q, name));
            if at >= 0 {
                assert(columns[at] == c);
                assert(one[at].0 == name);
                assert(values(q)[at] == or_else(one[at].1(q), field(q, one[at].0)));
            } else {
                assert forall|i: int| 0 <= i < one.len() implies (#[trigger] one[i]).0 != name by {
                    assert(columns[i] != c);
                }
            }
        }
        assert(does(g, was, made));
        assert(alike(made, made));
    }
}

/// The last place of a column, where it has one.
pub proof fn lemma_last_of(of: Seq<Text>, c: Text)
    ensures
        -1 <= last_of(of, c) < of.len(),
        last_of(of, c) >= 0 ==> of[last_of(of, c)] == c,
        last_of(of, c) < 0 ==> forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] != c,
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_last_of(of.drop_last(), c);
        if of.last() != c {
            assert forall|i: int| 0 <= i < of.len() && last_of(of, c) < 0 implies #[trigger] of[i]
                != c by {
                if i < of.len() - 1 {
                    assert(of.drop_last()[i] == of[i]);
                }
            }
        }
    }
}

/// Setting columns leaves the names that stand for elements.
pub proof fn lemma_sets_elements(cols: Layout, to: Seq<(Text, bool)>)
    ensures
        sets_in(cols, to).elements == cols.elements,
    decreases to.len(),
{
    if to.len() > 0 {
        lemma_sets_elements(cols, to.drop_last());
    }
}

/// Of what may be behind a flow, only the events of its rows.
pub open spec fn of_rows(may: May, query: Text, cols: Layout) -> May {
    |g: Ground, events: Events|
        may(g, events) && forall|i: int|
            0 <= i < events.len() ==> genuine(g, query, cols, #[trigger] events[i])
}

/// The event of a sound row is one of the flow's rows.
pub proof fn lemma_genuine(g: Ground, query: Text, cols: Layout, row: Record)
    requires
        sound(g, query, cols, row),
    ensures
        row_of(event_of(g, query, cols, row)) == row,
        genuine(g, query, cols, event_of(g, query, cols, row)),
{
    assert(event_of(g, query, cols, row)(Seq::empty()) == Value::Map(row));
}

/// What may be behind a flow may be said of the events of its rows alone.
pub proof fn lemma_of_rows(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, s, may),
    ensures
        flows(j, names, s, of_rows(may, s.query, s.cols)),
{
    let less = of_rows(may, s.query, s.cols);
    let was = |g: Ground, rows: Table| sits(g, s, may, rows);
    let is = |g: Ground, rows: Table| sits(g, s, less, rows);
    assert forall|g: Ground, rows: Table| #[trigger] was(g, rows) implies is(g, rows) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies less(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            let all = arranged(events(g, s, rows), order);
            assert forall|i: int| 0 <= i < all.len() implies genuine(
                g,
                s.query,
                s.cols,
                #[trigger] all[i],
            ) by {
                let at = order[i];
                assert(0 <= at < rows.len());
                assert(fit(g, s, rows[at].row));
                lemma_genuine(g, s.query, s.cols, rows[at].row);
            }
        }
    }
    lemma_table_less(j, names, was, is);
}

/// A filter node whose condition is true exactly when `says` does of a row that fits
/// is the stage that keeps the events `says` holds of.
pub proof fn lemma_filtered(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    test: Predicate,
    said: spec_fn(Asked) -> bool,
)
    requires
        flows(input, names, s, may),
        an_order(s.by),
        true_there(names, s.query, s.cols, test, said),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                input,
                *q,
            ) && says(test.formal(), condition)),
    ensures
        flows(j, names, s, behind(may, passing(s.query, s.cols, said))),
{
    let holds = |g: Ground, e: Event| said(asked(g, s.query, s.cols, row_of(e)));
    let less = of_rows(may, s.query, s.cols);
    lemma_of_rows(input, names, s, may);
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies filters_by(
        w,
        p,
        input,
        s,
        holds,
    ) by {
        let g = ground(w);
        if let means::Plan::Filter { input: q, condition } = p {
            assert forall|here: Scope| fit(g, s, here.row) implies #[trigger] tells(
                w,
                condition,
                here,
                holds(g, event_of(g, s.query, s.cols, here.row)),
            ) by {
                assert(sound(g, s.query, s.cols, here.row));
                lemma_genuine(g, s.query, s.cols, here.row);
                assert(true_when(w, test, here, said(asked(g, s.query, s.cols, here.row))));
            }
        }
    }
    lemma_filter_flows(j, input, names, s, less, holds);
    let (a, b) = (behind(less, only(holds)), behind(may, passing(s.query, s.cols, said)));
    assert forall|g: Ground, after: Events| #[trigger] a(g, after) == b(g, after) by {
        let is = |e: Event| holds(g, e);
        let meant = |e: Event| said(asked(g, s.query, s.cols, row_of(e)));
        assert(is =~= meant);
        if a(g, after) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                less(g, before) && #[trigger] only(holds)(g, before, made) && all_alike(
                    made,
                    after,
                );
            assert(may(g, before) && passing(s.query, s.cols, said)(g, before, made));
        }
        if b(g, after) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                may(g, before) && #[trigger] passing(s.query, s.cols, said)(g, before, made)
                    && all_alike(made, after);
            assert(less(g, before) && only(holds)(g, before, made));
        }
    }
    assert(a =~= b);
}

/// The same, where the condition need tell so only of the rows that also have what else is
/// known of them: a column of the module's own that an earlier node filled.
pub proof fn lemma_filtered_fit(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    test: Predicate,
    said: spec_fn(Asked) -> bool,
)
    requires
        flows(input, names, s, may),
        an_order(s.by),
        forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] fit(ground(w), s, here.row) ==> true_when(
                w,
                test,
                here,
                said(asked(ground(w), s.query, s.cols, here.row)),
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                input,
                *q,
            ) && says(test.formal(), condition)),
    ensures
        flows(j, names, s, behind(may, passing(s.query, s.cols, said))),
{
    let holds = |g: Ground, e: Event| said(asked(g, s.query, s.cols, row_of(e)));
    let less = of_rows(may, s.query, s.cols);
    lemma_of_rows(input, names, s, may);
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies filters_by(
        w,
        p,
        input,
        s,
        holds,
    ) by {
        let g = ground(w);
        if let means::Plan::Filter { input: q, condition } = p {
            assert forall|here: Scope| fit(g, s, here.row) implies #[trigger] tells(
                w,
                condition,
                here,
                holds(g, event_of(g, s.query, s.cols, here.row)),
            ) by {
                assert(sound(g, s.query, s.cols, here.row));
                lemma_genuine(g, s.query, s.cols, here.row);
                assert(true_when(w, test, here, said(asked(g, s.query, s.cols, here.row))));
            }
        }
    }
    lemma_filter_flows(j, input, names, s, less, holds);
    let (a, b) = (behind(less, only(holds)), behind(may, passing(s.query, s.cols, said)));
    assert forall|g: Ground, after: Events| #[trigger] a(g, after) == b(g, after) by {
        let is = |e: Event| holds(g, e);
        let meant = |e: Event| said(asked(g, s.query, s.cols, row_of(e)));
        assert(is =~= meant);
        if a(g, after) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                less(g, before) && #[trigger] only(holds)(g, before, made) && all_alike(
                    made,
                    after,
                );
            assert(may(g, before) && passing(s.query, s.cols, said)(g, before, made));
        }
        if b(g, after) {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                may(g, before) && #[trigger] passing(s.query, s.cols, said)(g, before, made)
                    && all_alike(made, after);
            assert(less(g, before) && only(holds)(g, before, made));
        }
    }
    assert(a =~= b);
}

} // verus!

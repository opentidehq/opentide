//! What a `keep` needs of the rows: that they may stand in any order, and that columns
//! of the module's own are set beside them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{each, fewer, first_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::columns::lemma_field_settled;
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_fields_set, lemma_last, of_the_event, sets};
#[cfg(verus_keep_ghost)]
use super::maps::{last_of, lemma_mapped, says_map};
#[cfg(verus_keep_ghost)]
use super::orders::{lemma_seen_from, seen_from};
#[cfg(verus_keep_ghost)]
use super::sorts::seen;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
use vstd::prelude::*;

verus! {

/// Any row may stand before any other.
pub(in crate::cql) open spec fn any_order() -> By {
    |g: Ground, a: Record, b: Record| true
}

/// The events of a flow, in any order.
pub(in crate::cql) open spec fn shuffled(may: May) -> May {
    |g: Ground, after: Events|
        exists|before: Events, order: Seq<int>|
            {
                &&& #[trigger] may(g, before)
                &&& #[trigger] is_order(order, before.len())
                &&& after == arranged(before, order)
            }
}

/// An event is the one it was.
pub(in crate::cql) open spec fn unchanged() -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event| x == y
}

/// Whether an order of events reads their fields and no more.
pub(in crate::cql) open spec fn by_fields(is: Before) -> bool {
    forall|g: Ground, a: Event, b: Event, x: Event, y: Event|
        #![trigger is(g, a, b), is(g, x, y)]
        alike(a, x) && alike(b, y) ==> is(g, a, b) == is(g, x, y)
}

/// Whether two rows hold the same in every column that a field reads.
pub(in crate::cql) open spec fn same_columns(row: Record, new: Record) -> bool {
    forall|c: Text| !own(c) || of_the_event(c) ==> #[trigger] value_at(new, c) == value_at(row, c)
}

/// Whether what is said of a row reads only what its fields read, and is never a list
/// of one.
pub(in crate::cql) open spec fn steady(query: Text, cols: Layout, says: Says) -> bool {
    &&& forall|g: Ground, row: Record, new: Record|
        #![trigger says(asked(g, query, cols, new)), sound(g, query, cols, row)]
        sound(g, query, cols, row) && sound(g, query, cols, new) && same_columns(row, new) ==> says(
            asked(g, query, cols, new),
        ) == says(asked(g, query, cols, row))
    &&& forall|g: Ground, row: Record| #[trigger]
        sound(g, query, cols, row) ==> one(says(asked(g, query, cols, row))) == says(
            asked(g, query, cols, row),
        )
}

/// A field reads only what a row keeps.
pub(in crate::cql) proof fn lemma_field_steady(query: Text, cols: Layout, name: Text)
    requires
        name.len() > 0,
    ensures
        steady(query, cols, |q: Asked| field(q, name)),
{
    let says = |q: Asked| field(q, name);
    assert forall|g: Ground, row: Record, new: Record|
        #![trigger says(asked(g, query, cols, new)), sound(g, query, cols, row)]
        sound(g, query, cols, row) && sound(g, query, cols, new) && same_columns(
            row,
            new,
        ) implies says(asked(g, query, cols, new)) == says(asked(g, query, cols, row)) by {
        let to = Seq::<(Text, bool)>::empty();
        let values = Seq::<Value>::empty();
        assert(sets(row, new, to, values));
        lemma_fields_set(g, query, cols, row, new, to, values);
        let was = event_of(g, query, cols, row);
        let is = event_of(g, query, super::layouts::sets_in(cols, to), new);
        assert(super::layouts::sets_in(cols, to) == cols);
        assert(is(name) == super::layouts::with_all(was, to, values)(name));
    }
    assert forall|g: Ground, row: Record| #[trigger] sound(g, query, cols, row) implies one(
        says(asked(g, query, cols, row)),
    ) == says(asked(g, query, cols, row)) by {
        lemma_field_settled(g, query, cols, row, name);
    }
}

/// Rows that stand in an order stand in any.
pub(in crate::cql) proof fn lemma_forget(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, s, may),
    ensures
        flows(j, names, Shape { by: any_order(), ..s }, shuffled(may)),
{
    let t = Shape { by: any_order(), ..s };
    assert forall|g: Ground, rows: Table| #[trigger] sits(g, s, may, rows) implies sits(
        g,
        t,
        shuffled(may),
        rows,
    ) by {
        let found = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
        assert(in_turn(g, t.by, rows, found));
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, t, (#[trigger] rows[i]).row) by {
            assert(fit(g, s, rows[i].row));
        }
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, rows, order) implies shuffled(
            may,
        )(g, arranged(events(g, t, rows), order)) by {
            let n = rows.len();
            let before = arranged(events(g, s, rows), found);
            assert(may(g, before));
            lemma_seen_from(found, order, n);
            let seen = seen_from(found, order);
            assert(arranged(before, seen) =~= arranged(events(g, t, rows), order)) by {
                assert forall|i: int| 0 <= i < n implies arranged(before, seen)[i] == arranged(
                    events(g, t, rows),
                    order,
                )[i] by {
                    assert(found[seen[i]] == order[i]);
                }
            }
            assert(is_order(seen, before.len()));
        }
    }
    reveal(table_of);
}

/// A flow is one of fewer things known of its rows and of more events.
pub(in crate::cql) proof fn lemma_weaker(
    j: formal::Json,
    names: Names,
    s: Shape,
    also: spec_fn(Ground, Record) -> bool,
    may: May,
    more: May,
)
    requires
        flows(j, names, s, may),
        forall|g: Ground, row: Record| #[trigger]
            sound(g, s.query, s.cols, row) && (s.also)(g, row) ==> also(g, row),
        forall|g: Ground, after: Events| #[trigger] may(g, after) ==> more(g, after),
    ensures
        flows(j, names, Shape { also, ..s }, more),
{
    let t = Shape { also, ..s };
    assert forall|g: Ground, rows: Table| #[trigger] sits(g, s, may, rows) implies sits(
        g,
        t,
        more,
        rows,
    ) by {
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, t, (#[trigger] rows[i]).row) by {
            assert(fit(g, s, rows[i].row));
        }
        let found = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
        assert(in_turn(g, t.by, rows, found));
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, rows, order) implies more(
            g,
            arranged(events(g, t, rows), order),
        ) by {
            assert(in_turn(g, s.by, rows, order));
            assert(events(g, t, rows) =~= events(g, s, rows));
        }
    }
    reveal(table_of);
}

/// Events that are alike to one and the same are alike.
proof fn lemma_alike_chain(a: Event, b: Event, c: Event)
    requires
        alike(a, b),
        alike(b, c),
    ensures
        alike(a, c),
{
    assert forall|name: Text| name.len() > 0 implies #[trigger] a(name) == #[trigger] c(name) by {
        assert(a(name) == b(name));
    }
}

/// The first of some events in an order are the first of them however they stood,
/// where the order reads their fields.
pub(in crate::cql) proof fn lemma_taken(may: May, is: Before, n: nat)
    requires
        by_fields(is),
    ensures
        forall|g: Ground, after: Events| #[trigger]
            behind(behind(shuffled(may), each_by(unchanged())), firsts(is, n))(g, after) ==> behind(
                may,
                firsts(is, n),
            )(g, after),
{
    assert forall|g: Ground, after: Events| #[trigger]
        behind(behind(shuffled(may), each_by(unchanged())), firsts(is, n))(g, after) implies behind(
        may,
        firsts(is, n),
    )(g, after) by {
        let (mid, made) = choose|mid: Events, made: Events| #[trigger]
            behind(shuffled(may), each_by(unchanged()))(g, mid) && #[trigger] firsts(is, n)(
                g,
                mid,
                made,
            ) && all_alike(made, after);
        let (shook, same) = choose|shook: Events, same: Events| #[trigger]
            shuffled(may)(g, shook) && #[trigger] each_by(unchanged())(g, shook, same) && all_alike(
                same,
                mid,
            );
        assert(same =~= shook) by {
            assert forall|i: int| 0 <= i < shook.len() implies same[i] == shook[i] by {
                assert(unchanged()(g, shook[i], same[i]));
            }
        }
        let (before, shake) = choose|before: Events, shake: Seq<int>|
            {
                &&& #[trigger] may(g, before)
                &&& #[trigger] is_order(shake, before.len())
                &&& shook == arranged(before, shake)
            };
        let not_after = |a: Event, b: Event| is(g, a, b);
        assert(first_of(mid, not_after, n, made));
        let order = choose|order: Seq<int>|
            #![trigger is_order(order, mid.len())]
            {
                &&& is_order(order, mid.len())
                &&& forall|i: int, k: int|
                    0 <= i < k < order.len() ==> not_after(
                        mid[#[trigger] order[i]],
                        mid[#[trigger] order[k]],
                    )
                &&& made =~= Seq::new(fewer(n, mid.len()), |i: int| mid[order[i]])
            };
        let len = before.len();
        assert(mid.len() == len);
        let found = Seq::new(len, |i: int| shake[order[i]]);
        assert(is_order(found, len)) by {
            assert forall|i: int| 0 <= i < len implies 0 <= #[trigger] found[i] < len by {
                assert(0 <= order[i] < len);
            }
            assert forall|i: int, k: int| 0 <= i < k < len implies #[trigger] found[i]
                != #[trigger] found[k] by {
                let (a, b) = (order[i], order[k]);
                assert(a != b);
                if a < b {
                    assert(shake[a] != shake[b]);
                } else {
                    assert(shake[b] != shake[a]);
                }
            }
        }
        assert forall|i: int| 0 <= i < len implies alike(
            before[#[trigger] found[i]],
            mid[order[i]],
        ) by {
            assert(0 <= order[i] < len);
            assert(shook[order[i]] == before[shake[order[i]]]);
            assert(alike(same[order[i]], mid[order[i]]));
        }
        let taken = Seq::new(fewer(n, len), |i: int| before[found[i]]);
        assert(first_of(before, not_after, n, taken)) by {
            assert forall|i: int, k: int| 0 <= i < k < found.len() implies not_after(
                before[#[trigger] found[i]],
                before[#[trigger] found[k]],
            ) by {
                assert(not_after(mid[order[i]], mid[order[k]]));
                assert(alike(before[found[i]], mid[order[i]]));
                assert(alike(before[found[k]], mid[order[k]]));
            }
            assert(is_order(found, before.len()));
        }
        assert(all_alike(taken, after)) by {
            assert forall|i: int| 0 <= i < taken.len() implies alike(
                #[trigger] taken[i],
                after[i],
            ) by {
                assert(alike(before[found[i]], mid[order[i]]));
                assert(alike(made[i], after[i]));
                lemma_alike_chain(before[found[i]], mid[order[i]], after[i]);
            }
        }
        assert(firsts(is, n)(g, before, taken));
    }
}

/// Events stay the ones they were.
pub(in crate::cql) proof fn lemma_behind_unchanged(may: May)
    ensures
        forall|g: Ground, after: Events| #[trigger]
            may(g, after) ==> behind(may, each_by(unchanged()))(g, after),
{
    assert forall|g: Ground, after: Events| #[trigger] may(g, after) implies behind(
        may,
        each_by(unchanged()),
    )(g, after) by {
        assert(each_by(unchanged())(g, after, after));
        assert(all_alike(after, after));
    }
}

/// A `map` that sets columns of the module's own, which no field reads, to what is
/// said of each row: the events are the ones they were, and the columns hold it.
pub(in crate::cql) proof fn lemma_own_map(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    also: spec_fn(Ground, Record) -> bool,
    may: May,
    says: Seq<Says>,
)
    requires
        flows(input, names, s, may),
        s.by == any_order(),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, None, Seq::empty()),
        says.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> own((#[trigger] of[k]).0@) && !of_the_event(of[k].0@),
        forall|k: int, m: int|
            0 <= k < of.len() && 0 <= m < of.len() && k != m ==> (#[trigger] of[k]).0@ != (
            #[trigger] of[m]).0@,
        forall|k: int|
            0 <= k < of.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of[k]).1,
                says[k],
            ),
        forall|k: int| 0 <= k < of.len() ==> steady(s.query, s.cols, #[trigger] says[k]),
        forall|g: Ground, row: Record, new: Record|
            #![trigger (s.also)(g, new), (s.also)(g, row)]
            sound(g, s.query, s.cols, row) && (s.also)(g, row) && same_columns(row, new) ==> (
            s.also)(g, new),
        forall|g: Ground, row: Record| #[trigger]
            also(g, row) <==> (s.also)(g, row) && forall|k: int|
                0 <= k < of.len() ==> one(value_at(row, (#[trigger] of[k]).0@)) == says[k](
                    asked(g, s.query, s.cols, row),
                ),
    ensures
        flows(j, names, Shape { also, ..s }, behind(may, each_by(unchanged()))),
{
    let t = Shape { also, ..s };
    let values = |q: Asked| says.map_values(|one: Says| one(q));
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        names,
        s.query,
        s.cols,
        (#[trigger] of[k]).1,
        super::fields::nth(values, k),
    ) by {
        let is = super::fields::nth(values, k);
        assert forall|q: Asked| #[trigger] is(q) == says[k](q) by {}
        assert(is =~= says[k]);
    }
    assert forall|w: opentide_semantics::meaning::World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
        has_plans(w, names) && fit(ground(w), s, row) && super::maps::is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            None,
            Seq::empty(),
        ) implies fit(ground(w), t, new) && changes(
        ground(w),
        unchanged(),
        event_of(ground(w), s.query, s.cols, row),
        event_of(ground(w), t.query, t.cols, new),
    ) by {
        lemma_own_row(ground(w), of, s, also, says, row, new);
        let was = event_of(ground(w), s.query, s.cols, row);
        assert(unchanged()(ground(w), was, was));
    }
    assert(super::maps::does_as(s, t, of, None, Seq::empty(), names, values, unchanged()));
    lemma_mapped(j, input, of, None, Seq::empty(), names, s, t, may, values, unchanged());
}

/// A row behind such a `map`.
proof fn lemma_own_row(
    g: Ground,
    of: Seq<(String, Term)>,
    s: Shape,
    also: spec_fn(Ground, Record) -> bool,
    says: Seq<Says>,
    row: Record,
    new: Record,
)
    requires
        fit(g, s, row),
        says.len() == of.len(),
        super::maps::is_behind(
            row,
            new,
            of,
            says.map_values(|one: Says| one(asked(g, s.query, s.cols, row))),
            None,
            Seq::empty(),
        ),
        forall|k: int| 0 <= k < of.len() ==> own((#[trigger] of[k]).0@) && !of_the_event(of[k].0@),
        forall|k: int, m: int|
            0 <= k < of.len() && 0 <= m < of.len() && k != m ==> (#[trigger] of[k]).0@ != (
            #[trigger] of[m]).0@,
        forall|k: int| 0 <= k < of.len() ==> steady(s.query, s.cols, #[trigger] says[k]),
        forall|g: Ground, row: Record, new: Record|
            #![trigger (s.also)(g, new), (s.also)(g, row)]
            sound(g, s.query, s.cols, row) && (s.also)(g, row) && same_columns(row, new) ==> (
            s.also)(g, new),
        forall|g: Ground, row: Record| #[trigger]
            also(g, row) <==> (s.also)(g, row) && forall|k: int|
                0 <= k < of.len() ==> one(value_at(row, (#[trigger] of[k]).0@)) == says[k](
                    asked(g, s.query, s.cols, row),
                ),
    ensures
        sound(g, s.query, s.cols, new),
        also(g, new),
        alike(event_of(g, s.query, s.cols, row), event_of(g, s.query, s.cols, new)),
{
    let set = of.map_values(|one: (String, Term)| one.0@);
    let values = says.map_values(|one: Says| one(asked(g, s.query, s.cols, row)));
    let to = Seq::<(Text, bool)>::empty();
    let none = Seq::<Value>::empty();
    assert(same_columns(row, new)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c)
            == value_at(row, c) by {
            lemma_last(set, c);
            if last_of(set, c) >= 0 {
                let k = last_of(set, c);
                assert(set[k] == of[k].0@);
            }
        }
    }
    assert(sets(row, new, to, none));
    lemma_fields_set(g, s.query, s.cols, row, new, to, none);
    assert(super::layouts::sets_in(s.cols, to) == s.cols);
    let was = event_of(g, s.query, s.cols, row);
    let is = event_of(g, s.query, s.cols, new);
    assert(alike(was, is)) by {
        assert forall|name: Text| name.len() > 0 implies #[trigger] was(name) == #[trigger] is(
            name,
        ) by {
            assert(is(name) == super::layouts::with_all(was, to, none)(name));
        }
    }
    assert forall|k: int| 0 <= k < of.len() implies one(value_at(new, (#[trigger] of[k]).0@))
        == says[k](asked(g, s.query, s.cols, new)) by {
        let c = of[k].0@;
        assert(set[k] == c);
        lemma_last(set, c);
        let m = last_of(set, c);
        assert(set[m] == of[m].0@);
        assert(m == k);
        assert(value_at(new, c) == values[k]);
        assert(steady(s.query, s.cols, says[k]));
        assert(says[k](asked(g, s.query, s.cols, new)) == values[k]);
    }
}

} // verus!

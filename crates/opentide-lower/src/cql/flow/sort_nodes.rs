//! What the rows are before a `keep` puts them in turn: they stand in any order, and
//! the columns that its keys read are set.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

#[cfg(verus_keep_ghost)]
use super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field, is_number, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{each, fewer, first_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::transform::By as Named;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, lemma_own_columns, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_fields_set, lemma_last, of_the_event, sets};
#[cfg(verus_keep_ghost)]
use super::maps::{last_of, lemma_mapped, says_map};
#[cfg(verus_keep_ghost)]
use super::orders::{lemma_seen_from, seen_from};
#[cfg(verus_keep_ghost)]
use super::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::sorts::{
    Key, column_says, key_says, lemma_column_worth, lemma_no_keys, lemma_one_more,
    lemma_order_name, lemma_order_names_apart, order_name, order_says, seen,
};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, in_columns, plain_column};
#[cfg(verus_keep_ghost)]
use super::*;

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

// ---- The keys of `order_by`
/// Whether a field is ordered by the column that holds the time of the events.
pub(in crate::cql) open spec fn timed(cols: Layout, field: Text) -> bool {
    field == "@timestamp"@ && !cols.made.contains(column_of("@timestamp"@)) && !cols.no_time
}

/// What a key is ordered by: the time of the event, or what the field holds.
pub(in crate::cql) open spec fn source_of(cols: Layout, name: Text) -> Says {
    if timed(cols, name) {
        |q: Asked| read(q, "$time"@)
    } else {
        |q: Asked| field(q, name)
    }
}

/// What is true of the way and the source of one key that was asked for.
pub(in crate::cql) open spec fn key_of(
    cols: Layout,
    present: Set<Text>,
    by: Named,
    way: Way,
    source: Says,
) -> bool {
    &&& way.0 == "$time"@ <==> timed(cols, by.field@)
    &&& way.1 == by.descending
    &&& way.3 == (timed(cols, by.field@) || present.contains(by.field@))
    &&& timed(cols, by.field@) ==> way.2 is AsTheyAre
    &&& way.2 is AsTheyAre && !timed(cols, by.field@) ==> by.number && forall|q: Asked|
        q.cols == cols ==> #[trigger] is_number(q, by.field@)
    &&& way.2 is Mixed ==> by.number
    &&& way.2 is Texts ==> !by.number
    &&& source == source_of(cols, by.field@)
}

/// The same of all keys, one by one.
pub(in crate::cql) open spec fn keys_of(
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    ways: Seq<Way>,
    sources: Seq<Says>,
) -> bool {
    &&& ways.len() == by.len()
    &&& sources.len() == by.len()
    &&& forall|k: int|
        0 <= k < by.len() ==> key_of(cols, present, by[k], #[trigger] ways[k], sources[k])
}

/// What is known of the rows once the columns of the keys are set: they have the
/// fields that every row has and, unless the order is lost, the columns of the keys
/// hold what each is ordered by.
pub(in crate::cql) open spec fn ready_also(
    query: Text,
    cols: Layout,
    present: Set<Text>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    lost: bool,
) -> spec_fn(Ground, Record) -> bool {
    |g: Ground, row: Record|
        all_there(present, row) && (!lost ==> in_columns(ways, row) == seen(
            sources,
            asked(g, query, cols, row),
        ))
}

/// The rows as `order_by` leaves them for a `keep`: they are those of `may` in any
/// order, and the keys read of them what they are ordered by.
pub(in crate::cql) open spec fn ready(
    j: formal::Json,
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    may: May,
    order: Seq<Key>,
    back: bool,
    ways: Seq<Way>,
    sources: Seq<Says>,
    lost: bool,
) -> bool {
    let also = ready_also(query, cols, present, ways, sources, lost);
    &&& flows(
        j,
        names,
        Shape { query, cols, by: any_order(), also },
        behind(shuffled(may), each_by(unchanged())),
    )
    &&& order_says(names, query, cols, order, ways, back, also, sources)
}

/// What holds of the columns of the keys made so far: those that are set, and that of
/// the time, hold what their key is ordered by.
pub(in crate::cql) open spec fn also_in(
    query: Text,
    cols: Layout,
    ways: Seq<Way>,
    sources: Seq<Says>,
    keeps: bool,
) -> spec_fn(Ground, Record) -> bool {
    |g: Ground, row: Record|
        forall|k: int|
            0 <= k < ways.len() && (keeps || (#[trigger] ways[k]).0 == "$time"@) ==> one(
                value_at(row, ways[k].0),
            ) == sources[k](asked(g, query, cols, row))
}

/// One more key of an order, over a column that holds what it is ordered by wherever
/// it is set.
pub(in crate::cql) proof fn lemma_next_key(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    more: Seq<Key>,
    ways: Seq<Way>,
    way: Way,
    back: bool,
    sources: Seq<Says>,
    says: Says,
    source: Says,
    keeps: bool,
)
    requires
        order_says(
            names,
            query,
            cols,
            of,
            ways,
            back,
            also_in(query, cols, ways, sources, keeps),
            sources,
        ),
        key_says(names, query, cols, more, way, back, says),
        says == source || (keeps && plain_column(way.0) && says == column_says(way.0)),
    ensures
        order_says(
            names,
            query,
            cols,
            of + more,
            ways.push(way),
            back,
            also_in(query, cols, ways.push(way), sources.push(source), keeps),
            sources.push(source),
        ),
{
    let was = also_in(query, cols, ways, sources, keeps);
    let is = also_in(query, cols, ways.push(way), sources.push(source), keeps);
    assert forall|g: Ground, row: Record| #[trigger] is(g, row) implies was(g, row) by {
        assert forall|k: int|
            0 <= k < ways.len() && (keeps || (#[trigger] ways[k]).0 == "$time"@) implies one(
            value_at(row, ways[k].0),
        ) == sources[k](asked(g, query, cols, row)) by {
            assert(ways.push(way)[k] == ways[k]);
            assert(sources.push(source)[k] == sources[k]);
        }
    }
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] is(g, row) implies says(asked(g, query, cols, row))
        == source(asked(g, query, cols, row)) by {
        if says != source {
            let n = ways.len() as int;
            assert(ways.push(way)[n] == way);
            assert(sources.push(source)[n] == source);
            lemma_reads(g, query, cols, row, way.0);
        }
    }
    lemma_one_more(names, query, cols, of, more, ways, way, back, was, is, sources, says, source);
}

/// An order says the same over rows of which more is known.
pub(in crate::cql) proof fn lemma_says_of_fewer(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    ways: Seq<Way>,
    back: bool,
    also: spec_fn(Ground, Record) -> bool,
    more: spec_fn(Ground, Record) -> bool,
    sources: Seq<Says>,
)
    requires
        order_says(names, query, cols, of, ways, back, also, sources),
        forall|g: Ground, row: Record|
            sound(g, query, cols, row) && #[trigger] more(g, row) ==> also(g, row),
    ensures
        order_says(names, query, cols, of, ways, back, more, sources),
{
}

/// The `map` that sets the columns of the keys, or no node where none is set, leaves
/// the rows ready for a `keep`.
pub(in crate::cql) proof fn lemma_ready(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    present: Set<Text>,
    may: May,
    says: Seq<Says>,
    order: Seq<Key>,
    back: bool,
    ways: Seq<Way>,
    sources: Seq<Says>,
    keeps: bool,
    lost: bool,
)
    requires
        flows(input, names, s, may),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == all_there(present, row),
        of.len() == 0 ==> forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_plan(input, p),
        of.len() > 0 ==> forall|p: means::Plan| #[trigger]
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
        order_says(
            names,
            s.query,
            s.cols,
            order,
            ways,
            back,
            also_in(s.query, s.cols, ways, sources, keeps),
            sources,
        ),
        lost ==> !keeps,
        forall|k: int|
            0 <= k < ways.len() && !lost && !keeps ==> (#[trigger] ways[k]).0 == "$time"@,
        forall|k: int|
            0 <= k < ways.len() && (#[trigger] ways[k]).0 == "$time"@ ==> sources[k] == (|q: Asked|
                read(q, "$time"@)),
        forall|k: int|
            0 <= k < ways.len() && keeps && (#[trigger] ways[k]).0 != "$time"@ ==> exists|m: int|
                0 <= m < of.len() && (#[trigger] of[m]).0@ == ways[k].0 && says[m] == sources[k],
    ensures
        ready(j, names, s.query, s.cols, present, may, order, back, ways, sources, lost),
{
    let (query, cols) = (s.query, s.cols);
    let any = Shape { by: any_order(), ..s };
    let also = ready_also(query, cols, present, ways, sources, lost);
    let was = also_in(query, cols, ways, sources, keeps);
    let made = behind(shuffled(may), each_by(unchanged()));
    lemma_own_columns();
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] also(g, row) implies was(g, row) by {
        assert forall|k: int|
            0 <= k < ways.len() && (keeps || (#[trigger] ways[k]).0 == "$time"@) implies one(
            value_at(row, ways[k].0),
        ) == sources[k](asked(g, query, cols, row)) by {
            if lost {
                lemma_reads(g, query, cols, row, "$time"@);
                super::sort_terms::lemma_one_one(value_at(row, "$time"@));
            } else {
                assert(in_columns(ways, row)[k] == seen(sources, asked(g, query, cols, row))[k]);
            }
        }
    }
    lemma_says_of_fewer(names, query, cols, order, ways, back, was, also, sources);
    lemma_forget(input, names, s, may);
    let set = |g: Ground, row: Record|
        (s.also)(g, row) && forall|k: int|
            0 <= k < of.len() ==> one(value_at(row, (#[trigger] of[k]).0@)) == says[k](
                asked(g, query, cols, row),
            );
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] set(g, row) implies also(g, row) by {
        assert((s.also)(g, row));
        if !lost {
            let q = asked(g, query, cols, row);
            assert forall|k: int| 0 <= k < ways.len() implies #[trigger] in_columns(ways, row)[k]
                == seen(sources, q)[k] by {
                if ways[k].0 == "$time"@ {
                    lemma_reads(g, query, cols, row, "$time"@);
                } else {
                    assert(keeps);
                    let m = choose|m: int|
                        0 <= m < of.len() && (#[trigger] of[m]).0@ == ways[k].0 && says[m]
                            == sources[k];
                }
            }
            assert(in_columns(ways, row) =~= seen(sources, q));
        }
    }
    if of.len() == 0 {
        lemma_as_flows(j, input, names, any, shuffled(may));
        lemma_behind_unchanged(shuffled(may));
        assert forall|g: Ground, row: Record|
            sound(g, query, cols, row) && #[trigger] (any.also)(g, row) implies also(g, row) by {
            assert(set(g, row));
        }
        lemma_weaker(j, names, any, also, shuffled(may), made);
    } else {
        assert forall|g: Ground, row: Record, new: Record|
            #![trigger (any.also)(g, new), (any.also)(g, row)]
            sound(g, query, cols, row) && (any.also)(g, row) && same_columns(row, new) implies (
        any.also)(g, new) by {
            lemma_there_same(present, row, new);
        }
        lemma_own_map(j, input, of, names, any, set, shuffled(may), says);
        lemma_weaker(j, names, Shape { also: set, ..any }, also, made, made);
    }
}

/// A row has the fields that another has where they hold the same columns.
proof fn lemma_there_same(present: Set<Text>, row: Record, new: Record)
    requires
        same_columns(row, new),
        all_there(present, row),
    ensures
        all_there(present, new),
{
    assert forall|name: Text| #[trigger] present.contains(name) implies !(value_at(
        new,
        column_of(name),
    ) is Missing) by {
        super::columns::lemma_columns_apart(name, name);
        assert(value_at(new, column_of(name)) == value_at(row, column_of(name)));
    }
}

// ---- What a term of a key has
/// The term of a field that is not ordered by the time has what the field holds.
pub(in crate::cql) proof fn lemma_reads_field(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    name: Text,
)
    requires
        !timed(cols, name),
        worth_there(names, query, cols, term, |q: Asked| field(q, name)),
    ensures
        worth_there(names, query, cols, term, source_of(cols, name)),
{
    assert(source_of(cols, name) =~= (|q: Asked| field(q, name)));
}

/// The term of the column of the time has what a field ordered by it is ordered by.
pub(in crate::cql) proof fn lemma_reads_time(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    name: Text,
)
    requires
        timed(cols, name),
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> x == means::Term::Field("$time"@, None),
    ensures
        worth_there(names, query, cols, term, source_of(cols, name)),
{
    lemma_column_worth(names, query, cols, term, "$time"@);
    let source = source_of(cols, name);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        term,
        here,
        source(asked(ground(w), query, cols, here.row)),
    ) by {
        let q = asked(ground(w), query, cols, here.row);
        assert(source(q) == column_says("$time"@)(q));
    }
}

/// Two terms that are written alike have the same.
pub(in crate::cql) proof fn lemma_written_alike(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    again: Term,
    says: Says,
)
    requires
        worth_there(names, query, cols, term, says),
        again.formal() == term.formal(),
    ensures
        worth_there(names, query, cols, again, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        again,
        here,
        says(asked(ground(w), query, cols, here.row)),
    ) by {
        assert(worth(w, term, here, says(asked(ground(w), query, cols, here.row))));
    }
}

// ---- One key after another
/// What `order_by` has made of the fields so far.
pub(in crate::cql) ghost struct Made {
    /// The ways of the keys, and what each is ordered by.
    pub found: Seq<Way>,
    pub sources: Seq<Says>,
    /// The columns to set, what each gets, and its number.
    pub set: Seq<(String, Term)>,
    pub says: Seq<Says>,
    pub numbers: Seq<nat>,
}

/// Nothing yet.
pub(in crate::cql) open spec fn nothing() -> Made {
    Made {
        found: Seq::empty(),
        sources: Seq::empty(),
        set: Seq::empty(),
        says: Seq::empty(),
        numbers: Seq::empty(),
    }
}

/// What is made after one field more, whose keys go `way` and are ordered by
/// `source`, where `set` are the columns to set by now and `number` the last given.
pub(in crate::cql) open spec fn grown(
    made: Made,
    way: Way,
    source: Says,
    set: Seq<(String, Term)>,
    number: nat,
) -> Made {
    let more = set.len() > made.set.len();
    Made {
        found: made.found.push(way),
        sources: made.sources.push(source),
        set,
        says: if more {
            made.says.push(source)
        } else {
            made.says
        },
        numbers: if more {
            made.numbers.push(number)
        } else {
            made.numbers
        },
    }
}

/// Whether `made` is right for the first fields of `by`, with `order` their keys.
/// The columns are numbered above `first` and up to `last`.
#[verifier::opaque]
pub(in crate::cql) open spec fn so_far(
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    order: Seq<Key>,
    back: bool,
    keeps: bool,
    lost: bool,
    first: nat,
    last: nat,
    made: Made,
) -> bool {
    let n = made.found.len();
    &&& n <= by.len()
    &&& made.sources.len() == n
    &&& order_says(
        names,
        query,
        cols,
        order,
        made.found,
        back,
        also_in(query, cols, made.found, made.sources, keeps),
        made.sources,
    )
    &&& forall|k: int|
        0 <= k < n ==> key_of(cols, present, by[k], #[trigger] made.found[k], made.sources[k])
    &&& lost ==> !keeps
    &&& !lost && !keeps ==> forall|k: int| 0 <= k < n ==> (#[trigger] made.found[k]).0 == "$time"@
    &&& made.says.len() == made.set.len()
    &&& made.numbers.len() == made.set.len()
    &&& made.set.len() > 0 ==> keeps
    &&& first <= last
    &&& forall|j: int|
        0 <= j < made.numbers.len() ==> first < #[trigger] made.numbers[j] <= last && made.set[j].0@
            == order_name(made.numbers[j])
    &&& forall|i: int, j: int|
        0 <= i < j < made.numbers.len() ==> #[trigger] made.numbers[i] < #[trigger] made.numbers[j]
    &&& forall|j: int|
        0 <= j < made.set.len() ==> worth_there(
            names,
            query,
            cols,
            (#[trigger] made.set[j]).1,
            made.says[j],
        )
    &&& forall|j: int| 0 <= j < made.set.len() ==> steady(query, cols, #[trigger] made.says[j])
    &&& forall|k: int|
        0 <= k < n && keeps && (#[trigger] made.found[k]).0 != "$time"@ ==> exists|j: int|
            0 <= j < made.set.len() && (#[trigger] made.set[j]).0@ == made.found[k].0
                && made.says[j] == made.sources[k]
}

pub(in crate::cql) proof fn lemma_start(
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    back: bool,
    keeps: bool,
    first: nat,
)
    ensures
        so_far(
            names,
            query,
            cols,
            present,
            by,
            Seq::empty(),
            back,
            keeps,
            false,
            first,
            first,
            nothing(),
        ),
{
    reveal(so_far);
    lemma_no_keys(
        names,
        query,
        cols,
        back,
        also_in(query, cols, Seq::empty(), Seq::empty(), keeps),
    );
}

/// One field more. `says` is what its keys read, and `set` the column it is given,
/// where it is kept in one.
pub(in crate::cql) proof fn lemma_step(
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    order: Seq<Key>,
    more: Seq<Key>,
    back: bool,
    keeps: bool,
    lost: bool,
    first: nat,
    last: nat,
    next: nat,
    made: Made,
    way: Way,
    says: Says,
    set: Option<(String, Term)>,
)
    requires
        so_far(names, query, cols, present, by, order, back, keeps, lost, first, last, made),
        made.found.len() < by.len(),
        by[made.found.len() as int].field@.len() > 0,
        key_says(names, query, cols, more, way, back, says),
        key_of(
            cols,
            present,
            by[made.found.len() as int],
            way,
            source_of(cols, by[made.found.len() as int].field@),
        ),
        says == source_of(cols, by[made.found.len() as int].field@) || (keeps && plain_column(way.0)
            && says == column_says(way.0)),
        last <= next,
        set is Some <==> keeps && !timed(cols, by[made.found.len() as int].field@),
        set matches Some(one) ==> {
            &&& last < next
            &&& one.0@ == way.0
            &&& way.0 == order_name(next)
            &&& worth_there(
                names,
                query,
                cols,
                one.1,
                source_of(cols, by[made.found.len() as int].field@),
            )
        },
    ensures
        so_far(
            names,
            query,
            cols,
            present,
            by,
            order + more,
            back,
            keeps,
            lost || !(timed(cols, by[made.found.len() as int].field@) || keeps),
            first,
            next,
            grown(
                made,
                way,
                source_of(cols, by[made.found.len() as int].field@),
                match set {
                    Some(one) => made.set.push(one),
                    None => made.set,
                },
                next,
            ),
        ),
{
    reveal(so_far);
    let i = made.found.len() as int;
    let name = by[i].field@;
    let source = source_of(cols, name);
    let found = made.found.push(way);
    let sources = made.sources.push(source);
    lemma_next_key(
        names,
        query,
        cols,
        order,
        more,
        made.found,
        way,
        back,
        made.sources,
        says,
        source,
        keeps,
    );
    if set is Some {
        lemma_field_steady(query, cols, name);
        assert(source == (|q: Asked| field(q, name)));
    }
    let after_set = match set {
        Some(one) => made.set.push(one),
        None => made.set,
    };
    let after_says = match set {
        Some(one) => made.says.push(source),
        None => made.says,
    };
    assert forall|k: int| 0 <= k < found.len() implies key_of(
        cols,
        present,
        by[k],
        #[trigger] found[k],
        sources[k],
    ) by {
        if k < i {
            assert(found[k] == made.found[k]);
        }
    }
    assert forall|k: int|
        0 <= k < found.len() && keeps && (#[trigger] found[k]).0 != "$time"@ implies exists|j: int|
        0 <= j < after_set.len() && (#[trigger] after_set[j]).0@ == found[k].0 && after_says[j]
            == sources[k] by {
        if k < i {
            assert(found[k] == made.found[k]);
            let j = choose|j: int|
                0 <= j < made.set.len() && (#[trigger] made.set[j]).0@ == made.found[k].0
                    && made.says[j] == made.sources[k];
            assert(after_set[j] == made.set[j]);
            assert(after_says[j] == made.says[j]);
        } else {
            let j = made.set.len() as int;
            assert(after_set[j].0@ == found[k].0);
        }
    }
    assert forall|k: int|
        0 <= k < found.len() && !(lost || !(timed(cols, name) || keeps)) && !keeps implies (
    #[trigger] found[k]).0 == "$time"@ by {
        if k < i {
            assert(found[k] == made.found[k]);
        }
    }
}

/// All fields made, the `map` that sets their columns leaves the rows ready for a
/// `keep`.
pub(in crate::cql) proof fn lemma_done(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    present: Set<Text>,
    may: May,
    by: Seq<Named>,
    order: Seq<Key>,
    back: bool,
    keeps: bool,
    lost: bool,
    first: nat,
    last: nat,
    made: Made,
)
    requires
        flows(input, names, s, may),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == all_there(present, row),
        made.set.len() == 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_plan(input, p),
        made.set.len() > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, made.set, None, Seq::empty()),
        so_far(names, s.query, s.cols, present, by, order, back, keeps, lost, first, last, made),
        made.found.len() == by.len(),
    ensures
        ready(j, names, s.query, s.cols, present, may, order, back, made.found, made.sources, lost),
        keys_of(s.cols, present, by, made.found, made.sources),
{
    reveal(so_far);
    let of = made.set;
    assert forall|a: int, b: int| 0 <= a < of.len() && 0 <= b < of.len() && a != b implies (
    #[trigger] of[a]).0@ != (#[trigger] of[b]).0@ by {
        assert(made.numbers[a] != made.numbers[b]) by {
            if a < b {
                assert(made.numbers[a] < made.numbers[b]);
            } else {
                assert(made.numbers[b] < made.numbers[a]);
            }
        }
        lemma_order_names_apart(made.numbers[a], made.numbers[b]);
    }
    assert forall|a: int| 0 <= a < of.len() implies own((#[trigger] of[a]).0@) && !of_the_event(
        of[a].0@,
    ) by {
        lemma_order_name(made.numbers[a]);
    }
    assert forall|k: int|
        0 <= k < made.found.len() && (#[trigger] made.found[k]).0
            == "$time"@ implies made.sources[k] == (|q: Asked| read(q, "$time"@)) by {
        assert(key_of(s.cols, present, by[k], made.found[k], made.sources[k]));
    }
    lemma_ready(
        j,
        input,
        of,
        names,
        s,
        present,
        may,
        made.says,
        order,
        back,
        made.found,
        made.sources,
        keeps,
        lost,
    );
}

} // verus!

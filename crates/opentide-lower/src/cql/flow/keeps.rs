//! A `map` that keeps only some columns, as the stage that selects fields.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::puts::heeds;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::{rows_asked, selects};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, rows};
#[cfg(verus_keep_ghost)]
use super::columns::*;
#[cfg(verus_keep_ghost)]
use super::fields::nth;
#[cfg(verus_keep_ghost)]
use super::layouts::*;
#[cfg(verus_keep_ghost)]
use super::maps::*;
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, alike, asked, behind, changes, each_by, event_of, fit, flat, flows, sound,
    worth_there,
};

verus! {

/// Whether a selected name becomes a column of its own: an element of an array that is
/// one column, and what is of the event itself while the rows are the events.
pub open spec fn anew(cols: Layout, name: Text) -> bool {
    ||| array_of(cols, name) is Some
    ||| (name == "@id"@ || name == "@ingesttimestamp"@) && !cols.changed && !cols.made.contains(
        column_of(name),
    )
}

/// Whether a selected name keeps the column it has.
pub open spec fn stays(cols: Layout, name: Text) -> bool {
    !cols.lists.contains(column_of(name)) && !anew(cols, name)
}

/// Whether one of some names has this column.
pub open spec fn column_in(names: Seq<Text>, c: Text) -> bool {
    exists|i: int| 0 <= i < names.len() && column_of(#[trigger] names[i]) == c
}

/// What the columns are once some names are selected: those of `left` keep what they
/// hold, and those of `made` are set.
pub open spec fn selected(
    cols: Layout,
    after: Layout,
    left: Seq<Text>,
    made: Seq<Text>,
    numeric: Seq<bool>,
) -> bool {
    &&& after.elements == cols.elements
    &&& after.lists == Set::<Text>::empty()
    &&& after.changed
    &&& after.no_time == (cols.no_time || !left.contains("@timestamp"@))
    &&& forall|c: Text| #[trigger]
        after.made.contains(c) <==> cols.made.contains(c) && column_in(left, c) || column_in(
            made,
            c,
        )
    &&& forall|c: Text| #[trigger]
        after.numbers.contains(c) ==> cols.numbers.contains(c) && column_in(left, c) && !column_in(
            made,
            c,
        ) || exists|i: int|
            #![trigger made[i]]
            0 <= i < made.len() && numeric[i] && column_of(made[i]) == c
}

/// Whether the names that stay and those that are set are what `names` asks for.
pub open spec fn parted(cols: Layout, names: Seq<Text>, left: Seq<Text>, made: Seq<Text>) -> bool {
    &&& forall|n: Text| #[trigger] left.contains(n) <==> names.contains(n) && stays(cols, n)
    &&& forall|n: Text| #[trigger] made.contains(n) <==> names.contains(n) && anew(cols, n)
}

/// What a sound row holds once some fields are selected is what they held.
pub proof fn lemma_selected(
    g: Ground,
    query: Text,
    cols: Layout,
    after: Layout,
    row: Record,
    new: Record,
    names: Seq<Text>,
    left: Seq<Text>,
    made: Seq<Text>,
    numeric: Seq<bool>,
)
    requires
        sound(g, query, cols, row),
        parted(cols, names, left, made),
        selected(cols, after, left, made, numeric),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0,
        numeric.len() == made.len(),
        forall|i: int|
            #![trigger made[i]]
            0 <= i < made.len() ==> value_at(new, column_of(made[i])) == field(
                asked(g, query, cols, row),
                made[i],
            ),
        forall|i: int|
            #![trigger made[i]]
            0 <= i < made.len() && numeric[i] ==> super::super::meaning::is_number(
                asked(g, query, cols, row),
                made[i],
            ),
        forall|c: Text|
            (!own(c) || of_the_event(c)) && !column_in(made, c) ==> #[trigger] value_at(new, c)
                == if of_the_event(c) || column_in(left, c) {
                value_at(row, c)
            } else {
                Value::Missing
            },
    ensures
        sound(g, query, after, new),
        alike(
            event_of(g, query, after, new),
            rows::select(rows_asked(g), event_of(g, query, cols, row), names),
        ),
{
    let q = asked(g, query, cols, row);
    lemma_seen(g, query, cols, row);
    lemma_own_columns();
    // What is set is a field of the query's, with what it held.
    assert forall|c: Text| #[trigger] column_in(made, c) implies !own(c) && flat(value_at(new, c))
        && value_at(new, c) == opentide_semantics::value::one(value_at(new, c)) && one_string(
        value_at(new, c),
    ) by {
        let i = choose|i: int| 0 <= i < made.len() && column_of(#[trigger] made[i]) == c;
        assert(made.contains(made[i]));
        assert(names.contains(made[i]));
        let k = names.index_of(made[i]);
        assert(names[k].len() > 0);
        lemma_columns_apart(made[i], made[i]);
        lemma_field_settled(g, query, cols, row, made[i]);
    }
    assert(seems(after, new)) by {
        assert forall|c: Text| #[trigger] after.numbers.contains(c) implies !own(c)
            && after.made.contains(c) && !after.lists.contains(c) && (numeral(
            opentide_semantics::value::one(value_at(new, c)),
        ) || opentide_semantics::value::one(value_at(new, c)) is Missing) by {
            if exists|i: int|
                #![trigger made[i]]
                0 <= i < made.len() && numeric[i] && column_of(made[i]) == c {
                let i = choose|i: int|
                    #![trigger made[i]]
                    0 <= i < made.len() && numeric[i] && column_of(made[i]) == c;
                assert(column_in(made, c));
                assert(made.contains(made[i]));
                let k = names.index_of(made[i]);
                assert(names[k].len() > 0);
                lemma_field_settled(g, query, cols, row, made[i]);
            } else {
                assert(cols.numbers.contains(c) && column_in(left, c));
                assert(!own(c));
                assert(value_at(new, c) == value_at(row, c));
            }
        }
        assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(new, c)) by {
            if !column_in(made, c) && !(of_the_event(c) || column_in(left, c)) {
                assert(value_at(new, c) is Missing);
            }
        }
        assert forall|c: Text| !own(c) implies one_string(#[trigger] value_at(new, c)) by {
            if column_in(made, c) {
            } else if column_in(left, c) {
                let i = choose|i: int| 0 <= i < left.len() && column_of(#[trigger] left[i]) == c;
                assert(left.contains(left[i]));
                assert(stays(cols, left[i]));
                assert(!cols.lists.contains(c));
                assert(value_at(new, c) == value_at(row, c));
            } else {
                assert(value_at(new, c) is Missing);
            }
        }
    }
    lemma_seen(g, query, after, new);
    let (was, is) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    let meant = rows::select(rows_asked(g), was, names);
    assert forall|n: Text| n.len() > 0 implies #[trigger] is(n) == #[trigger] meant(n) by {
        let c = column_of(n);
        lemma_columns_apart(n, n);
        lemma_at_names();
        assert(is(n) == seen(after, new, n));
        assert(was(n) == seen(cols, row, n));
        assert(array_of(after, n) is None);
        assert(column_in(made, c) <==> made.contains(n)) by {
            if column_in(made, c) {
                let i = choose|i: int| 0 <= i < made.len() && column_of(#[trigger] made[i]) == c;
                lemma_columns_apart(made[i], n);
            }
            if made.contains(n) {
                assert(column_of(made[made.index_of(n)]) == c);
            }
        }
        assert(column_in(left, c) <==> left.contains(n)) by {
            if column_in(left, c) {
                let i = choose|i: int| 0 <= i < left.len() && column_of(#[trigger] left[i]) == c;
                lemma_columns_apart(left[i], n);
            }
            if left.contains(n) {
                assert(column_of(left[left.index_of(n)]) == c);
            }
        }
        if made.contains(n) {
            let i = made.index_of(n);
            assert(value_at(new, column_of(made[i])) == field(q, made[i]));
            lemma_field_settled(g, query, cols, row, n);
            assert(was(n) == field(q, n));
            assert(after.made.contains(c));
            assert(is(n) == opentide_semantics::value::one(value_at(new, c)));
        } else {
            // A column of the event's own, or one kept, or none.
            let held = if column_in(left, c) {
                value_at(row, c)
            } else {
                Value::Missing
            };
            assert(value_at(new, c) == held);
            assert(of_the_event("$time"@) && of_the_event("$arrived"@) && of_the_event("$id"@));
            assert(!column_in(made, "$time"@) && !column_in(made, "$arrived"@) && !column_in(
                made,
                "$id"@,
            )) by {
                assert forall|i: int| 0 <= i < made.len() implies !own(
                    column_of(#[trigger] made[i]),
                ) by {
                    lemma_columns_apart(made[i], made[i]);
                }
            }
            assert(value_at(new, "$time"@) == value_at(row, "$time"@));
            if names.contains(n) {
                assert(!anew(cols, n));
            }
        }
    }
}

/// A `map` that sets the names that become columns and keeps those that stay, with the
/// columns of the module's own that are read, is `select()` of the names.
pub proof fn lemma_select_flows(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    keep: Seq<Text>,
    plans: Names,
    s: Shape,
    after: Layout,
    also: spec_fn(Ground, Record) -> bool,
    may: May,
    keys: Seq<Text>,
    names: Seq<Text>,
    left: Seq<Text>,
    made: Seq<Text>,
    numeric: Seq<bool>,
)
    requires
        flows(input, plans, s, may),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, Some(keep), Seq::empty()),
        parted(s.cols, names, left, made),
        selected(s.cols, after, left, made, numeric),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0,
        numeric.len() == made.len(),
        of.len() == made.len(),
        forall|i: int| 0 <= i < made.len() ==> (#[trigger] of[i]).0@ == column_of(made[i]),
        forall|i: int|
            0 <= i < made.len() ==> worth_there(
                plans,
                s.query,
                s.cols,
                (#[trigger] of[i]).1,
                |q: super::super::meaning::Asked| field(q, made[i]),
            ),
        forall|i: int|
            #![trigger made[i]]
            0 <= i < made.len() && numeric[i] ==> forall|q: super::super::meaning::Asked|
                q.cols == s.cols ==> #[trigger] super::super::meaning::is_number(q, made[i]),
        forall|c: Text|
            (!own(c) || of_the_event(c)) ==> (#[trigger] keep.contains(c) <==> of_the_event(c)
                || column_in(left, c)),
        heeds(s.by, keys),
        forall|i: int| 0 <= i < keys.len() ==> own(#[trigger] keys[i]) && keep.contains(keys[i]),
        // What else is known of a row behind it.
        forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, plans), fit(ground(w), s, row), also(ground(w), new)]
            has_plans(w, plans) && fit(ground(w), s, row) && (forall|c: Text|
                !column_in(made, c) && keep.contains(c) ==> #[trigger] value_at(new, c) == value_at(
                    row,
                    c,
                )) ==> also(ground(w), new),
    ensures
        flows(j, plans, Shape { cols: after, also, ..s }, behind(may, selects(names))),
{
    let t = Shape { cols: after, also, ..s };
    let values = |q: super::super::meaning::Asked| Seq::new(made.len(), |i: int| field(q, made[i]));
    let does = |g: Ground, x: Event, y: Event| y == rows::select(rows_asked(g), x, names);
    let set = of.map_values(|one: (String, Term)| one.0@);
    assert(set =~= columns_of_names(made));
    // What stands in a column behind the node.
    assert forall|row: Record, new: Record, vs: Seq<Value>, c: Text|
        #![trigger is_behind(row, new, of, vs, Some(keep), Seq::empty()), value_at(new, c)]
        is_behind(row, new, of, vs, Some(keep), Seq::empty()) && !column_in(
            made,
            c,
        ) implies value_at(new, c) == if keep.contains(c) {
        value_at(row, c)
    } else {
        Value::Missing
    } by {
        lemma_last(set, c);
        assert(value_at(new, c) == then_holds(row, set, vs, Some(keep), Seq::empty(), c));
        if set.contains(c) {
            let i = set.index_of(c);
            assert(column_of(made[i]) == c);
        }
    }
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        plans,
        s.query,
        s.cols,
        (#[trigger] of[k]).1,
        nth(values, k),
    ) by {
        let is = |q: super::super::meaning::Asked| field(q, made[k]);
        assert(nth(values, k) =~= is);
    }
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, plans), fit(ground(w), s, row), fit(ground(w), t, new)]
        has_plans(w, plans) && fit(ground(w), s, row) && is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            Some(keep),
            Seq::empty(),
        ) implies fit(ground(w), t, new) && changes(
        ground(w),
        does,
        event_of(ground(w), s.query, s.cols, row),
        event_of(ground(w), t.query, t.cols, new),
    ) by {
        let g = ground(w);
        let q = asked(g, s.query, s.cols, row);
        let vs = values(q);
        assert forall|i: int| #![trigger made[i]] 0 <= i < made.len() implies value_at(
            new,
            column_of(made[i]),
        ) == field(q, made[i]) by {
            let c = column_of(made[i]);
            lemma_last(set, c);
            assert(set[i] == c);
            assert(set.contains(c));
            let at = last_of(set, c);
            assert(value_at(new, c) == then_holds(row, set, vs, Some(keep), Seq::empty(), c));
            assert(column_of(made[at]) == column_of(made[i]));
            lemma_columns_apart(made[at], made[i]);
        }
        assert forall|i: int|
            #![trigger made[i]]
            0 <= i < made.len() && numeric[i] implies super::super::meaning::is_number(
            q,
            made[i],
        ) by {}
        assert forall|c: Text|
            (!own(c) || of_the_event(c)) && !column_in(made, c) implies #[trigger] value_at(new, c)
            == if of_the_event(c) || column_in(left, c) {
            value_at(row, c)
        } else {
            Value::Missing
        } by {
            assert(is_behind(row, new, of, vs, Some(keep), Seq::empty()));
            assert(keep.contains(c) <==> of_the_event(c) || column_in(left, c));
        }
        lemma_selected(g, s.query, s.cols, after, row, new, names, left, made, numeric);
        let was = event_of(g, s.query, s.cols, row);
        let is = event_of(g, t.query, t.cols, new);
        assert(does(g, was, rows::select(rows_asked(g), was, names)));
        assert(alike(rows::select(rows_asked(g), was, names), is));
        assert forall|c: Text| !column_in(made, c) && keep.contains(c) implies #[trigger] value_at(
            new,
            c,
        ) == value_at(row, c) by {
            assert(is_behind(row, new, of, vs, Some(keep), Seq::empty()));
        }
        assert(also(g, new));
    }
    assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
        #![trigger has_plans(w, plans), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
        {
            &&& has_plans(w, plans)
            &&& fit(ground(w), s, a)
            &&& fit(ground(w), s, b)
            &&& is_behind(
                a,
                x,
                of,
                values(asked(ground(w), s.query, s.cols, a)),
                Some(keep),
                Seq::empty(),
            )
            &&& is_behind(
                b,
                y,
                of,
                values(asked(ground(w), s.query, s.cols, b)),
                Some(keep),
                Seq::empty(),
            )
        } implies (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b) by {
        assert forall|c: Text| #[trigger] keys.contains(c) implies value_at(x, c) == value_at(a, c)
            && value_at(y, c) == value_at(b, c) by {
            let i = keys.index_of(c);
            assert(own(keys[i]) && keep.contains(keys[i]));
            assert(!column_in(made, c)) by {
                if column_in(made, c) {
                    let k = choose|k: int|
                        0 <= k < made.len() && column_of(#[trigger] made[k]) == c;
                    lemma_columns_apart(made[k], made[k]);
                }
            }
            assert(is_behind(
                a,
                x,
                of,
                values(asked(ground(w), s.query, s.cols, a)),
                Some(keep),
                Seq::empty(),
            ));
            assert(is_behind(
                b,
                y,
                of,
                values(asked(ground(w), s.query, s.cols, b)),
                Some(keep),
                Seq::empty(),
            ));
        }
    }
    lemma_mapped(j, input, of, Some(keep), Seq::empty(), plans, s, t, may, values, does);
    assert(each_by(does) =~= selects(names));
}

/// The columns of some names.
pub open spec fn columns_of_names(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|n: Text| column_of(n))
}

} // verus!

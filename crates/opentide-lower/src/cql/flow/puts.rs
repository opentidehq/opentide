//! A `map` that sets fields of LogScale's, and columns of the module's own beside
//! them, as a stage that sets those fields.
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
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, column_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_columns_apart, settled};
#[cfg(verus_keep_ghost)]
use super::layouts::*;
#[cfg(verus_keep_ghost)]
use super::maps::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// Whether an order of rows reads no other columns than these.
pub open spec fn heeds(by: By, of: Seq<Text>) -> bool {
    forall|g: Ground, a: Record, b: Record, x: Record, y: Record|
        #![trigger by(g, a, b), by(g, x, y)]
        (forall|c: Text| #[trigger]
            of.contains(c) ==> value_at(x, c) == value_at(a, c) && value_at(y, c) == value_at(b, c))
            ==> by(g, x, y) == by(g, a, b)
}

/// The columns that a `map` sets: those of some fields, and behind them columns of the
/// module's own that no field and no order reads.
pub open spec fn puts(of: Seq<(String, Term)>, to: Seq<(Text, bool)>, keys: Seq<Text>) -> bool {
    &&& to.len() <= of.len()
    &&& forall|i: int| 0 <= i < to.len() ==> (#[trigger] of[i]).0@ == column_of(to[i].0)
    &&& forall|i: int|
        to.len() <= i < of.len() ==> own((#[trigger] of[i]).0@) && !of_the_event(of[i].0@)
            && !keys.contains(of[i].0@)
}

/// What a stage makes of an event whose fields it sets.
pub open spec fn sets_as(
    names: Names,
    s: Shape,
    to: Seq<(Text, bool)>,
    values: spec_fn(Asked) -> Seq<Value>,
    does: spec_fn(Ground, Event, Event) -> bool,
) -> bool {
    forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) ==> {
            let was = event_of(ground(w), s.query, s.cols, row);
            changes(
                ground(w),
                does,
                was,
                with_all(was, to, values(asked(ground(w), s.query, s.cols, row))),
            )
        }
}

/// The columns behind such a `map`.
pub proof fn lemma_puts(of: Seq<(String, Term)>, to: Seq<(Text, bool)>, keys: Seq<Text>, c: Text)
    requires
        puts(of, to, keys),
    ensures
        ({
            let set = of.map_values(|one: (String, Term)| one.0@);
            &&& !own(c) || of_the_event(c) ==> last_of(set, c) == last_of(columns_of(to), c)
            &&& own(c) && keys.contains(c) ==> last_of(set, c) == -1
        }),
    decreases of.len(),
{
    let set = of.map_values(|one: (String, Term)| one.0@);
    if of.len() > 0 {
        let less = of.drop_last();
        assert(less.map_values(|one: (String, Term)| one.0@) =~= set.drop_last());
        assert(set.last() == of.last().0@);
        if to.len() == of.len() {
            let few = to.drop_last();
            assert(columns_of(to).drop_last() =~= columns_of(few));
            assert(columns_of(to).last() == column_of(to.last().0));
            lemma_columns_apart(to.last().0, to.last().0);
            assert(of[of.len() - 1].0@ == column_of(to[of.len() - 1].0));
            assert(puts(less, few, keys)) by {
                assert forall|i: int| 0 <= i < few.len() implies (#[trigger] less[i]).0@
                    == column_of(few[i].0) by {
                    assert(less[i] == of[i]);
                }
            }
            lemma_puts(less, few, keys, c);
        } else {
            assert(puts(less, to, keys)) by {
                assert forall|i: int| 0 <= i < to.len() implies (#[trigger] less[i]).0@
                    == column_of(to[i].0) by {
                    assert(less[i] == of[i]);
                }
                assert forall|i: int| to.len() <= i < less.len() implies own(
                    (#[trigger] less[i]).0@,
                ) && !of_the_event(less[i].0@) && !keys.contains(less[i].0@) by {
                    assert(less[i] == of[i]);
                }
            }
            lemma_puts(less, to, keys, c);
            assert(own(of[of.len() - 1].0@));
        }
    }
}

/// A `map` that sets some fields is the stage that sets them.
#[verifier::spinoff_prover]
pub proof fn lemma_puts_flows(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    also: spec_fn(Ground, Record) -> bool,
    may: May,
    keys: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: spec_fn(Asked) -> Seq<Value>,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        flows(input, names, s, may),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, None, Seq::empty()),
        puts(of, to, keys),
        heeds(s.by, keys),
        forall|i: int| 0 <= i < keys.len() ==> own(#[trigger] keys[i]),
        forall|i: int| 0 <= i < to.len() ==> can_set(s.cols, (#[trigger] to[i]).0),
        forall|q: Asked| (#[trigger] values(q)).len() == of.len(),
        forall|k: int|
            0 <= k < of.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of[k]).1,
                super::fields::nth(values, k),
            ),
        forall|k: int|
            0 <= k < to.len() && (exists|x: means::Term| #[trigger] says_term(of[k].1.formal(), x))
                ==> holds_field(
                names,
                s.query,
                s.cols,
                super::fields::nth(values, k),
                (#[trigger] to[k]).1,
            ),
        sets_as(names, s, to, values, does),
        // What else is known of a row behind it.
        forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row), also(ground(w), new)]
            has_plans(w, names) && fit(ground(w), s, row) && is_behind(
                row,
                new,
                of,
                values(asked(ground(w), s.query, s.cols, row)),
                None,
                Seq::empty(),
            ) ==> also(ground(w), new),
    ensures
        flows(j, names, Shape { cols: sets_in(s.cols, to), also, ..s }, behind(may, each_by(does))),
{
    let t = Shape { cols: sets_in(s.cols, to), also, ..s };
    if exists|p: means::Plan| #[trigger] says_plan(j, p) {
        let p = choose|p: means::Plan| #[trigger] says_plan(j, p);
        assert(says_map(p, input, of, None, Seq::empty()));
        assert forall|w: World, row: Record, new: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row), fit(ground(w), t, new)]
            has_plans(w, names) && fit(ground(w), s, row) && is_behind(
                row,
                new,
                of,
                values(asked(ground(w), s.query, s.cols, row)),
                None,
                Seq::empty(),
            ) implies fit(ground(w), t, new) && changes(
            ground(w),
            does,
            event_of(ground(w), s.query, s.cols, row),
            event_of(ground(w), t.query, t.cols, new),
        ) by {
            let g = ground(w);
            let q = asked(g, s.query, s.cols, row);
            let given = values(q).take(to.len() as int);
            assert forall|i: int| 0 <= i < to.len() implies can_set(s.cols, (#[trigger] to[i]).0)
                && settled(given[i]) && one_string(given[i]) && (to[i].1 ==> numeral(given[i])
                || given[i] is Missing) by {
                let is = super::fields::nth(values, i);
                assert(says_term(of[i].1.formal(), p->Map_set[i].1));
                assert(holds_field(names, s.query, s.cols, is, to[i].1));
                assert(settled(is(q)));
                assert(one_string(is(q)));
            }
            assert(sets(row, new, to, given)) by {
                assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(
                    new,
                    c,
                ) == {
                    let i = last_of(columns_of(to), c);
                    if i >= 0 {
                        given[i]
                    } else {
                        value_at(row, c)
                    }
                } by {
                    lemma_puts(of, to, keys, c);
                    lemma_last(columns_of(to), c);
                }
            }
            lemma_fields_set(g, s.query, s.cols, row, new, to, given);
            let was = event_of(g, s.query, s.cols, row);
            let (all, few) = (with_all(was, to, values(q)), with_all(was, to, given));
            assert forall|name: Text| name.len() > 0 implies #[trigger] all(name) == #[trigger] few(
                name,
            ) by {
                lemma_last(columns_of(to), column_of(name));
            }
            assert(changes(g, does, was, all));
            let made = choose|made: Event| #[trigger] does(g, was, made) && alike(made, all);
            let is = event_of(g, t.query, t.cols, new);
            assert forall|name: Text| name.len() > 0 implies #[trigger] made(name) == #[trigger] is(
                name,
            ) by {
                assert(made(name) == all(name));
                assert(all(name) == few(name));
                assert(is(name) == few(name));
            }
            assert(also(g, new));
        }
        assert forall|w: World, a: Record, b: Record, x: Record, y: Record|
            #![trigger has_plans(w, names), (t.by)(ground(w), x, y), (s.by)(ground(w), a, b)]
            {
                &&& has_plans(w, names)
                &&& fit(ground(w), s, a)
                &&& fit(ground(w), s, b)
                &&& is_behind(
                    a,
                    x,
                    of,
                    values(asked(ground(w), s.query, s.cols, a)),
                    None,
                    Seq::empty(),
                )
                &&& is_behind(
                    b,
                    y,
                    of,
                    values(asked(ground(w), s.query, s.cols, b)),
                    None,
                    Seq::empty(),
                )
            } implies (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b) by {
            assert forall|c: Text| #[trigger] keys.contains(c) implies value_at(x, c) == value_at(
                a,
                c,
            ) && value_at(y, c) == value_at(b, c) by {
                lemma_puts(of, to, keys, c);
            }
        }
        assert(does_as(s, t, of, None, Seq::empty(), names, values, does));
        lemma_mapped(j, input, of, None, Seq::empty(), names, s, t, may, values, does);
    } else {
        reveal(table_of);
    }
}

} // verus!

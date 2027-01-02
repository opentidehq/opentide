//! What the stages of one family do to a flow (S-C: parsed texts). It declares its own
//! modules, so that no two families edit one list.
//!
//! `beta:param()`: the field a parameter is read to, which is the value the run has for the
//! parameter, and stays where the run has none.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::seen::parameter_said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, column_of, field, open_name};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::assigned;
#[cfg(verus_keep_ghost)]
use super::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::columns::settled;
#[cfg(verus_keep_ghost)]
use super::fields_set::{each_of, lemma_with_named, writes};
#[cfg(verus_keep_ghost)]
use super::layouts::{columns_of, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::{
    Says, Shape, alike, asked, changes, event_of, fit, holds_field, sound, vendors, worth_there,
};

verus! {

/// What the run has for the parameter of `beta:param()`.
pub open spec fn param_given(g: Ground, parameter: Text) -> Value {
    parameter_said(g.env, parameter)
}

/// What `beta:param()` gives its field: the value the run has, and what the field held
/// where there is none.
pub open spec fn param_says(name: Text, parameter: Text) -> Says {
    |q: Asked| or_else(parameter_said(q.env, parameter), field(q, name))
}

/// A term that is the run's value of the parameter has that value at every row, and it
/// is one that a field holds.
pub proof fn lemma_param_worth(
    names: Names,
    query: Text,
    cols: super::super::meaning::Layout,
    left: Term,
    parameter: Text,
)
    requires
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
        forall|w: World, s: opentide_semantics::env::Scope|
            #![trigger worth(w, left, s, parameter_said(w.env, parameter))]
            admits(w.module, w.env) && super::super::seen::vendors(w.env) ==> worth(
                w,
                left,
                s,
                parameter_said(w.env, parameter),
            ),
    ensures
        worth_there(names, query, cols, left, |q: Asked| parameter_said(q.env, parameter)),
        holds_field(names, query, cols, |q: Asked| parameter_said(q.env, parameter), false),
{
    assert forall|w: World, here: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        left,
        here,
        parameter_said(asked(ground(w), query, cols, here.row).env, parameter),
    ) by {
        let q = asked(ground(w), query, cols, here.row);
        assert(q.env == w.env);
        assert((names.given)(ground(w)));
        assert(vendors(ground(w)));
    }
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = parameter_said(asked(ground(w), query, cols, row).env, parameter);
        settled(v) && one_string(v)
    } by {
        let q = asked(ground(w), query, cols, row);
        assert(q.env == w.env);
        assert((names.given)(ground(w)));
        assert(vendors(ground(w)));
        let v = parameter_said(w.env, parameter);
        assert(v is Str || v is Missing);
        reveal_with_fuel(one, 1);
    }
}

/// What it may do to an event: where the run has a value for the parameter, one text or
/// none, the field is that text, and stays where there is none.
pub open spec fn param_done(name: Text, parameter: Text) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        (param_given(g, parameter) is Str || param_given(g, parameter) is Missing) && y == assigned(
            x,
            name,
            param_given(g, parameter),
        )
}

/// What `beta:param()` writes is what the page says: the field is the value of the
/// parameter, and stays as it was where the run has none.
pub proof fn lemma_param_sets(names: Names, s: Shape, name: Text, parameter: Text)
    requires
        name.len() > 0,
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
    ensures
        sets_as(
            names,
            s,
            unnumbered(seq![name]),
            each_of(|k: int| param_says(name, parameter), 1),
            param_done(name, parameter),
        ),
{
    let says = |k: int| param_says(name, parameter);
    let fields = unnumbered(seq![name]);
    assert(fields =~= seq![(name, false)]);
    let each = each_of(says, 1);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(
            ground(w),
            param_done(name, parameter),
            was,
            with_all(was, fields, each(asked(ground(w), s.query, s.cols, row))),
        )
    } by {
        let g = ground(w);
        let was = event_of(g, s.query, s.cols, row);
        let q = asked(g, s.query, s.cols, row);
        assert(g.env == q.env);
        assert((names.given)(g));
        assert(vendors(g));
        let v = param_given(g, parameter);
        assert(v is Str || v is Missing);
        let values = each(q);
        assert(values =~= seq![param_says(name, parameter)(q)]);
        let new = with_all(was, fields, values);
        let made = assigned(was, name, v);
        assert(param_done(name, parameter)(g, was, made));
        assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == #[trigger] new(n) by {
            lemma_with_named(was, fields, values, n);
            let i = last_of(columns_of(fields), column_of(n));
            assert(was(n) == field(q, n));
            if i >= 0 {
                assert(fields[i].0 == n);
                assert(n == name);
                assert(values[i] == param_says(name, parameter)(q));
            } else {
                assert(fields[0].0 == name);
                assert(n != name);
            }
        }
        assert(alike(made, new));
    }
}

} // verus!

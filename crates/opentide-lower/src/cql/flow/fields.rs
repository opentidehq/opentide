//! What the function that sets fields asks of its caller, and what it gives.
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
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::assigned;
#[cfg(verus_keep_ghost)]
use super::super::steps::Field;
#[cfg(verus_keep_ghost)]
use super::super::{Kept, all_there, shape_of};
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_columns_apart};
#[cfg(verus_keep_ghost)]
use super::layouts::*;
#[cfg(verus_keep_ghost)]
use super::maps::*;
#[cfg(verus_keep_ghost)]
use super::puts::*;
#[cfg(verus_keep_ghost)]
use super::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::ways::{by_keys, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// The names of some fields, and whether each is a number.
pub(in crate::cql) open spec fn fields_of(fields: Seq<Field>) -> Seq<(Text, bool)> {
    fields.map_values(|one: Field| (one.name@, one.number))
}

/// Whether these can be set beside each other: fields that a query may set, and columns
/// of the module's own that nothing reads yet.
pub(in crate::cql) open spec fn may_put(
    s: Shape,
    kept: Kept,
    fields: Seq<Field>,
    more: Seq<(String, Term)>,
) -> bool {
    &&& forall|i: int| 0 <= i < fields.len() ==> can_set(s.cols, (#[trigger] fields[i]).name@)
    &&& forall|i: int|
        0 <= i < more.len() ==> own((#[trigger] more[i]).0@) && !of_the_event(more[i].0@)
            && !columns(kept.1).contains(more[i].0@)
}

/// Whether the terms have these values, a field holds what is said to be in it, and
/// the stage does that to an event.
pub(in crate::cql) open spec fn put_says(
    names: Names,
    s: Shape,
    fields: Seq<Field>,
    more: Seq<(String, Term)>,
    values: spec_fn(Asked) -> Seq<Value>,
    does: spec_fn(Ground, Event, Event) -> bool,
) -> bool {
    &&& forall|q: Asked| (#[trigger] values(q)).len() == fields.len() + more.len()
    &&& forall|k: int|
        0 <= k < fields.len() ==> worth_there(
            names,
            s.query,
            s.cols,
            (#[trigger] fields[k]).value,
            nth(values, k),
        )
    &&& forall|k: int|
        0 <= k < more.len() ==> worth_there(
            names,
            s.query,
            s.cols,
            (#[trigger] more[k]).1,
            nth(values, fields.len() + k),
        )
    &&& forall|k: int|
        0 <= k < fields.len() && (exists|x: means::Term| #[trigger]
            says_term((#[trigger] fields[k]).value.formal(), x)) ==> holds_field(
            names,
            s.query,
            s.cols,
            nth(values, k),
            fields[k].number,
        )
    &&& sets_as(names, s, fields_of(fields), values, does)
}

/// The node that sets them is the stage.
pub(in crate::cql) proof fn lemma_put(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    fields: Seq<Field>,
    more: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    kept: Kept,
    after: Kept,
    may: May,
    values: spec_fn(Asked) -> Seq<Value>,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        s == shape_of(s.query, s.cols, kept),
        super::ways::all_own(kept.1),
        flows(input, names, s, may),
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of))]),
        may_put(s, kept, fields, more),
        put_says(names, s, fields, more, values, does),
        of.len() == fields.len() + more.len(),
        forall|i: int|
            0 <= i < fields.len() ==> (#[trigger] of[i]).0@ == column_of(fields[i].name@) && of[i].1
                == fields[i].value,
        forall|i: int| 0 <= i < more.len() ==> of[fields.len() + i] == #[trigger] more[i],
        after.1 == kept.1,
        forall|n: Text| #[trigger]
            after.0.contains(n) ==> kept.0.contains(n) && forall|i: int|
                0 <= i < fields.len() ==> (#[trigger] fields[i]).name@ != n,
    ensures
        flows(
            j,
            names,
            shape_of(s.query, sets_in(s.cols, fields_of(fields)), after),
            behind(may, each_by(does)),
        ),
{
    let (to, keys) = (fields_of(fields), columns(kept.1));
    let also = |g: Ground, row: Record| all_there(after.0, row);
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies says_map(
        p,
        input,
        of,
        None,
        Seq::empty(),
    ) by {
        lemma_sets(j, input, of, p);
    }
    lemma_by_keys(kept.1, false);
    assert(puts(of, to, keys)) by {
        assert forall|i: int| 0 <= i < to.len() implies (#[trigger] of[i]).0@ == column_of(
            to[i].0,
        ) by {}
        assert forall|i: int| to.len() <= i < of.len() implies own((#[trigger] of[i]).0@)
            && !of_the_event(of[i].0@) && !keys.contains(of[i].0@) by {
            assert(of[i] == more[i - fields.len()]);
        }
    }
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        names,
        s.query,
        s.cols,
        (#[trigger] of[k]).1,
        nth(values, k),
    ) by {
        if k >= fields.len() {
            let i = k - fields.len();
            assert(of[k] == more[i]);
            assert(fields.len() + i == k);
        } else {
            assert(of[k].1 == fields[k].value);
        }
    }
    assert forall|k: int|
        0 <= k < to.len() && (exists|x: means::Term| #[trigger]
            says_term(of[k].1.formal(), x)) implies holds_field(
        names,
        s.query,
        s.cols,
        nth(values, k),
        (#[trigger] to[k]).1,
    ) by {
        assert(of[k].1 == fields[k].value);
    }
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), also(ground(w), new)]
        has_plans(w, names) && fit(ground(w), s, row) && is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            None,
            Seq::empty(),
        ) implies also(ground(w), new) by {
        assert((s.also)(ground(w), row));
        assert(all_there(kept.0, row));
        assert forall|n: Text| #[trigger] after.0.contains(n) implies !(value_at(
            new,
            column_of(n),
        ) is Missing) by {
            lemma_puts(of, to, keys, column_of(n));
            lemma_last_name(to, n);
            lemma_columns_apart(n, n);
            let i = last_of(columns_of(to), column_of(n));
            if i >= 0 {
                assert(fields[i].name@ == n);
            }
            assert(kept.0.contains(n));
        }
    }
    lemma_puts_flows(j, input, of, names, s, also, may, keys, to, values, does);
}

/// One value alone.
pub open spec fn alone(says: Says) -> Each {
    |q: Asked| seq![says(q)]
}

/// One field that keeps what it held where there is no value is `field := value`.
pub(in crate::cql) proof fn lemma_assigned(
    names: Names,
    s: Shape,
    kept: Kept,
    one: Field,
    says: Says,
)
    requires
        can_set(s.cols, one.name@),
        worth_there(
            names,
            s.query,
            s.cols,
            one.value,
            |q: Asked| or_else(says(q), field(q, one.name@)),
        ),
        (exists|x: means::Term| #[trigger] says_term(one.value.formal(), x)) ==> holds_field(
            names,
            s.query,
            s.cols,
            |q: Asked| or_else(says(q), field(q, one.name@)),
            one.number,
        ),
    ensures
        may_put(s, kept, seq![one], Seq::empty()),
        put_says(
            names,
            s,
            seq![one],
            Seq::empty(),
            alone(|q: Asked| or_else(says(q), field(q, one.name@))),
            assigns(one.name@, says),
        ),
{
    let is = |q: Asked| or_else(says(q), field(q, one.name@));
    let values = alone(is);
    assert forall|k: int| k == 0 implies is == #[trigger] nth(values, k) by {
        assert(nth(values, 0) =~= is);
    }
    lemma_assigns(names, s, one, says);
}

/// One of several values.
pub open spec fn nth(values: Each, k: int) -> Says {
    |q: Asked| values(q)[k]
}

/// What the stage makes of an event is that event with the field set.
proof fn lemma_assigns(names: Names, s: Shape, one: Field, says: Says)
    ensures
        sets_as(
            names,
            s,
            fields_of(seq![one]),
            alone(|q: Asked| or_else(says(q), field(q, one.name@))),
            assigns(one.name@, says),
        ),
{
    let to = fields_of(seq![one]);
    let is = |q: Asked| or_else(says(q), field(q, one.name@));
    let values = alone(is);
    let does = assigns(one.name@, says);
    let c = column_of(one.name@);
    assert(columns_of(to) =~= seq![c]);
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
        let new = with_all(was, to, values(q));
        let made = assigned(was, one.name@, says(q));
        assert(is_row(g, q, was));
        assert(does(g, was, made));
        assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == #[trigger] new(n) by {
            lemma_last(columns_of(to), column_of(n));
            lemma_columns_apart(n, one.name@);
            if n == one.name@ {
                assert(columns_of(to)[0] == column_of(n));
                assert(columns_of(to).contains(column_of(n)));
            }
        }
        assert(alike(made, new));
    }
}

} // verus!

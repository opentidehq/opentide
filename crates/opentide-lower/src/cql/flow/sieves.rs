//! Plans that keep some rows of one table that has a name, and change none: what
//! `selfJoinFilter()` is made of. Each clause keeps the rows that have a key in common
//! with a row that meets it; the negated call keeps the rows that have no key in common
//! with a row that the call passes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::keyed_test::cell_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::row_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::{decided_all, keys_filtered};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, joins};
#[cfg(verus_keep_ghost)]
use super::joins::{key_of, key_says};
#[cfg(verus_keep_ghost)]
use super::joins_all::keyed;
#[cfg(verus_keep_ghost)]
use super::joins_all::{Joining, carries};
#[cfg(verus_keep_ghost)]
use super::joins_meets::{lemma_cell, lemma_one_key_of, right_values};
#[cfg(verus_keep_ghost)]
use super::joins_right::lemma_right_set;
#[cfg(verus_keep_ghost)]
use super::maps::says_map;
#[cfg(verus_keep_ghost)]
use super::sieves_stage::lemma_sieved_sits;
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, an_order, asked, behind, event_of, flows, sits, sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::joined::{
    has_pair, is_pair, lacks_key, lemma_join_exists, with_pair, without_pair,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_a_ref, table_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::ref_is;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, kept, lemma_kept_all, lemma_kept_twice, lemma_plain_gives, tells, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{JoinKind as Kinds, ListKey, MissingKey as Missing};
use vstd::prelude::*;

verus! {

/// Whether a row of a table is kept, which may ask of all the rows of it.
pub type Keeps = spec_fn(Ground, Table, Record) -> bool;

/// What a condition says of a row.
pub type Test = spec_fn(super::Asked) -> bool;

/// Whether a plan gives, wherever it stands, the rows of `j_base` that `keeps` holds of,
/// each as it was and in their order. `j_base` refers to a plan that is evaluated once,
/// so that every reference in a run reads one table.
pub open spec fn sieves(j: formal::Json, j_base: formal::Json, names: Names, keeps: Keeps) -> bool {
    forall|w: World, p: means::Plan, q: means::Plan, at: Scope, by: Scope|
        #![trigger table(w, p, at), says_plan(j, p), table(w, q, by), says_plan(j_base, q)]
        has_plans(w, names) && says_plan(j, p) && says_plan(j_base, q) && at.site.run == by.site.run
            ==> (table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<Table, Stop>(
            kept(all, |row: Record| keeps(ground(w), all, row)),
        ))
}

/// Whether two rows have each field of the key, and the same texts in them.
pub open spec fn one_key(g: Ground, s: Shape, fields: Seq<Text>, a: Record, b: Record) -> bool {
    forall|i: int|
        0 <= i < fields.len() ==> super::super::stages::there(key_of(g, s, #[trigger] fields[i], a))
            && key_of(g, s, fields[i], a) == key_of(g, s, fields[i], b)
}

/// What a condition says of a row of a flow.
pub open spec fn says_of(g: Ground, s: Shape, test: Test, row: Record) -> bool {
    test(asked(g, s.query, s.cols, row))
}

/// The rows that are kept and that a condition holds of.
pub open spec fn and_test(keeps: Keeps, s: Shape, test: Test) -> Keeps {
    |g: Ground, all: Table, row: Record| keeps(g, all, row) && says_of(g, s, test, row)
}

/// Whether one of the rows of a table that `side` keeps has the key of this row.
pub open spec fn has_mate(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    side: Keeps,
    all: Table,
    row: Record,
) -> bool {
    exists|k: int|
        0 <= k < all.len() && side(g, all, #[trigger] all[k].row) && one_key(
            g,
            s,
            fields,
            row,
            all[k].row,
        )
}

/// The rows that are kept and that have such a mate.
pub open spec fn and_mate(keeps: Keeps, s: Shape, fields: Seq<Text>, side: Keeps) -> Keeps {
    |g: Ground, all: Table, row: Record|
        keeps(g, all, row) && has_mate(g, s, fields, side, all, row)
}

/// The rows that do not have such a mate and meet a condition besides, both at once.
pub open spec fn no_mate(s: Shape, fields: Seq<Text>, side: Keeps, test: Test) -> Keeps {
    |g: Ground, all: Table, row: Record|
        !(says_of(g, s, test, row) && has_mate(g, s, fields, side, all, row))
}

/// The plan of the keys of a side: the text of each field of the key, and nothing else.
pub open spec fn keys_plan(
    p: means::Plan,
    j_side: formal::Json,
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
) -> bool {
    &&& says_map(p, j_side, of, Some(Seq::<Text>::empty()), Seq::empty())
    &&& of.len() == fields.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).0@ == keyed(i) && worth_there(
            names,
            s.query,
            s.cols,
            of[i].1,
            key_says(fields[i]),
        )
}

/// What the key's term of a row says where a condition may take the key away.
pub open spec fn key_if(field_: Text, test: Option<Test>) -> spec_fn(
    super::Asked,
) -> opentide_semantics::value::Value {
    |q: super::Asked|
        if test matches Some(test) ==> test(q) {
            key_says(field_)(q)
        } else {
            opentide_semantics::value::Value::Missing
        }
}

/// The node that keeps the rows of `j_left` that have, or under `negated` have not, a
/// row of the keys of `j_side` with their key.
pub open spec fn mate_plan(
    p: means::Plan,
    j_left: formal::Json,
    j_side: formal::Json,
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    keys: Seq<Term>,
    test: Option<Test>,
    negated: bool,
) -> bool {
    p matches means::Plan::Join { kind, left, right, on, missing, list, condition, .. } && {
        &&& kind == if negated {
            Kinds::Anti
        } else {
            Kinds::Semi
        }
        &&& says_plan(j_left, *left)
        &&& keys_plan(*right, j_side, names, s, fields, of)
        &&& keys.len() == fields.len()
        &&& on.len() == fields.len()
        &&& forall|i: int|
            0 <= i < on.len() ==> says_term(keys[i].formal(), (#[trigger] on[i]).0) && on[i].1
                == means::Term::Field(keyed(i), None) && worth_there(
                names,
                s.query,
                s.cols,
                keys[i],
                key_if(fields[i], test),
            )
        &&& missing == Some(
            means::Choice::Set(
                if negated {
                    Missing::Alone
                } else {
                    Missing::Drop
                },
            ),
        )
        &&& list == means::Choice::Set(ListKey::Whole)
        &&& condition is None
    }
}

/// A flow gives a table of rows that sit in it.
proof fn lemma_flow_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
)
    requires
        flows(j, names, s, may),
        has_plans(w, names),
        says_plan(j, p),
    ensures
        table(w, p, at) matches Ok(rows) && sits(ground(w), s, may, rows),
{
    reveal(table_of);
}

/// What `sieves` says, at one place.
proof fn lemma_sieved(
    j: formal::Json,
    j_base: formal::Json,
    names: Names,
    keeps: Keeps,
    w: World,
    p: means::Plan,
    q: means::Plan,
    at: Scope,
    by: Scope,
)
    requires
        sieves(j, j_base, names, keeps),
        has_plans(w, names),
        says_plan(j, p),
        says_plan(j_base, q),
        at.site.run == by.site.run,
    ensures
        table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<Table, Stop>(
            kept(all, |row: Record| keeps(ground(w), all, row)),
        ),
{
}

/// Two tests that agree on each row of a table keep the same rows of it.
pub(in crate::cql) proof fn lemma_kept_same(
    rows: Table,
    a: spec_fn(Record) -> bool,
    b: spec_fn(Record) -> bool,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> a(#[trigger] rows[i].row) == b(rows[i].row),
    ensures
        kept(rows, a) == kept(rows, b),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        assert forall|i: int| 0 <= i < rows.drop_last().len() implies a(
            #[trigger] rows.drop_last()[i].row,
        ) == b(rows.drop_last()[i].row) by {
            assert(rows.drop_last()[i] == rows[i]);
        }
        lemma_kept_same(rows.drop_last(), a, b);
        assert(a(rows[rows.len() - 1].row) == b(rows[rows.len() - 1].row));
    }
}

/// Each row that is kept is a row of the table that the test holds of, and each such
/// row is kept.
proof fn lemma_kept_members(rows: Table, holds: spec_fn(Record) -> bool)
    ensures
        forall|j: int|
            0 <= j < kept(rows, holds).len() ==> holds((#[trigger] kept(rows, holds)[j]).row)
                && rows.contains(kept(rows, holds)[j]),
        forall|k: int|
            0 <= k < rows.len() && holds((#[trigger] rows[k]).row) ==> kept(rows, holds).contains(
                rows[k],
            ),
{
    let test = |one: opentide_semantics::env::Tuple| holds(one.row);
    let out = rows.filter(test);
    assert(kept(rows, holds) == out);
    assert forall|j: int| 0 <= j < out.len() implies holds((#[trigger] out[j]).row)
        && rows.contains(out[j]) by {
        rows.lemma_filter_pred(test, j);
        assert(out.contains(out[j]));
        rows.lemma_filter_contains_rev(test, out[j]);
    }
    assert forall|k: int|
        0 <= k < rows.len() && holds((#[trigger] rows[k]).row) implies out.contains(rows[k]) by {
        rows.lemma_filter_contains(test, k);
    }
}

/// A reference to a plan that is evaluated once keeps all its rows.
pub(in crate::cql) proof fn lemma_base(
    j: formal::Json,
    name: Text,
    names: Names,
    s: Shape,
    may: May,
)
    requires
        refers(j, name),
        names.once.contains(name),
        flows(j, names, s, may),
    ensures
        sieves(j, j, names, |g: Ground, all: Table, row: Record| true),
{
    hide(sits);
    let keeps: Keeps = |g: Ground, all: Table, row: Record| true;
    assert forall|w: World, p: means::Plan, q: means::Plan, at: Scope, by: Scope|
        #![trigger table(w, p, at), says_plan(j, p), table(w, q, by), says_plan(j, q)]
        has_plans(w, names) && says_plan(j, p) && says_plan(j, q) && at.site.run
            == by.site.run implies (table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<
        Table,
        Stop,
    >(kept(all, |row: Record| keeps(ground(w), all, row)))) by {
        lemma_a_ref(j, name, p);
        lemma_a_ref(j, name, q);
        let i = choose|i: int| 0 <= i < names.once.len() && names.once[i] == name;
        assert(w.module.once.contains(names.once[i]));
        ref_is(w, p, at);
        ref_is(w, q, by);
        lemma_flow_rows(w, q, by, j, names, s, may);
        let all = table(w, q, by)->Ok_0;
        lemma_kept_all(all, |row: Record| keeps(ground(w), all, row));
    }
}

/// Each row of a flow is sound.
pub(in crate::cql) proof fn lemma_sound_there(g: Ground, s: Shape, may: May, rows: Table, k: int)
    requires
        sits(g, s, may, rows),
        0 <= k < rows.len(),
    ensures
        sound(g, s.query, s.cols, rows[k].row),
{
    assert(super::fit(g, s, rows[k].row));
}

/// A filter keeps the rows that its condition holds of too.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sieve_filter(
    j: formal::Json,
    j_in: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    keeps: Keeps,
    r: Predicate,
    test: Test,
)
    requires
        flows(j_base, names, s, may),
        sieves(j_in, j_base, names, keeps),
        true_there(names, s.query, s.cols, r, test),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input, condition } && says_plan(
                j_in,
                *input,
            ) && says(r.formal(), condition)),
    ensures
        sieves(j, j_base, names, and_test(keeps, s, test)),
{
    hide(sits);
    hide(sound);
    hide(says_of);
    let all_of = and_test(keeps, s, test);
    assert forall|w: World, p: means::Plan, q: means::Plan, at: Scope, by: Scope|
        #![trigger table(w, p, at), says_plan(j, p), table(w, q, by), says_plan(j_base, q)]
        has_plans(w, names) && says_plan(j, p) && says_plan(j_base, q) && at.site.run
            == by.site.run implies (table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<
        Table,
        Stop,
    >(kept(all, |row: Record| all_of(ground(w), all, row)))) by {
        let g = ground(w);
        let p_in = *p->Filter_input;
        lemma_sieved(j_in, j_base, names, keeps, w, p_in, q, at.part(0), by);
        lemma_flow_rows(w, q, by, j_base, names, s, may);
        let all = table(w, q, by)->Ok_0;
        let first = |row: Record| keeps(g, all, row);
        let holds = |row: Record| says_of(g, s, test, row);
        let good = |row: Record| sound(g, s.query, s.cols, row);
        assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
            w,
            p->Filter_condition,
            here,
            holds(here.row),
        ) by {
            assert(true_when(w, r, here, test(asked(g, s.query, s.cols, here.row))));
            reveal(says_of);
        }
        assert forall|i: int| 0 <= i < kept(all, first).len() implies good(
            #[trigger] kept(all, first)[i].row,
        ) by {
            lemma_kept_members(all, first);
            let k = choose|k: int| 0 <= k < all.len() && all[k] == kept(all, first)[i];
            lemma_sound_there(g, s, may, all, k);
        }
        lemma_filter_on(w, p, at, holds, good);
        lemma_kept_twice(all, first, holds);
        lemma_kept_same(
            all,
            |row: Record| first(row) && holds(row),
            |row: Record| all_of(g, all, row),
        );
    }
}

/// The key's term where it is there only of some rows.
spec fn key_when(field_: Text, said: Test) -> spec_fn(super::Asked) -> Value {
    |q: super::Asked|
        if said(q) {
            key_says(field_)(q)
        } else {
            Value::Missing
        }
}

/// What the key's term says under a condition, named by what the condition says.
proof fn lemma_key_when(field_: Text, test: Option<Test>, said: Test)
    requires
        forall|q: super::Asked| #[trigger] said(q) == (test matches Some(test) ==> test(q)),
    ensures
        key_if(field_, test) == key_when(field_, said),
{
    assert(key_if(field_, test) =~= key_when(field_, said));
}

/// What the key's terms of a row hold, where a condition may take the key away.
spec fn values_if(g: Ground, s: Shape, fields: Seq<Text>, test: Test, row: Record) -> Seq<Value> {
    Seq::new(
        fields.len(),
        |i: int|
            if says_of(g, s, test, row) {
                key_of(g, s, fields[i], row)
            } else {
                Value::Missing
            },
    )
}

/// Two rows have one key where, and only where, their events meet in the key.
pub(in crate::cql) proof fn lemma_row_keys(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    x: Record,
    u: Record,
)
    requires
        sound(g, s.query, s.cols, x),
        sound(g, s.query, s.cols, u),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
    ensures
        one_key(g, s, fields, x, u) == joins::keys_meet(
            event_of(g, s.query, s.cols, x),
            fields,
            event_of(g, s.query, s.cols, u),
            fields,
        ),
{
    hide(sound);
    hide(key_of);
    let (ex, eu) = (event_of(g, s.query, s.cols, x), event_of(g, s.query, s.cols, u));
    assert forall|i: int| 0 <= i < fields.len() implies joins::both_have(
        ex(#[trigger] fields[i]),
        eu(fields[i]),
    ) == (super::super::stages::there(key_of(g, s, fields[i], x)) && key_of(g, s, fields[i], x)
        == key_of(g, s, fields[i], u)) by {
        lemma_one_key_of(g, s, s, fields[i], fields[i], x, u, eu);
    }
}

/// A row of the right side is a pair with a row of the query where, and only where, the
/// query's row meets the condition and has the key of the row it was made of.
proof fn lemma_one_pair(
    g: Ground,
    s: Shape,
    a: Joining,
    test: Test,
    x: Record,
    u: Record,
    r: Record,
    m: Missing,
)
    requires
        sound(g, s.query, s.cols, x),
        sound(g, s.query, s.cols, u),
        carries(g, s, a, u, r),
        super::joins_all::joinable(a),
        !(m is Same),
    ensures
        is_pair(m, values_if(g, s, a.by, test, x), right_values(a.by.len())(r)) == (says_of(
            g,
            s,
            test,
            x,
        ) && one_key(g, s, a.by, x, u)),
{
    hide(sound);
    hide(carries);
    hide(key_of);
    hide(cell_of);
    hide(says_of);
    let n = a.by.len() as int;
    let lv = values_if(g, s, a.by, test, x);
    let rv = right_values(a.by.len())(r);
    let t = says_of(g, s, test, x);
    assert forall|i: int| 0 <= i < n implies #[trigger] rv[i] == key_of(g, s, a.by[i], u) && (t
        ==> (key(lv[i]) == key(rv[i])) == (lv[i] == rv[i])) && one(lv[i]) == lv[i] && (t ==> lv[i]
        == key_of(g, s, a.by[i], x)) && (!t ==> lv[i] is Missing) by {
        assert(a.by[i].len() > 0);
        lemma_cell(g, s, a, u, r, i);
        lemma_one_key_of(g, s, s, a.by[i], a.by[i], x, u, event_of(g, s.query, s.cols, u));
    }
    assert(lv.len() == n && rv.len() == n);
    if is_pair(m, lv, rv) {
        assert(!lacks_key(lv));
        assert(rv[0] == key_of(g, s, a.by[0], u));
        assert(one(lv[0]) == lv[0]);
        assert(t);
        assert forall|i: int| 0 <= i < n implies super::super::stages::there(
            key_of(g, s, #[trigger] a.by[i], x),
        ) && key_of(g, s, a.by[i], x) == key_of(g, s, a.by[i], u) by {
            assert(as_keys(lv)[i] == key(lv[i]) && as_keys(rv)[i] == key(rv[i]));
            assert(rv[i] == key_of(g, s, a.by[i], u));
            assert(!(one(lv[i]) is Missing));
        }
    }
    if t && one_key(g, s, a.by, x, u) {
        assert forall|i: int| 0 <= i < n implies #[trigger] lv[i] == rv[i] && !(
        lv[i] is Missing) by {
            assert(rv[i] == key_of(g, s, a.by[i], u));
            assert(super::super::stages::there(key_of(g, s, a.by[i], x)));
        }
        assert(as_keys(lv) =~= as_keys(rv));
        assert(!lacks_key(lv)) by {
            assert forall|i: int| 0 <= i < lv.len() implies !(one(#[trigger] lv[i]) is Missing) by {
                assert(lv[i] == rv[i]);
            }
        }
    }
}

/// A row of the query has a pair among the rows of the right side where, and only where,
/// it meets the condition and has a mate.
proof fn lemma_paired(
    g: Ground,
    s: Shape,
    may: May,
    a: Joining,
    test: Test,
    side: Keeps,
    all: Table,
    made: Table,
    x: Record,
    m: Missing,
)
    requires
        sits(g, s, may, all),
        sound(g, s.query, s.cols, x),
        super::joins_all::joinable(a),
        !(m is Same),
        made.len() == kept(all, |row: Record| side(g, all, row)).len(),
        forall|j: int|
            0 <= j < made.len() ==> carries(
                g,
                s,
                a,
                kept(all, |row: Record| side(g, all, row))[j].row,
                #[trigger] made[j].row,
            ),
    ensures
        has_pair(m, values_if(g, s, a.by, test, x), made, right_values(a.by.len())) == (says_of(
            g,
            s,
            test,
            x,
        ) && has_mate(g, s, a.by, side, all, x)),
{
    hide(sits);
    hide(sound);
    hide(carries);
    hide(values_if);
    hide(right_values);
    hide(one_key);
    hide(says_of);
    let holds = |row: Record| side(g, all, row);
    let few = kept(all, holds);
    let lv = values_if(g, s, a.by, test, x);
    let rv = right_values(a.by.len());
    lemma_kept_members(all, holds);
    assert forall|j: int| 0 <= j < made.len() implies is_pair(m, lv, rv(#[trigger] made[j].row))
        == (says_of(g, s, test, x) && one_key(g, s, a.by, x, few[j].row)) by {
        let k = choose|k: int| 0 <= k < all.len() && all[k] == few[j];
        lemma_sound_there(g, s, may, all, k);
        lemma_one_pair(g, s, a, test, x, few[j].row, made[j].row, m);
    }
    if has_pair(m, lv, made, rv) {
        let j = choose|j: int| 0 <= j < made.len() && is_pair(m, lv, rv(#[trigger] made[j].row));
        let k = choose|k: int| 0 <= k < all.len() && all[k] == few[j];
        assert(holds(few[j].row));
        assert(side(g, all, all[k].row));
    }
    if says_of(g, s, test, x) && has_mate(g, s, a.by, side, all, x) {
        let k = choose|k: int|
            0 <= k < all.len() && side(g, all, #[trigger] all[k].row) && one_key(
                g,
                s,
                a.by,
                x,
                all[k].row,
            );
        assert(holds(all[k].row));
        assert(few.contains(all[k]));
        let j = choose|j: int| 0 <= j < few.len() && few[j] == all[k];
        assert(is_pair(m, lv, rv(made[j].row)));
    }
}

/// The join of a clause: what its two sides give, and what it gives of them.
proof fn lemma_mates(
    w: World,
    p: means::Plan,
    at: Scope,
    q: means::Plan,
    by: Scope,
    j_left: formal::Json,
    j_side: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    keeps: Keeps,
    side: Keeps,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    keys: Seq<Term>,
    test: Option<Test>,
    said: Test,
    negated: bool,
) -> (made: Table)
    requires
        has_plans(w, names),
        says_plan(j_base, q),
        at.site.run == by.site.run,
        flows(j_base, names, s, may),
        sieves(j_left, j_base, names, keeps),
        sieves(j_side, j_base, names, side),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        mate_plan(p, j_left, j_side, names, s, fields, of, keys, test, negated),
        forall|i: int|
            0 <= i < fields.len() ==> #[trigger] key_if(fields[i], test) == key_when(
                fields[i],
                said,
            ),
    ensures
        table(w, q, by) matches Ok(all) && sits(ground(w), s, may, all) && ({
            let g = ground(w);
            let holds = |row: Record| side(g, all, row);
            let left = kept(all, |row: Record| keeps(g, all, row));
            let lv = |row: Record| values_if(g, s, fields, said, row);
            let rv = right_values(fields.len());
            &&& made.len() == kept(all, holds).len()
            &&& forall|j: int|
                0 <= j < made.len() ==> carries(
                    g,
                    s,
                    joining(fields),
                    kept(all, holds)[j].row,
                    #[trigger] made[j].row,
                )
            &&& table(w, p, at) == Ok::<Table, Stop>(
                if negated {
                    without_pair(Missing::Alone, left, made, lv, rv)
                } else {
                    with_pair(Missing::Drop, left, made, lv, rv)
                },
            )
        }),
{
    hide(sits);
    hide(sound);
    hide(carries);
    hide(key_of);
    hide(cell_of);
    hide(says_of);
    let g = ground(w);
    let (l, r, on) = (*p->Join_left, *p->Join_right, p->Join_on);
    lemma_flow_rows(w, q, by, j_base, names, s, may);
    let all = table(w, q, by)->Ok_0;
    let holds = |row: Record| side(g, all, row);
    let first = |row: Record| keeps(g, all, row);
    lemma_sieved(j_left, j_base, names, keeps, w, l, q, at.part(0), by);
    let r_in = *r->Map_input;
    assert(says_plan(j_side, r_in));
    lemma_sieved(j_side, j_base, names, side, w, r_in, q, at.part(1).part(0), by);
    let few = kept(all, holds);
    assert forall|i: int| 0 <= i < few.len() implies sound(
        g,
        s.query,
        s.cols,
        #[trigger] few[i].row,
    ) by {
        lemma_kept_members(all, holds);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == few[i];
        lemma_sound_there(g, s, may, all, k);
    }
    let a = joining(fields);
    assert(super::joins_all::sets_right(names, s, a, of));
    let made = lemma_right_set(w, j_side, names, s, a, of, r, at.part(1), few);
    let left = kept(all, first);
    let lv = |row: Record| values_if(g, s, fields, said, row);
    let rv = right_values(fields.len());
    let good_left = |row: Record| sound(g, s.query, s.cols, row);
    let good_right = |row: Record| true;
    assert forall|i: int| 0 <= i < left.len() implies good_left(#[trigger] left[i].row) by {
        lemma_kept_members(all, first);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == left[i];
        lemma_sound_there(g, s, may, all, k);
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good_left(here.row) && 0 <= k < on.len() implies #[trigger] gives(
        w,
        on[k].0,
        here,
        lv(here.row)[k],
    ) by {
        let q = asked(g, s.query, s.cols, here.row);
        assert(says_term(keys[k].formal(), on[k].0));
        assert(worth_there(names, s.query, s.cols, keys[k], key_if(fields[k], test)));
        assert(key_if(fields[k], test) == key_when(fields[k], said));
        assert(worth(w, keys[k], here, key_if(fields[k], test)(q)));
        reveal(key_of);
        reveal(says_of);
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good_right(here.row) && 0 <= k < on.len() implies #[trigger] gives(
        w,
        on[k].1,
        here,
        rv(here.row)[k],
    ) by {
        assert(says_term(keys[k].formal(), on[k].0));
        reveal(cell_of);
        lemma_plain_gives(w, on[k].1, here, cell_of(here.row, super::joins_all::keyed(k)));
    }
    let m = if negated {
        Missing::Alone
    } else {
        Missing::Drop
    };
    lemma_join_exists(w, p, at, m, lv, rv, good_left, good_right);
    made
}

/// What a clause asks of its keys' plan: the key alone, of every row.
pub open spec fn joining(fields: Seq<Text>) -> Joining {
    Joining { by: fields, inc: Seq::empty(), max: 1, limit: 1, hit: false }
}

/// What the `semi` join gives of the rows that a clause leaves.
#[verifier::spinoff_prover]
proof fn lemma_semi_rows(
    g: Ground,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    keeps: Keeps,
    side: Keeps,
    said: Test,
    all: Table,
    made: Table,
)
    requires
        sits(g, s, may, all),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|q: super::Asked| #[trigger] said(q),
        made.len() == kept(all, |row: Record| side(g, all, row)).len(),
        forall|j: int|
            0 <= j < made.len() ==> carries(
                g,
                s,
                joining(fields),
                kept(all, |row: Record| side(g, all, row))[j].row,
                #[trigger] made[j].row,
            ),
    ensures
        with_pair(
            Missing::Drop,
            kept(all, |row: Record| keeps(g, all, row)),
            made,
            |row: Record| values_if(g, s, fields, said, row),
            right_values(fields.len()),
        ) == kept(all, |row: Record| (and_mate(keeps, s, fields, side))(g, all, row)),
{
    hide(sits);
    hide(sound);
    hide(carries);
    hide(values_if);
    hide(right_values);
    hide(has_mate);
    let first = |row: Record| keeps(g, all, row);
    let lv = |row: Record| values_if(g, s, fields, said, row);
    let rv = right_values(fields.len());
    let pair = |row: Record| has_pair(Missing::Drop, lv(row), made, rv);
    lemma_kept_twice(all, first, pair);
    assert forall|i: int| 0 <= i < all.len() implies (first(#[trigger] all[i].row) && pair(
        all[i].row,
    )) == (and_mate(keeps, s, fields, side))(g, all, all[i].row) by {
        lemma_sound_there(g, s, may, all, i);
        lemma_paired(g, s, may, joining(fields), said, side, all, made, all[i].row, Missing::Drop);
        assert(says_of(g, s, said, all[i].row));
    }
    lemma_kept_same(
        all,
        |row: Record| first(row) && pair(row),
        |row: Record| (and_mate(keeps, s, fields, side))(g, all, row),
    );
}

/// What the `anti` join gives of all the rows.
#[verifier::spinoff_prover]
proof fn lemma_anti_rows(
    g: Ground,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    side: Keeps,
    test: Test,
    all: Table,
    made: Table,
)
    requires
        sits(g, s, may, all),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        made.len() == kept(all, |row: Record| side(g, all, row)).len(),
        forall|j: int|
            0 <= j < made.len() ==> carries(
                g,
                s,
                joining(fields),
                kept(all, |row: Record| side(g, all, row))[j].row,
                #[trigger] made[j].row,
            ),
    ensures
        without_pair(
            Missing::Alone,
            kept(all, |row: Record| true),
            made,
            |row: Record| values_if(g, s, fields, test, row),
            right_values(fields.len()),
        ) == kept(all, |row: Record| (no_mate(s, fields, side, test))(g, all, row)),
{
    hide(sits);
    hide(sound);
    hide(carries);
    hide(values_if);
    hide(right_values);
    hide(has_mate);
    hide(says_of);
    lemma_kept_all(all, |row: Record| true);
    let lv = |row: Record| values_if(g, s, fields, test, row);
    let rv = right_values(fields.len());
    let alone = |row: Record|
        !crate::told::joined::is_out(Missing::Alone, lv(row)) && !has_pair(
            Missing::Alone,
            lv(row),
            made,
            rv,
        );
    assert forall|i: int| 0 <= i < all.len() implies alone(#[trigger] all[i].row) == (no_mate(
        s,
        fields,
        side,
        test,
    ))(g, all, all[i].row) by {
        lemma_sound_there(g, s, may, all, i);
        lemma_paired(g, s, may, joining(fields), test, side, all, made, all[i].row, Missing::Alone);
    }
    lemma_kept_same(all, alone, |row: Record| (no_mate(s, fields, side, test))(g, all, row));
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_mate_at(
    j: formal::Json,
    j_left: formal::Json,
    j_side: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    keeps: Keeps,
    side: Keeps,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    keys: Seq<Term>,
    w: World,
    p: means::Plan,
    q: means::Plan,
    at: Scope,
    by: Scope,
)
    requires
        flows(j_base, names, s, may),
        sieves(j_left, j_base, names, keeps),
        sieves(j_side, j_base, names, side),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> mate_plan(
                p,
                j_left,
                j_side,
                names,
                s,
                fields,
                of,
                keys,
                None,
                false,
            ),
        has_plans(w, names),
        says_plan(j, p),
        says_plan(j_base, q),
        at.site.run == by.site.run,
    ensures
        table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<Table, Stop>(
            kept(all, |row: Record| (and_mate(keeps, s, fields, side))(ground(w), all, row)),
        ),
{
    hide(sieves);
    hide(flows);
    hide(mate_plan);
    hide(sits);
    hide(sound);
    hide(carries);
    hide(values_if);
    hide(right_values);
    hide(has_mate);
    hide(says_of);
    let all_of = and_mate(keeps, s, fields, side);
    let said: Test = |q: super::Asked| true;

    let g = ground(w);
    assert forall|i: int| 0 <= i < fields.len() implies #[trigger] key_if(fields[i], None)
        == key_when(fields[i], said) by {
        lemma_key_when(fields[i], None, said);
    }
    let made = lemma_mates(
        w,
        p,
        at,
        q,
        by,
        j_left,
        j_side,
        j_base,
        names,
        s,
        may,
        keeps,
        side,
        fields,
        of,
        keys,
        None,
        said,
        false,
    );
    let all = table(w, q, by)->Ok_0;
    lemma_semi_rows(g, s, may, fields, keeps, side, said, all, made);
}

/// The `semi` join keeps the rows that have a mate too.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sieve_mate(
    j: formal::Json,
    j_left: formal::Json,
    j_side: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    keeps: Keeps,
    side: Keeps,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    keys: Seq<Term>,
)
    requires
        flows(j_base, names, s, may),
        sieves(j_left, j_base, names, keeps),
        sieves(j_side, j_base, names, side),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> mate_plan(
                p,
                j_left,
                j_side,
                names,
                s,
                fields,
                of,
                keys,
                None,
                false,
            ),
    ensures
        sieves(j, j_base, names, and_mate(keeps, s, fields, side)),
{
    assert forall|w: World, p: means::Plan, q: means::Plan, at: Scope, by: Scope|
        #![trigger table(w, p, at), says_plan(j, p), table(w, q, by), says_plan(j_base, q)]
        has_plans(w, names) && says_plan(j, p) && says_plan(j_base, q) && at.site.run
            == by.site.run implies (table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<
        Table,
        Stop,
    >(kept(all, |row: Record| (and_mate(keeps, s, fields, side))(ground(w), all, row)))) by {
        lemma_mate_at(
            j,
            j_left,
            j_side,
            j_base,
            names,
            s,
            may,
            keeps,
            side,
            fields,
            of,
            keys,
            w,
            p,
            q,
            at,
            by,
        );
    }

}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_no_mate_at(
    j: formal::Json,
    j_side: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    side: Keeps,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    keys: Seq<Term>,
    test: Test,
    w: World,
    p: means::Plan,
    q: means::Plan,
    at: Scope,
    by: Scope,
)
    requires
        flows(j_base, names, s, may),
        sieves(j_base, j_base, names, |g: Ground, all: Table, row: Record| true),
        sieves(j_side, j_base, names, side),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> mate_plan(
                p,
                j_base,
                j_side,
                names,
                s,
                fields,
                of,
                keys,
                Some(test),
                true,
            ),
        has_plans(w, names),
        says_plan(j, p),
        says_plan(j_base, q),
        at.site.run == by.site.run,
    ensures
        table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<Table, Stop>(
            kept(all, |row: Record| (no_mate(s, fields, side, test))(ground(w), all, row)),
        ),
{
    hide(sieves);
    hide(flows);
    hide(mate_plan);
    hide(sits);
    hide(sound);
    hide(carries);
    hide(values_if);
    hide(right_values);
    hide(has_mate);
    hide(says_of);
    let all_of = no_mate(s, fields, side, test);
    let keeps: Keeps = |g: Ground, all: Table, row: Record| true;

    let g = ground(w);
    assert forall|i: int| 0 <= i < fields.len() implies #[trigger] key_if(fields[i], Some(test))
        == key_when(fields[i], test) by {
        lemma_key_when(fields[i], Some(test), test);
    }
    let made = lemma_mates(
        w,
        p,
        at,
        q,
        by,
        j_base,
        j_side,
        j_base,
        names,
        s,
        may,
        keeps,
        side,
        fields,
        of,
        keys,
        Some(test),
        test,
        true,
    );
    let all = table(w, q, by)->Ok_0;
    lemma_kept_all(all, |row: Record| keeps(g, all, row));
    lemma_kept_all(all, |row: Record| true);
    lemma_anti_rows(g, s, may, fields, side, test, all, made);
}

/// The `anti` join whose key is there only where a condition holds keeps the rows that
/// do not meet it, or have no mate.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sieve_no_mate(
    j: formal::Json,
    j_side: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    side: Keeps,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    keys: Seq<Term>,
    test: Test,
)
    requires
        flows(j_base, names, s, may),
        sieves(j_base, j_base, names, |g: Ground, all: Table, row: Record| true),
        sieves(j_side, j_base, names, side),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> mate_plan(
                p,
                j_base,
                j_side,
                names,
                s,
                fields,
                of,
                keys,
                Some(test),
                true,
            ),
    ensures
        sieves(j, j_base, names, no_mate(s, fields, side, test)),
{
    assert forall|w: World, p: means::Plan, q: means::Plan, at: Scope, by: Scope|
        #![trigger table(w, p, at), says_plan(j, p), table(w, q, by), says_plan(j_base, q)]
        has_plans(w, names) && says_plan(j, p) && says_plan(j_base, q) && at.site.run
            == by.site.run implies (table(w, q, by) matches Ok(all) && table(w, p, at) == Ok::<
        Table,
        Stop,
    >(kept(all, |row: Record| (no_mate(s, fields, side, test))(ground(w), all, row)))) by {
        lemma_no_mate_at(
            j,
            j_side,
            j_base,
            names,
            s,
            may,
            side,
            fields,
            of,
            keys,
            test,
            w,
            p,
            q,
            at,
            by,
        );
    }

}

/// The rows that each clause leaves, one clause after another.
pub open spec fn all_met(s: Shape, fields: Seq<Text>, clauses: Seq<Test>) -> Keeps
    decreases clauses.len(),
{
    if clauses.len() == 0 {
        |g: Ground, all: Table, row: Record| true
    } else {
        and_mate(
            all_met(s, fields, clauses.drop_last()),
            s,
            fields,
            and_test(|g: Ground, all: Table, row: Record| true, s, clauses.last()),
        )
    }
}

/// Whether one of some conditions holds.
pub open spec fn any_of(clauses: Seq<Test>) -> Test {
    |q: super::Asked| exists|c: int| 0 <= c < clauses.len() && (#[trigger] clauses[c])(q)
}

/// The rows that the call passes.
pub open spec fn passed(s: Shape, fields: Seq<Text>, clauses: Seq<Test>, prefilter: bool) -> Keeps {
    if prefilter {
        and_test(all_met(s, fields, clauses), s, any_of(clauses))
    } else {
        all_met(s, fields, clauses)
    }
}

/// What the plan of the call keeps: those rows, or the others.
pub open spec fn sieved(
    s: Shape,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    prefilter: bool,
    negated: bool,
) -> Keeps {
    if negated {
        no_mate(
            s,
            fields,
            passed(s, fields, clauses, prefilter),
            if prefilter {
                any_of(clauses)
            } else {
                |q: super::Asked| true
            },
        )
    } else {
        passed(s, fields, clauses, prefilter)
    }
}

/// What a condition on a row says of an event.
pub open spec fn of_event(g: Ground, s: Shape, test: Test) -> spec_fn(Event) -> bool {
    |e: Event| test(asked(g, s.query, s.cols, super::super::stages::read::filters::row_of(e)))
}

/// The same of each of some conditions.
pub open spec fn of_events(g: Ground, s: Shape, tests: Seq<Test>) -> Seq<spec_fn(Event) -> bool> {
    tests.map_values(|test: Test| of_event(g, s, test))
}

/// The rows that such a plan keeps are the stage of `selfJoinFilter()`, or of its
/// negation.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_self_filtered(
    j: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    stages: Seq<Stage>,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    prefilter: bool,
    negated: bool,
)
    requires
        flows(j_base, names, s, may),
        an_order(s.by),
        exists|q: means::Plan| #[trigger] says_plan(j_base, q),
        sieves(j, j_base, names, sieved(s, fields, clauses, prefilter, negated)),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        clauses.len() > 0,
        forall|g: Ground| decided_all(g, stages, #[trigger] of_events(g, s, clauses)),
    ensures
        flows(j, names, s, behind(may, keys_filtered(stages, fields, prefilter, negated))),
{
    hide(sits);
    hide(sieved);
    hide(decided_all);
    hide(keys_filtered);
    let stage = keys_filtered(stages, fields, prefilter, negated);
    let keeps = sieved(s, fields, clauses, prefilter, negated);
    let q = choose|q: means::Plan| #[trigger] says_plan(j_base, q);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), s, behind(may, stage), rows)) by {
        let g = ground(w);
        lemma_sieved(j, j_base, names, keeps, w, p, q, at, at);
        lemma_flow_rows(w, q, at, j_base, names, s, may);
        let all = table(w, q, at)->Ok_0;
        assert(decided_all(g, stages, of_events(g, s, clauses)));
        lemma_sieved_sits(g, s, may, stages, fields, clauses, prefilter, negated, all);
    }
    reveal(table_of);
}

} // verus!

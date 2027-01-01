//! What the aggregate of each `count()`, `min()` and `max()` says of the rows of one group of
//! a `group` with keys: what it says of those rows alone, in any order of them
//! (`told::folded::members`, and the proofs of `folds_count` and `folds_extreme`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregated, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::field;
#[cfg(verus_keep_ghost)]
use super::super::folds::Said;
#[cfg(verus_keep_ghost)]
use super::super::folds_count::{
    lemma_counting, lemma_read_values, lemma_term_gives, says_all, says_values,
};
#[cfg(verus_keep_ghost)]
use super::super::folds_extreme::{
    extreme_base, lemma_extreme_aggregate, lemma_extreme_said, lemma_reads_gives, says_extreme,
    through,
};
#[cfg(verus_keep_ghost)]
use super::super::sort_reads::reads_as;
#[cfg(verus_keep_ghost)]
use super::super::ways::number_key;
#[cfg(verus_keep_ghost)]
use super::super::{Shape, arranged, asked, events, fit, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::members::{lemma_rows_of_members, lemma_values_of_members};
#[cfg(verus_keep_ghost)]
use crate::told::folded::{lemma_present_len, read_in};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;

verus! {

/// Whether these are places of rows of a table.
pub open spec fn places_in(members: Seq<int>, n: nat) -> bool {
    forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < n
}

/// Whether an aggregate of a node with keys gives, of the rows of each group, a column
/// that says `said` of them.
pub open spec fn says_in(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    said: Said,
) -> bool {
    forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, said, w, a, rows, members, turn, at, order)
}

/// The same in one run, of one reading of the aggregate, of one group, in one order of it.
pub open spec fn said_in(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    said: Said,
    w: World,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    turn: Site,
    at: Scope,
    order: Seq<int>,
) -> bool {
    has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
        0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
        members,
        rows.len(),
    ) && is_order(order, members.len()) ==> a.name == column && (
    opentide_semantics::aggregate::aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, a),
        rows,
        members,
        turn,
        at,
    ) matches Ok(v) && said(w.env, arranged(events(ground(w), s, those(rows, members)), order), v))
}

/// The count of the rows of a group says how many events it has.
pub proof fn lemma_in_all(names: Names, s: Shape, j: formal::Json, column: Text)
    requires
        dressed(j, aggregate_json(column, Agg::Rows)),
    ensures
        says_in(names, s, j, column, says_all()),
{
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_all(), w, a, rows, members, turn, at, order) by {
        if says_aggregate(j, a) {
            reveal(opentide_semantics::meaning::agg);
            lemma_counting(j, column, None, a);
            lemma_rows_of_members(w, a, rows, members, turn, own_scope(a, at));
        }
    }
}

/// An aggregate that counts the values of a field says how many events of a group have it.
#[verifier::spinoff_prover]
pub proof fn lemma_in_values(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    name: Text,
    term: Term,
)
    requires
        dressed(j, aggregate_json(column, Agg::Count(term))),
        name.len() > 0,
        worth_there(names, s.query, s.cols, term, |q: crate::cql::meaning::Asked| field(q, name)),
    ensures
        says_in(names, s, j, column, says_values(name)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_values(name), w, a, rows, members, turn, at, order) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            let g = ground(w);
            lemma_counting(j, column, Some(term), a);
            reveal(opentide_semantics::meaning::agg);
            let good = |row: Record| fit(g, s, row);
            let value = |row: Record| field(asked(g, s.query, s.cols, row), name);
            let own = own_scope(a, at);
            lemma_term_gives(names, s, term, name, w, a.of->Some_0, own);
            lemma_values_of_members(w, a, rows, members, turn, own, value, good);
            let sub = those(rows, members);
            let made = opentide_semantics::meaning::agg(w, a);
            let v = opentide_semantics::aggregate::exact(
                w.env,
                made,
                rows,
                members,
                turn,
                own,
            )->Ok_0.0;
            let picked = choose|o: Seq<int>|
                #![trigger read_in(sub, value, o)]
                is_order(o, members.len()) && v == aggregated(
                    w.env,
                    a,
                    read_in(sub, value, o),
                    present(read_in(sub, value, o)),
                );
            let base = Seq::new(
                sub.len(),
                |i: int| opentide_semantics::value::one(value(sub[i].row)),
            );
            assert(read_in(sub, value, picked) =~= picked.map_values(|i: int| base[i]));
            assert(read_in(sub, value, order) =~= order.map_values(|i: int| base[i]));
            lemma_present_len(base, picked, order);
            assert forall|i: int| 0 <= i < sub.len() implies fit(g, s, (#[trigger] sub[i]).row) by {
                assert(0 <= members[i] < rows.len());
            }
            lemma_read_values(g, s, sub, order, name, value);
            assert(v == Value::Int(present(read_in(sub, value, picked)).len() as int)) by {
                reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
            }
        }
    }
}

/// An aggregate that is `min()` or `max()` of the number of a field says what the meaning says
/// of the events of a group.
#[verifier::spinoff_prover]
pub proof fn lemma_in_extreme(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    g: bool,
)
    requires
        dressed(
            j,
            aggregate_json(
                column,
                if g {
                    Agg::Max(term)
                } else {
                    Agg::Min(term)
                },
            ),
        ),
        f.len() > 0,
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: crate::cql::meaning::Asked| field(q, f),
            |e: opentide_semantics::env::Env, v: Value| number_key(v),
        ),
    ensures
        says_in(names, s, j, column, says_extreme(f, g)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|
        w: World,
        a: means::Aggregate,
        rows: Table,
        members: Seq<int>,
        turn: Site,
        at: Scope,
        order: Seq<int>,
    | #[trigger]
        said_in(names, s, j, column, says_extreme(f, g), w, a, rows, members, turn, at, order) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) && places_in(
            members,
            rows.len(),
        ) && is_order(order, members.len()) {
            let g0 = ground(w);
            lemma_extreme_aggregate(j, column, term, g, a);
            reveal(opentide_semantics::meaning::agg);
            let value = |row: Record| number_key(field(asked(g0, s.query, s.cols, row), f));
            let good = |row: Record| fit(g0, s, row);
            let own = own_scope(a, at);
            let x = a.of->Some_0;
            assert forall|here: Scope|
                #![trigger within(here, own)]
                within(here, own) && good(here.row) implies crate::told::gives(
                w,
                x,
                here,
                value(here.row),
            ) by {
                lemma_reads_gives(names, s, term, f, w, x, here);
            }
            lemma_values_of_members(w, a, rows, members, turn, own, value, good);
            let sub = those(rows, members);
            let made = opentide_semantics::meaning::agg(w, a);
            let v = opentide_semantics::aggregate::exact(
                w.env,
                made,
                rows,
                members,
                turn,
                own,
            )->Ok_0.0;
            let picked = choose|o: Seq<int>|
                #![trigger read_in(sub, value, o)]
                is_order(o, members.len()) && v == aggregated(
                    w.env,
                    a,
                    read_in(sub, value, o),
                    present(read_in(sub, value, o)),
                );
            let base = extreme_base(g0, s, sub, f);
            assert(read_in(sub, value, picked) =~= through(picked, base));
            let xs = present(through(picked, base));
            assert(v == opentide_semantics::function::extreme(xs, g)) by {
                reveal_with_fuel(opentide_semantics::function::extreme, 1);
                reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
            }
            assert forall|i: int| 0 <= i < sub.len() implies fit(
                g0,
                s,
                (#[trigger] sub[i]).row,
            ) by {
                assert(0 <= members[i] < rows.len());
            }
            lemma_extreme_said(g0, s, sub, f, g, order, picked, w.env, v);
        }
    }
}

} // verus!

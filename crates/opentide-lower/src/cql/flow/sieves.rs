//! Plans that keep some rows of one table that has a name, and change none: what
//! `selfJoinFilter()` is made of. Each clause keeps the rows that have a key in common
//! with a row that meets it; the negated call keeps the rows that have no key in common
//! with a row that the call passes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::{decided_all, keys_filtered};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, joins};
#[cfg(verus_keep_ghost)]
use super::joins::{key_of, key_says};
#[cfg(verus_keep_ghost)]
use super::joins_all::keyed;
#[cfg(verus_keep_ghost)]
use super::maps::says_map;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, Stage, an_order, asked, behind, event_of, flows, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::kept;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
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
pub open spec fn key_if(field_: Text, test: Option<Test>) -> spec_fn(super::Asked) -> opentide_semantics::value::Value {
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

/// A reference to a plan that is evaluated once keeps all its rows.
#[verifier::external_body]
pub(in crate::cql) proof fn lemma_base(j: formal::Json, name: Text, names: Names, s: Shape, may: May)
    requires
        refers(j, name),
        names.once.contains(name),
        flows(j, names, s, may),
    ensures
        sieves(j, j, names, |g: Ground, all: Table, row: Record| true),
{
}

/// A filter keeps the rows that its condition holds of too.
#[verifier::external_body]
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
}

/// The `semi` join keeps the rows that have a mate too.
#[verifier::external_body]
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
}

/// The `anti` join whose key is there only where a condition holds keeps the rows that
/// do not meet it, or have no mate.
#[verifier::external_body]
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
pub open spec fn of_events(g: Ground, s: Shape, tests: Seq<Test>) -> Seq<
    spec_fn(Event) -> bool,
> {
    tests.map_values(|test: Test| of_event(g, s, test))
}

/// The rows that such a plan keeps are the stage of `selfJoinFilter()`, or of its
/// negation.
#[verifier::external_body]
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
}

} // verus!

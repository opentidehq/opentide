//! What a `join()` of any number of fields, inner, left or negated, gives: the pairs of
//! the rows of the query with the rows that [`joins_right`](super::joins_right) keeps are
//! the stage that the pages say.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::keyed_test::keeps_unmet;
#[cfg(verus_keep_ghost)]
use super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::joined;
#[cfg(verus_keep_ghost)]
use super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::joins::key_says;
#[cfg(verus_keep_ghost)]
use super::joins_all::{Joining, joinable, keyed, mark, pair_plan, sets_right};
#[cfg(verus_keep_ghost)]
use super::joins_right::lemma_right_rows;
#[cfg(verus_keep_ghost)]
use super::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, all_alike, an_order, behind, flows, worth_there,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, own, value_at};
use vstd::prelude::*;

verus! {

/// The fields that a join sets, none of them known to hold a number: one may hold the
/// empty text.
pub open spec fn added(inc: Seq<Text>) -> Seq<(Text, bool)> {
    inc.map_values(|name: Text| (name, false))
}

/// What the subquery's flow may give is what `sub` gives of the events it reads.
pub open spec fn reads_sub(source_may: May, sub: Stage, sub_may: May) -> bool {
    forall|g: Ground, read: Events| #[trigger]
        sub_may(g, read) ==> exists|source: Events, result: Events|
            #![trigger sub(g, source, result)]
            source_may(g, source) && sub(g, source, result) && all_alike(result, read)
}

/// Whether the order of the rows reads none of the columns that a join writes, and what
/// else is known of a row outlives them: `after` is the shape behind it.
pub open spec fn outlives(s: Shape, after: Shape, a: Joining) -> bool {
    &&& after.query == s.query
    &&& after.cols == sets_in(s.cols, added(a.inc))
    &&& after.by == s.by
    &&& an_order(s.by)
    &&& exists|keys: Seq<Text>| #[trigger]
        heeds(s.by, keys) && (forall|i: int| 0 <= i < keys.len() ==> own(#[trigger] keys[i]))
            && !keys.contains(mark()) && forall|i: int|
            0 <= i < a.by.len() ==> !keys.contains(#[trigger] keyed(i))
    &&& forall|g: Ground, x: Record, y: Record|
        #![trigger (s.also)(g, x), (after.also)(g, y)]
        (s.also)(g, x) && (forall|c: Text|
            !own(c) && !a.inc.map_values(|name: Text| column_of(name)).contains(c)
                ==> #[trigger] value_at(y, c) == value_at(x, c)) ==> (after.also)(g, y)
}

/// The join of the rows of the query with those of its subquery is the stage of `join()`.
#[verifier::external_body]
pub(in crate::cql) proof fn lemma_joined(
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    names: Names,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    left: bool,
)
    requires
        flows(j_main, names, s, may),
        flows(j_sub, names, t, sub_may),
        reads_sub(source_may, sub, sub_may),
        joinable(a),
        !a.hit,
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|name: Text| #[trigger] include.contains(name) <==> a.inc.contains(name),
        sets_right(names, t, a, of),
        outlives(s, after, a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        mains.len() == fields.len(),
        forall|i: int|
            0 <= i < fields.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                #[trigger] mains[i],
                key_says(fields[i]),
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> pair_plan(p, j_main, j_sub, a, of, mains, left),
    ensures
        flows(
            j,
            names,
            after,
            behind(
                may,
                joined(source_may, sub, fields, a.by, include, a.max, a.limit, left, false),
            ),
        ),
{
}

/// The filter over a left join that marks the rows found is the stage of `!join()`. No
/// row of the query has the mark before it.
#[verifier::external_body]
pub(in crate::cql) proof fn lemma_not_joined(
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    names: Names,
    s: Shape,
    after: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    source_may: May,
    fields: Seq<Text>,
    include: Seq<Text>,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    unmet: Predicate,
)
    requires
        flows(j_main, names, s, may),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) ==> value_at(row, mark()) is Missing,
        flows(j_sub, names, t, sub_may),
        reads_sub(source_may, sub, sub_may),
        joinable(a),
        a.hit,
        a.inc.len() == 0,
        sets_right(names, t, a, of),
        outlives(s, after, a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        mains.len() == fields.len(),
        forall|i: int|
            0 <= i < fields.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                #[trigger] mains[i],
                key_says(fields[i]),
            ),
        keeps_unmet(unmet),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input, condition } && says(
                unmet.formal(),
                condition,
            ) && pair_plan(*input, j_main, j_sub, a, of, mains, true)),
    ensures
        flows(
            j,
            names,
            after,
            behind(
                may,
                joined(source_may, sub, fields, a.by, include, 1, a.limit, false, true),
            ),
        ),
{
}

} // verus!

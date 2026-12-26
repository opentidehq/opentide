//! The lemmas of the small steps in `stages`: what its filters find, one more at a time,
//! what a box over a plan gives, and what an `ORDER-BY` sorts by.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_semantics::env::Scope;
use opentide_semantics::json::Json;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::column::{Column, names_of};
use super::given::{
    How, May, beside, given, is_read, knows, lemma_given_dressed, lemma_given_filter,
    lemma_given_named, lemma_given_twice, lemma_given_wider, lowers, place_of, setting, sorts,
    then,
};
use super::lookup::{Table, lists};
use super::meaning::{self, Named, field_of, looks_in, value_of};
use super::place::Lower;
use super::results::{Known, Row, Setting, asked, passes};
use super::stages::finding;
use crate::form::{Predicate, Value as _};
use crate::made::nodes::is_node;
use crate::made::{dressed, says, says_plan};
use crate::session::refers;
use crate::told::true_when;

verus! {

/// What lowers a filter is asked of the row that a module reads there.
pub(super) proof fn lemma_fits(of: Lower<'_, '_>, how: How, w: World, here: Scope, k: Known)
    requires
        lowers(of, how),
        knows(*of.shown, k),
        is_read(how, w, here),
        how.cut,
    ensures
        of.fits(asked(setting(how, w, here), k, here.row), w, here),
{
}

/// A filter that every row passes keeps them all.
proof fn lemma_all_kept(t: Seq<Row>, of: spec_fn(Row) -> bool)
    requires
        forall|one: Row| #[trigger] of(one),
    ensures
        t.filter(of) == t,
    decreases t.len(),
{
    reveal(Seq::filter);
    if t.len() > 0 {
        lemma_all_kept(t.drop_last(), of);
        assert(of(t.last()));
        assert(t.drop_last().push(t.last()) =~= t);
    }
}

/// Two filters, one after the other, keep what passes both.
proof fn lemma_kept_twice(
    t: Seq<Row>,
    one: spec_fn(Row) -> bool,
    two: spec_fn(Row) -> bool,
    both: spec_fn(Row) -> bool,
)
    requires
        forall|row: Row| #[trigger] both(row) == (one(row) && two(row)),
    ensures
        t.filter(one).filter(two) == t.filter(both),
    decreases t.len(),
{
    reveal(Seq::filter);
    if t.len() > 0 {
        let rest = t.drop_last();
        lemma_kept_twice(rest, one, two, both);
        assert(both(t.last()) == (one(t.last()) && two(t.last())));
        if one(t.last()) {
            assert(rest.filter(one).push(t.last()).drop_last() =~= rest.filter(one));
        }
    }
}

/// Before the first filter, every row that may come is found.
pub(super) proof fn lemma_given_none_found(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    filters: Seq<(Part, ByteSpan)>,
)
    requires
        given(j, how, by, may),
        filters.len() == 0,
    ensures
        given(j, how, by, then(may, finding(k, filters))),
{
    let step = finding(k, filters);
    assert forall|s: Setting, out: Seq<Row>| #[trigger] may(s, out) implies then(may, step)(
        s,
        out,
    ) by {
        let all = |one: Row| passes(asked(s, k, one.row), filters);
        lemma_all_kept(out, all);
        assert(all =~= (|one: Row| passes(asked(s, k, one.row), filters)));
        assert(step(s, out, out));
    }
    lemma_given_wider(j, how, by, may, then(may, step));
}

/// Where some filters find rows, and then one more, they are those that all of them find.
proof fn lemma_found_twice(
    s: Setting,
    k: Known,
    filters: Seq<(Part, ByteSpan)>,
    i: int,
    a: Seq<Row>,
)
    requires
        0 <= i < filters.len(),
    ensures
        a.filter(|one: Row| passes(asked(s, k, one.row), filters.take(i))).filter(
            |one: Row| meaning::holds(asked(s, k, one.row), filters[i].0, 0),
        ) == a.filter(|one: Row| passes(asked(s, k, one.row), filters.take(i + 1))),
{
    let first = |one: Row| passes(asked(s, k, one.row), filters.take(i));
    let next = |one: Row| meaning::holds(asked(s, k, one.row), filters[i].0, 0);
    let all = |one: Row| passes(asked(s, k, one.row), filters.take(i + 1));
    assert forall|row: Row| #[trigger] all(row) == (first(row) && next(row)) by {
        lemma_passes_one_more(asked(s, k, row.row), filters, i);
    }
    lemma_kept_twice(a, first, next, all);
}

/// A row passes one filter more where it passes those before it and that one.
proof fn lemma_passes_one_more(q: meaning::Asked, filters: Seq<(Part, ByteSpan)>, i: int)
    requires
        0 <= i < filters.len(),
    ensures
        passes(q, filters.take(i + 1)) == (passes(q, filters.take(i)) && meaning::holds(
            q,
            filters[i].0,
            0,
        )),
{
    let (few, more) = (filters.take(i), filters.take(i + 1));
    if passes(q, more) {
        assert(more[i] == filters[i]);
        assert forall|n: int| 0 <= n < few.len() implies meaning::holds(
            q,
            (#[trigger] few[n]).0,
            0,
        ) by {
            assert(few[n] == more[n]);
        }
    }
    if passes(q, few) && meaning::holds(q, filters[i].0, 0) {
        assert forall|n: int| 0 <= n < more.len() implies meaning::holds(
            q,
            (#[trigger] more[n]).0,
            0,
        ) by {
            if n < i {
                assert(more[n] == few[n]);
            }
        }
    }
}

/// One more filter over a plan that keeps what those before it find.
pub(super) proof fn lemma_given_one_more(
    input: Json,
    node: Json,
    r: Json,
    meets: Predicate,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    filters: Seq<(Part, ByteSpan)>,
    i: int,
)
    requires
        0 <= i < filters.len(),
        given(input, how, by, then(may, finding(k, filters.take(i)))),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(input, *q) && says(meets.formal(), condition)),
        dressed(r, node),
        forall|w: World, here: Scope|
            is_read(how, w, here) ==> #[trigger] true_when(
                w,
                meets,
                here,
                meaning::holds(asked(setting(how, w, here), k, here.row), filters[i].0, 0),
            ),
    ensures
        given(r, how, by, then(may, finding(k, filters.take(i + 1)))),
{
    let finds = |s: Setting, row: Record| meaning::holds(asked(s, k, row), filters[i].0, 0);
    let few = finding(k, filters.take(i));
    let next = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        out == before.filter(|one: Row| finds(s, one.row));
    let more = finding(k, filters.take(i + 1));
    assert forall|w: World, here: Scope| is_read(how, w, here) implies #[trigger] true_when(
        w,
        meets,
        here,
        finds(setting(how, w, here), here.row),
    ) by {}
    lemma_given_filter(input, node, meets, how, by, then(may, few), finds);
    assert forall|s: Setting, a: Seq<Row>, b: Seq<Row>, c: Seq<Row>|
        #![trigger few(s, a, b), next(s, b, c)]
        few(s, a, b) && next(s, b, c) implies more(s, a, c) by {
        lemma_found_twice(s, k, filters, i, a);
        assert((|one: Row| finds(s, one.row)) =~= (|one: Row|
            meaning::holds(asked(s, k, one.row), filters[i].0, 0)));
    }
    lemma_given_twice(node, how, by, may, few, next, more);
    lemma_given_dressed(r, node, how, by, then(may, more));
}

/// A plan that the session keeps as it is, or by a name, gives the same.
pub(super) proof fn lemma_given_kept_or_named(
    before: Json,
    after: Json,
    how: How,
    named: Seq<(Text, Json)>,
    by: Seq<Named>,
    may: May,
)
    requires
        given(before, how, by, may),
        after == before && named == how.named || exists|name: Text|
            named == how.named.push((name, before)) && #[trigger] refers(after, name),
    ensures
        given(after, beside(how, named), by, may),
{
    if after == before && named == how.named {
        assert(beside(how, named) == how);
    } else {
        let name = choose|name: Text|
            named == how.named.push((name, before)) && #[trigger] refers(after, name);
        lemma_given_named(before, after, name, how, by, may);
    }
}

/// The tables that one more filter looks in are added to those of the filters before it.
pub(super) proof fn lemma_looks_one_more(
    first: Seq<Table>,
    before: Seq<Table>,
    after: Seq<Table>,
    filters: Seq<(Part, ByteSpan)>,
    i: int,
)
    requires
        0 <= i < filters.len(),
        forall|name: Text| #[trigger]
            lists(before, name) <==> lists(first, name) || exists|n: int|
                0 <= n < filters.take(i).len() && looks_in(
                    (#[trigger] filters.take(i)[n]).0,
                    name,
                ),
        forall|name: Text| #[trigger]
            lists(after, name) <==> lists(before, name) || looks_in(filters[i].0, name),
    ensures
        forall|name: Text| #[trigger]
            lists(after, name) <==> lists(first, name) || exists|n: int|
                0 <= n < filters.take(i + 1).len() && looks_in(
                    (#[trigger] filters.take(i + 1)[n]).0,
                    name,
                ),
{
    let (few, more) = (filters.take(i), filters.take(i + 1));
    assert forall|name: Text| #[trigger]
        lists(after, name) <==> lists(first, name) || exists|n: int|
            0 <= n < more.len() && looks_in((#[trigger] more[n]).0, name) by {
        assert(more[i] == filters[i]);
        if exists|n: int| 0 <= n < few.len() && looks_in((#[trigger] few[n]).0, name) {
            let n = choose|n: int| 0 <= n < few.len() && looks_in((#[trigger] few[n]).0, name);
            assert(more[n] == few[n]);
        }
        if exists|n: int| 0 <= n < more.len() && looks_in((#[trigger] more[n]).0, name) {
            let n = choose|n: int| 0 <= n < more.len() && looks_in((#[trigger] more[n]).0, name);
            if n < i {
                assert(few[n] == more[n]);
            }
        }
    }
}

/// Columns that are the fields of an `ORDER-BY` sort a row by what it reads of them.
pub(super) proof fn lemma_placed(
    s: Setting,
    k: Known,
    row: Record,
    by: Seq<Column>,
    fields: Seq<(String, Option<bool>)>,
)
    requires
        by.len() == fields.len(),
        forall|j: int, q: meaning::Asked|
            0 <= j < by.len() && q.shown == k.shown && q.closed == k.closed && q.before == k.before ==> by[j].means()
                == #[trigger] field_of(q, fields[j].0@),
    ensures
        place_of(s.env, sorts(by), row) == fields.map_values(
            |field: (String, Option<bool>)|
                {
                    let q = asked(s, k, row);
                    value_of(q, field_of(q, field.0@))
                },
        ),
{
    let read = fields.map_values(
        |field: (String, Option<bool>)|
            {
                let q = asked(s, k, row);
                value_of(q, field_of(q, field.0@))
            },
    );
    let placed = place_of(s.env, sorts(by), row);
    assert(placed.len() == read.len());
    assert forall|j: int| 0 <= j < read.len() implies placed[j] == read[j] by {
        let q = asked(s, k, row);
        assert(by[j].means() == field_of(q, fields[j].0@));
    }
    assert(placed =~= read);
}

} // verus!

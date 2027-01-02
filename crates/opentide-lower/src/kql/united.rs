//! `union` (#5243): the plan that the lowering makes of some tables gives the rows of each of
//! them, each row with the texts that its table lacks as "".
//!
//! The tables are walked one after the other ([`gathers`]), each a source of its own. Covered
//! are those that give no name two types ([`unites`]), and, with neither `kind=inner` nor
//! `withsource`, ones that do ([`unites_typed`]; the columns for the types of such a name are
//! in [`super::typed_names`]). The column of `withsource` is in
//! [`super::tagged`]; the columns that `kind=inner` keeps are in [`super::shared_columns`],
//! and it is covered without that column, of tables whose columns are all known.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::{is_typed, looks_typed, stood, typed_as, typed_split};
use std::collections::BTreeSet;

use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map, each};
use opentide_semantics::equation::union_is;
use opentide_semantics::json as formal;
use opentide_semantics::lineage::each_same;
use opentide_semantics::meaning::{World, table, tables};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, staying};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::Kql;
use super::frame::{had_room, known, reads_alike};
use super::meaning::tables::joined::{
    are_union_rows, clashes, columns_for, columns_in, columns_until, has_typed, in_none,
    is_first_free, is_named_row, is_union_row, legs, more_names, more_types, names_in, source_legs,
    tag_of, texts_among, types_in, union_columns, union_gives, union_name, union_row, union_rows,
    unioned, with_number,
};
use super::meaning::tables::named::same_but_nulls;
use super::meaning::tables::rows::{
    has_column, in_any_order, in_order_of, names_of, only_columns, reorders,
};
use super::meaning::tables::shapes::{shape_legs, shape_source, shape_source_legs, shape_step};
use super::meaning::tables::{Kept, after, as_kql_has, kept_value, source, step};
use super::meaning::{Asked, Tabled, found, kept_as, outside};
use super::paired::all_declared;
use super::shared_columns::{
    all_simple, held, kept_of, kept_rows, lemma_kept_here, lemma_shared_alone, lemma_shared_filter,
    lemma_shared_row, texts_of,
};
use super::sourced::{
    covers_source, covers_workspace, knows, lemma_as_map_last, lemma_found_there,
    lemma_gives_outside, lemma_knows_on, lemma_leg_shapes, lemma_map_read, lemma_remembers_alike,
    makes, names_of_query, reads_kept, same_columns, sets_kept, walks_source,
};
use super::staged::{
    after_stage, all_apart, all_fit, at_work, bare, bare_rows, carries, covers_stage, extends,
    fits_row, gives, gives_so, lemma_more_named, moves_on, runs, sees, stands, walks_stage, works,
};
use super::tagged::{
    all_tagged, are_tagged, gives_leg, known_in, leg_gives, lemma_leg_plain, lemma_leg_tagged,
    lemma_tag_first, lemma_tag_free, lemma_tagged_is, names_legs, tag_apart, tags_of, with_tag,
};
use super::tree::{Does, Leg, Primary, Source, Stage, Union};
use super::typed_names::{
    clashing, closed, flat, is_leg, is_legs, is_retyped, lemma_all_free, lemma_closed,
    lemma_flat_columns, lemma_retyped_here, lemma_retyped_row, lemma_typed_columns, named_types,
    plain_of, reshaped, sets_moved, unknown_clash, untaken,
};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_projects;
use crate::esql::value::doubled;
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::{is_node, lemma_union_says};
use crate::made::{
    each as each_name, each as each_plan, each_pair, lemma_under, says_plan, says_term,
};
use crate::told::applied::{
    lemma_column_there, lemma_less_map, lemma_over_in_order, lemma_over_map, lemma_with_in_order,
    less,
};
use crate::told::rows::{lemma_map_on, within};
use crate::told::windowed::{input_at, lemma_union_rows};
use crate::told::{gives as term_gives, lemma_all_stay, worth};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether the proof covers the `union` of some tables: each keeps its columns under their
/// names, no name is of two types, and no row has a column that its table does not declare:
/// where another table declares it, the `union` would take the row's own for it.
pub(in crate::kql) open spec fn unites(q: Asked, all: Seq<Tabled>) -> bool {
    &&& all.len() > 0
    &&& forall|i: int|
        0 <= i < all.len() ==> (#[trigger] all[i]).stored == Map::<Text, Text>::empty()
            && all[i].given == q.given && all[i].beside is None && all_declared(all[i])
    &&& forall|name: Text| !#[trigger] clashes(columns_in(all), name)
    &&& forall|i: int, m: int|
        0 <= i < all.len() && 0 <= m < all[i].columns.len() ==> !is_typed(
            #[trigger] all[i].columns[m].0,
        )
    &&& plain_names(union_columns(columns_in(all), false))
}

/// Whether the proof covers the `union` of some tables that give a name two types: no column
/// of theirs looks typed, each type of such a name is known, the query writes the new name
/// of each text among them, no column of the `union` has a `.` in its name or begins with `$`,
/// and no row has a column that its table does not declare.
pub(in crate::kql) open spec fn unites_typed(q: Asked, all: Seq<Tabled>) -> bool {
    &&& all.len() > 1
    &&& forall|i: int|
        0 <= i < all.len() ==> (#[trigger] all[i]).stored == Map::<Text, Text>::empty()
            && all[i].given == q.given && all[i].beside is None && all_declared(all[i])
    &&& exists|name: Text| #[trigger] clashes(columns_in(all), name)
    &&& forall|i: int, m: int|
        0 <= i < all.len() && 0 <= m < all[i].columns.len() ==> !is_typed(
            #[trigger] all[i].columns[m].0,
        )
    &&& !unknown_clash(columns_in(all))
    &&& forall|name: Text|
        q.names.contains(name) && #[trigger] clashes(columns_in(all), name) && has_typed(
            columns_in(all),
            name,
            Type::Str,
        ) ==> q.names.contains(plain_of(name, Type::Str))
    &&& plain_names(union_columns(columns_in(all), false))
    &&& forall|m: int|
        0 <= m < union_columns(columns_in(all), false).len() ==> !(#[trigger] union_columns(
            columns_in(all),
            false,
        )[m]).0.contains('.')
}

/// Whether no column has a name that begins with `$`: a module has such a name with one more.
pub(in crate::kql) open spec fn plain_names(columns: Seq<(Text, Type)>) -> bool {
    forall|m: int| 0 <= m < columns.len() ==> doubled((#[trigger] columns[m]).0) == columns[m].0
}

/// The table that is there before a `union`, and those that its first `n` legs are of.
pub(in crate::kql) open spec fn tables_of(
    q: Asked,
    first: Option<Tabled>,
    of: Seq<Leg>,
    n: nat,
) -> Seq<Tabled> {
    let legs = Seq::new(n, |i: int| source(q, of[i].of));
    match first {
        Some(t) => seq![t] + legs,
        None => legs,
    }
}

/// Whether it covers one with what its legs are of.
pub(in crate::kql) open spec fn covers_union(q: Asked, first: Option<Tabled>, of: Union) -> bool
    decreases of,
{
    &&& of.inner ==> {
        &&& of.tag is None
        &&& shares(tables_of(q, first, of.legs@, of.legs@.len()))
    }
    &&& of.tag is Some ==> names_legs(of.legs@)
    &&& tag_apart(tables_of(q, first, of.legs@, of.legs@.len()), tags_of(first is Some, of))
    &&& unites(q, tables_of(q, first, of.legs@, of.legs@.len())) || of.tag is None && !of.inner
        && unites_typed(q, tables_of(q, first, of.legs@, of.legs@.len()))
    &&& forall|k: int| 0 <= k < of.legs@.len() ==> covers_source(q, (#[trigger] of.legs@[k]).of)
}

/// Whether the proof covers what `kind=inner` makes of some tables: the columns of each are
/// all known, some column is one that every one has (Kusto refuses the `union` where none is),
/// and none of those reads as a part of another.
pub(in crate::kql) open spec fn shares(all: Seq<Tabled>) -> bool {
    &&& forall|i: int| 0 <= i < all.len() ==> !(#[trigger] all[i]).open
    &&& union_columns(columns_in(all), true).len() > 0
    &&& forall|m: int|
        0 <= m < union_columns(columns_in(all), true).len() ==> !(#[trigger] union_columns(
            columns_in(all),
            true,
        )[m]).0.contains('.')
}

/// The known columns of a `union` that is covered.
pub(in crate::kql) open spec fn known_of(
    all: Seq<Tabled>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
) -> Seq<(Text, Type)> {
    if inner {
        union_columns(columns_in(all), true)
    } else {
        known_in(all, tags)
    }
}

/// The rows as the plan of the tables has them: with `kind=inner` the columns known alone.
pub(in crate::kql) open spec fn shown(
    inner: bool,
    known: Seq<(Text, Type)>,
    rows: Seq<Record>,
) -> Seq<Record> {
    if inner {
        kept_rows(names_of(known), rows)
    } else {
        rows
    }
}

/// What the lowering makes of one.
pub(in crate::kql) open spec fn united(q: Asked, first: Option<Tabled>, of: Union) -> Tabled {
    unioned(q, tables_of(q, first, of.legs@, of.legs@.len()), of.inner, tags_of(first is Some, of))
}

// ------------------------------------------------------------------ what the walk promises
/// Whether the table before a `union` is the one the meaning is of, where there is one.
pub(in crate::kql) open spec fn begins_at(
    k: Kql,
    input: Option<Table>,
    q: Asked,
    first: Option<Tabled>,
) -> bool {
    match (input, first) {
        (Some(r), Some(t)) => at_work(k, r, q, t),
        (None, None) => true,
        _ => false,
    }
}

/// Whether its plan gives what the meaning allows of it.
pub(in crate::kql) open spec fn begins_well(
    k: Kql,
    input: Option<Table>,
    q: Asked,
    first: Option<Tabled>,
) -> bool {
    match (input, first) {
        (Some(r), Some(t)) => stands(k, r, q, t),
        _ => true,
    }
}

/// What the walk of a `union` promises.
pub(in crate::kql) open spec fn walks_union(
    before: Kql,
    input: Option<Table>,
    after: Kql,
    r: Table,
    of: Union,
) -> bool {
    forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(before, input, q, first)]
        knows(before, q) && sees(q, w) && all_apart(before.s.named()) && begins_at(
            before,
            input,
            q,
            first,
        ) && covers_union(q, first, of) ==> {
            &&& after.s.large().len() >= before.s.large().len()
            &&& after.s.large().len() == before.s.large().len() ==> {
                &&& moves_on(before, after)
                &&& works(after, r, q, united(q, first, of))
                &&& had_room(before, after) && begins_well(before, input, q, first) ==> stands(
                    after,
                    r,
                    q,
                    united(q, first, of),
                )
            }
        }
}

/// Whether each of some tables is what the meaning has in its place.
pub(in crate::kql) open spec fn are_at_work(
    k: Kql,
    of: Seq<Table>,
    q: Asked,
    all: Seq<Tabled>,
) -> bool {
    of.len() == all.len() && forall|i: int|
        0 <= i < of.len() ==> at_work(k, #[trigger] of[i], q, all[i])
}

/// Whether each gives what the meaning allows of it.
pub(in crate::kql) open spec fn all_stand(
    k: Kql,
    of: Seq<Table>,
    q: Asked,
    all: Seq<Tabled>,
) -> bool {
    of.len() == all.len() && forall|i: int|
        0 <= i < of.len() ==> stands(k, #[trigger] of[i], q, all[i])
}

/// What is said of a `union`'s tables, those of its first `n` legs walked.
pub(in crate::kql) open spec fn has_gathered(
    before: Kql,
    input: Option<Table>,
    now: Kql,
    tables: Seq<Table>,
    of: Seq<Leg>,
    n: nat,
    q: Asked,
    first: Option<Tabled>,
) -> bool {
    let all = tables_of(q, first, of, n);
    now.s.large().len() == before.s.large().len() ==> {
        &&& moves_on(before, now)
        &&& now.work < super::MOST_WORK ==> {
            &&& knows(now, q)
            &&& all_apart(now.s.named())
            &&& are_at_work(now, tables, q, all)
            &&& begins_well(before, input, q, first) ==> all_stand(now, tables, q, all)
        }
    }
}

/// What the walk of the first `n` legs of a `union` keeps.
#[verifier::opaque]
pub(in crate::kql) open spec fn gathers(
    before: Kql,
    input: Option<Table>,
    now: Kql,
    tables: Seq<Table>,
    of: Seq<Leg>,
    n: nat,
) -> bool {
    &&& now.s.large().len() >= before.s.large().len()
    &&& forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(before, input, q, first)]
        knows(before, q) && sees(q, w) && all_apart(before.s.named()) && begins_at(
            before,
            input,
            q,
            first,
        ) && (forall|k: int| 0 <= k < n ==> covers_source(q, (#[trigger] of[k]).of))
            ==> has_gathered(before, input, now, tables, of, n, q, first)
}

pub(in crate::kql) proof fn lemma_gathers_none(
    k: Kql,
    input: Option<Table>,
    tables: Seq<Table>,
    of: Seq<Leg>,
)
    requires
        tables == match input {
            Some(t) => seq![t],
            None => Seq::empty(),
        },
    ensures
        gathers(k, input, k, tables, of, 0),
{
    reveal(gathers);
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(
            k,
            input,
            q,
            first,
        ) implies has_gathered(k, input, k, tables, of, 0, q, first) by {
        let all = tables_of(q, first, of, 0);
        if let Some(t) = first {
            assert(all =~= seq![t]);
        } else {
            assert(all =~= Seq::empty());
        }
    }
}

/// One leg more, walked with no mark of a part too large, and with the earlier marks back.
pub(in crate::kql) proof fn lemma_gathers_one(
    k: Kql,
    input: Option<Table>,
    mid: Kql,
    tables: Seq<Table>,
    clean: Kql,
    done: Kql,
    r: Table,
    now: Kql,
    of: Seq<Leg>,
    n: nat,
)
    requires
        n < of.len(),
        gathers(k, input, mid, tables, of, n),
        mid.work < super::MOST_WORK,
        clean.work == mid.work,
        clean.s.follows() == mid.s.follows(),
        clean.s.named() == mid.s.named(),
        clean.s.large().len() == 0,
        reads_alike(mid, clean),
        walks_source(clean, done, r, of[n as int].of),
        now.work == done.work,
        now.s.follows() == done.s.follows(),
        now.s.named() == done.s.named(),
        now.s.large() == mid.s.large() + done.s.large(),
        reads_alike(done, now),
    ensures
        gathers(k, input, now, tables.push(r), of, n + 1),
{
    reveal(gathers);
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(k, input, q, first) && (
        forall|m: int|
            0 <= m < n + 1 ==> covers_source(q, (#[trigger] of[m]).of)) implies has_gathered(
        k,
        input,
        now,
        tables.push(r),
        of,
        n + 1,
        q,
        first,
    ) by {
        assert(has_gathered(k, input, mid, tables, of, n, q, first));
        assert(covers_source(q, of[n as int].of));
        if now.s.large().len() == k.s.large().len() {
            lemma_knows_on(mid, clean, q);
            let t = source(q, of[n as int].of);
            assert(super::sourced::makes(clean, done, r, q, t));
            if now.work < super::MOST_WORK {
                lemma_knows_on(done, now, q);
                lemma_all_still(mid, now, tables, q, tables_of(q, first, of, n));
                let all = tables_of(q, first, of, n + 1);
                assert(all =~= tables_of(q, first, of, n).push(t));
                assert(at_work(now, r, q, t));
                assert(are_at_work(now, tables.push(r), q, all)) by {
                    assert forall|i: int| 0 <= i < tables.len() + 1 implies at_work(
                        now,
                        #[trigger] tables.push(r)[i],
                        q,
                        all[i],
                    ) by {
                        if i < tables.len() {
                            assert(at_work(now, tables[i], q, tables_of(q, first, of, n)[i]));
                        }
                    }
                }
                if begins_well(k, input, q, first) {
                    assert forall|i: int| 0 <= i < tables.len() + 1 implies stands(
                        now,
                        #[trigger] tables.push(r)[i],
                        q,
                        all[i],
                    ) by {
                        if i < tables.len() {
                            assert(stands(now, tables[i], q, tables_of(q, first, of, n)[i]));
                        }
                    }
                }
            }
        }
    }
}

/// Tables that were walked are what they were once more plans have names.
proof fn lemma_all_still(was: Kql, is: Kql, of: Seq<Table>, q: Asked, all: Seq<Tabled>)
    requires
        are_at_work(was, of, q, all),
        extends(was.s.named(), is.s.named()),
        is.s.follows() == was.s.follows(),
        is.given@ == was.given@,
        knows(is, q),
        all_apart(is.s.named()),
    ensures
        are_at_work(is, of, q, all),
        all_stand(was, of, q, all) ==> all_stand(is, of, q, all),
{
    assert forall|i: int| 0 <= i < of.len() implies at_work(is, #[trigger] of[i], q, all[i]) by {
        assert(at_work(was, of[i], q, all[i]));
        super::frame::lemma_given_always_later(
            was.given@,
            all[i].given,
            q,
            was.s.named(),
            is.s.named(),
        );
    }
    if all_stand(was, of, q, all) {
        assert forall|i: int| 0 <= i < of.len() implies stands(is, #[trigger] of[i], q, all[i]) by {
            assert(stands(was, of[i], q, all[i]));
            lemma_more_named(of[i].plan.formal(), was.s.named(), is.s.named(), q, all[i]);
        }
    }
}

// ------------------------------------------------------------------ the columns
/// The columns that some tables have, with their types.
pub(in crate::kql) open spec fn columns_seen(of: Seq<Table>) -> Seq<Seq<(Text, Type)>> {
    of.map_values(|t: Table| known(t.columns@))
}

/// Whether these are the columns of the first `i` tables and the first `m` of the next, each
/// name once and of one type.
pub(in crate::kql) open spec fn merges(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    out: Seq<(Text, Type)>,
) -> bool {
    &&& i < of.len() ==> m <= of[i as int].len()
    &&& names_of(out) == if i < of.len() {
        more_names(names_in(of, i), of[i as int], m)
    } else {
        names_in(of, of.len())
    }
    &&& forall|a: int, b: int|
        0 <= a < b < out.len() ==> (#[trigger] out[a]).0 != (#[trigger] out[b]).0
    &&& forall|a: int, b: int|
        0 <= a < of.len() && 0 <= b < of[a].len() && (a < i || a == i && b < m) ==> out.contains(
            #[trigger] of[a][b],
        )
    &&& forall|k: int| 0 <= k < out.len() ==> has_typed(of, (#[trigger] out[k]).0, out[k].1)
}

pub(in crate::kql) proof fn lemma_merges_none(of: Seq<Seq<(Text, Type)>>)
    ensures
        merges(of, 0, 0, Seq::empty()),
{
    assert(names_of(Seq::empty()) =~= Seq::<Text>::empty());
}

/// The next table begins.
pub(in crate::kql) proof fn lemma_merges_next(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    out: Seq<(Text, Type)>,
)
    requires
        i < of.len(),
        merges(of, i, of[i as int].len(), out),
    ensures
        merges(of, i + 1, 0, out),
{
    assert(names_in(of, i + 1) == more_names(names_in(of, i), of[i as int], of[i as int].len()));
}

/// A column that is there, of the same type.
pub(in crate::kql) proof fn lemma_merges_same(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    out: Seq<(Text, Type)>,
    k: int,
)
    requires
        i < of.len(),
        m < of[i as int].len(),
        merges(of, i, m, out),
        0 <= k < out.len(),
        out[k] == of[i as int][m as int],
    ensures
        merges(of, i, m + 1, out),
{
    assert(names_of(out)[k] == out[k].0);
    assert(names_of(out).contains(out[k].0));
}

/// A column that is new.
pub(in crate::kql) proof fn lemma_merges_new(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    out: Seq<(Text, Type)>,
    c: (Text, Type),
)
    requires
        i < of.len(),
        m < of[i as int].len(),
        merges(of, i, m, out),
        c == of[i as int][m as int],
        forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).0 != c.0,
    ensures
        merges(of, i, m + 1, out.push(c)),
{
    let more = out.push(c);
    assert(!names_of(out).contains(c.0)) by {
        if names_of(out).contains(c.0) {
            let k = choose|k: int| 0 <= k < names_of(out).len() && names_of(out)[k] == c.0;
            assert(out[k].0 == c.0);
        }
    }
    assert(names_of(more) =~= names_of(out).push(c.0));
    assert(more[out.len() as int] == c);
    assert(has_typed(of, c.0, c.1));
    assert forall|a: int, b: int|
        0 <= a < of.len() && 0 <= b < of[a].len() && (a < i || a == i && b < m
            + 1) implies more.contains(#[trigger] of[a][b]) by {
        if a < i || b < m {
            assert(out.contains(of[a][b]));
            let k = choose|k: int| 0 <= k < out.len() && out[k] == of[a][b];
            assert(more[k] == out[k]);
        }
    }
}

/// A column of a name that is there with another type: the tables clash.
pub(in crate::kql) proof fn lemma_merges_clash(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    out: Seq<(Text, Type)>,
    k: int,
)
    requires
        i < of.len(),
        m < of[i as int].len(),
        merges(of, i, m, out),
        0 <= k < out.len(),
        out[k].0 == of[i as int][m as int].0,
        out[k].1 != of[i as int][m as int].1,
    ensures
        clashes(of, out[k].0),
{
    let c = of[i as int][m as int];
    assert(has_typed(of, c.0, c.1));
    assert(has_typed(of, out[k].0, out[k].1));
}

/// Of all tables, they are those of the `union`, and no name is of two types.
pub(in crate::kql) proof fn lemma_merged(of: Seq<Seq<(Text, Type)>>, out: Seq<(Text, Type)>)
    requires
        merges(of, of.len(), 0, out),
    ensures
        forall|name: Text| !#[trigger] clashes(of, name),
        union_columns(of, false) == out,
{
    assert forall|name: Text| !#[trigger] clashes(of, name) by {
        if clashes(of, name) {
            let (a, b) = choose|a: Type, b: Type|
                #![trigger has_typed(of, name, a), has_typed(of, name, b)]
                a != b && has_typed(of, name, a) && has_typed(of, name, b);
            let ka = lemma_seen(of, out, name, a);
            let kb = lemma_seen(of, out, name, b);
            assert(out[ka].0 == out[kb].0);
        }
    }
    lemma_until(of, out, out.len());
    assert(names_of(out).len() == out.len());
    assert(out.take(out.len() as int) =~= out);
}

/// Where a column of the tables stands among those of the `union`.
proof fn lemma_seen(of: Seq<Seq<(Text, Type)>>, out: Seq<(Text, Type)>, name: Text, ty: Type) -> (k:
    int)
    requires
        merges(of, of.len(), 0, out),
        has_typed(of, name, ty),
    ensures
        0 <= k < out.len(),
        out[k] == (name, ty),
{
    let (i, m) = choose|i: int, m: int|
        0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (name, ty);
    assert(out.contains(of[i][m]));
    choose|k: int| 0 <= k < out.len() && out[k] == (name, ty)
}

/// The first `n` names have the first `n` columns.
pub(in crate::kql) proof fn lemma_until(of: Seq<Seq<(Text, Type)>>, out: Seq<(Text, Type)>, n: nat)
    requires
        merges(of, of.len(), 0, out),
        n <= out.len(),
        forall|name: Text| !#[trigger] clashes(of, name),
    ensures
        columns_until(of, false, n) == out.take(n as int),
    decreases n,
{
    if n == 0 {
        assert(out.take(0) =~= Seq::empty());
    } else {
        lemma_until(of, out, (n - 1) as nat);
        let c = out[n - 1];
        assert(names_of(out)[n - 1] == c.0);
        assert(!clashes(of, c.0));
        lemma_only_type(of, c.0, c.1);
        assert(columns_for(of, c.0, false) =~= seq![c]);
        assert(out.take(n as int) =~= out.take(n - 1) + seq![c]);
    }
}

/// A name of one type has that alone.
proof fn lemma_only_type(of: Seq<Seq<(Text, Type)>>, name: Text, ty: Type)
    requires
        !clashes(of, name),
        has_typed(of, name, ty),
    ensures
        types_in(of, name, of.len()) =~= seq![ty],
{
    lemma_types_in(of, name, of.len());
    let types = types_in(of, name, of.len());
    let (i, m) = choose|i: int, m: int|
        0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (name, ty);
    assert(types.contains(of[i][m].1));
    assert forall|k: int| 0 <= k < types.len() implies types[k] == ty by {
        assert(has_typed(of, name, types[k]));
    }
    if types.len() > 1 {
        assert(types[0] != types[1]);
    }
}

/// The types of a name are those that the tables give it, each once.
pub(in crate::kql) proof fn lemma_types_in(of: Seq<Seq<(Text, Type)>>, name: Text, n: nat)
    requires
        n <= of.len(),
    ensures
        ({
            let types = types_in(of, name, n);
            &&& forall|k: int| 0 <= k < types.len() ==> has_typed(of, name, #[trigger] types[k])
            &&& forall|a: int, b: int| 0 <= a < b < types.len() ==> types[a] != types[b]
            &&& forall|i: int, m: int|
                0 <= i < n && 0 <= m < of[i].len() && (#[trigger] of[i][m]).0 == name
                    ==> types.contains(of[i][m].1)
        }),
    decreases n,
{
    if n > 0 {
        lemma_types_in(of, name, (n - 1) as nat);
        lemma_more_types(of, name, (n - 1) as nat, of[n - 1].len());
        let types = types_in(of, name, n);
        let done = types_in(of, name, (n - 1) as nat);
        assert(types == more_types(done, of[n - 1], name, of[n - 1].len()));
        assert forall|i: int, m: int|
            0 <= i < n && 0 <= m < of[i].len() && (#[trigger] of[i][m]).0
                == name implies types.contains(of[i][m].1) by {
            assert(i < n - 1 || m < of[n - 1].len());
        }
    }
}

/// The same with the first `m` columns of one table more.
proof fn lemma_more_types(of: Seq<Seq<(Text, Type)>>, name: Text, n: nat, m: nat)
    requires
        n < of.len(),
        m <= of[n as int].len(),
        ({
            let types = types_in(of, name, n);
            &&& forall|k: int| 0 <= k < types.len() ==> has_typed(of, name, #[trigger] types[k])
            &&& forall|a: int, b: int| 0 <= a < b < types.len() ==> types[a] != types[b]
            &&& forall|i: int, m: int|
                0 <= i < n && 0 <= m < of[i].len() && (#[trigger] of[i][m]).0 == name
                    ==> types.contains(of[i][m].1)
        }),
    ensures
        ({
            let types = more_types(types_in(of, name, n), of[n as int], name, m);
            &&& forall|k: int| 0 <= k < types.len() ==> has_typed(of, name, #[trigger] types[k])
            &&& forall|a: int, b: int| 0 <= a < b < types.len() ==> types[a] != types[b]
            &&& forall|i: int, j: int|
                0 <= i <= n && 0 <= j < of[i].len() && (i < n || j < m) && (#[trigger] of[i][j]).0
                    == name ==> types.contains(of[i][j].1)
        }),
    decreases m,
{
    if m > 0 {
        lemma_more_types(of, name, n, (m - 1) as nat);
        let before = more_types(types_in(of, name, n), of[n as int], name, (m - 1) as nat);
        let after = more_types(types_in(of, name, n), of[n as int], name, m);
        let c = of[n as int][m - 1];
        if c.0 == name {
            assert(has_typed(of, name, c.1));
            if !before.contains(c.1) {
                assert(after == before.push(c.1));
                assert(after[before.len() as int] == c.1);
                assert forall|t: Type| before.contains(t) implies after.contains(t) by {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == t;
                    assert(after[k] == t);
                }
            }
        }
    }
}

// ------------------------------------------------------------------ the plan
/// The plans of some tables.
pub(in crate::kql) open spec fn plans_of(of: Seq<Table>) -> Seq<Plan> {
    of.map_values(|t: Table| t.plan)
}

/// Whether no table has a column for a copy or an order alone.
pub(in crate::kql) open spec fn all_bare(of: Seq<Table>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).copies.keeps_none() && of[i].order@.len() == 0
}

/// Whether a plan sets the texts among some columns that the query names, of the rows of
/// another.
pub(in crate::kql) open spec fn puts_texts(
    names: BTreeSet<String>,
    j: formal::Json,
    columns: Seq<(Text, Type)>,
    r: formal::Json,
) -> bool {
    let kept = texts_among(names_of_query(names), columns, columns.len());
    if kept.len() == 0 {
        r == j
    } else {
        exists|set: Seq<(String, Term)>| #[trigger]
            sets_kept(set, kept) && is_node(
                r,
                "map"@,
                seq![("input"@, j), ("set"@, each_pair(set))],
            )
    }
}

/// Whether a plan keeps these columns of the rows of another, and sets none.
pub(in crate::kql) open spec fn is_kept(
    input: formal::Json,
    columns: Seq<(Text, Type)>,
    r: formal::Json,
) -> bool {
    exists|keep: Seq<String>| #[trigger]
        reads_names(keep, columns) && is_node(
            r,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(Seq::empty())), ("keep"@, each_name(keep))],
        )
}

/// Whether some names are those of these columns.
pub(in crate::kql) open spec fn reads_names(
    names: Seq<String>,
    columns: Seq<(Text, Type)>,
) -> bool {
    names.map_values(|n: String| n@) == names_of(columns)
}

/// Whether a plan is the `union` of those of some tables, with `kind=inner` of these columns.
pub(in crate::kql) open spec fn is_union_of(
    j: formal::Json,
    of: Seq<Table>,
    inner: bool,
    columns: Seq<(Text, Type)>,
) -> bool {
    exists|all: formal::Json| #[trigger]
        is_node(all, "union"@, seq![("inputs"@, each_plan(plans_of(of)))]) && if inner {
            is_kept(all, columns, j)
        } else {
            j == all
        }
}

/// Whether a table is the rows of some others, one after the other.
pub(in crate::kql) open spec fn is_together(
    names: BTreeSet<String>,
    of: Seq<Table>,
    inner: bool,
    r: Table,
) -> bool {
    &&& r.open == exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).open
    &&& r.order@.len() == 0
    &&& r.split@.len() == 0
    &&& r.copies.keeps_none()
    &&& all_bare(of) && of.len() == 1 && !inner ==> r.plan == of[0].plan
    &&& all_bare(of) && of.len() == 1 && inner ==> is_kept(
        of[0].plan.formal(),
        known(r.columns@),
        r.plan.formal(),
    )
    &&& all_bare(of) && of.len() > 1 ==> exists|j: formal::Json| #[trigger]
        puts_texts(names, j, known(r.columns@), r.plan.formal()) && is_union_of(
            j,
            of,
            inner,
            known(r.columns@),
        )
}

/// A `union` of some plans is read as those plans.
proof fn lemma_union_read(j: formal::Json, parts: Seq<Plan>, p: means_as::Plan)
    requires
        says_plan(j, p),
        is_node(j, "union"@, seq![("inputs"@, each_plan(parts))]),
    ensures
        p matches means_as::Plan::Union { inputs, tag } && tag is None && inputs.len()
            == parts.len() && forall|i: int|
            0 <= i < parts.len() ==> says_plan(parts[i].formal(), #[trigger] inputs[i]),
{
    reveal_strlit("node");
    reveal_strlit("inputs");
    reveal_strlit("tag");
    let all = seq![("node"@, formal::Json::Str("union"@))] + seq![("inputs"@, each_plan(parts))];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "inputs"@, 1);
    lemma_under(all, "tag"@, -1);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "inputs"@) == member(all, "inputs"@));
    assert(get(j, "tag"@) == member(all, "tag"@));
    lemma_union_says(j, p);
    let inputs = p->Union_inputs;
    let written = each_plan(parts)->List_0;
    assert forall|i: int| 0 <= i < parts.len() implies says_plan(
        parts[i].formal(),
        #[trigger] inputs[i],
    ) by {
        assert(written[i] == parts[i].formal());
    }
}

/// What stops one of several stops them all, and nothing else does.
proof fn lemma_one_stops<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        each(n, f) matches Err(stop) ==> exists|i: int|
            0 <= i < n && #[trigger] f(i) == Err::<T, Stop>(stop),
        each(n, f) matches Ok(all) ==> all.len() == n && forall|i: int|
            0 <= i < n ==> #[trigger] f(i) == Ok::<T, Stop>(all[i]),
    decreases n,
{
    if n > 0 {
        lemma_one_stops((n - 1) as nat, f);
        if each(n, f) is Err {
            assert(f(n - 1) == f(n - 1));
        }
    }
}

/// What a `union` gives: the stop of one of its inputs, or the rows of each in turn.
proof fn lemma_union_told(w: World, p: means_as::Plan, at: Scope)
    requires
        p matches means_as::Plan::Union { tag, .. } && tag is None,
    ensures
        p matches means_as::Plan::Union { inputs, .. } && match table(w, p, at) {
            Err(stop) => exists|i: int|
                0 <= i < inputs.len() && #[trigger] table(w, inputs[i], input_at(at, i as nat))
                    == Err::<Tuples, Stop>(stop),
            Ok(rows) => exists|tabs: Seq<Tuples>| #[trigger]
                tabs.flatten() == rows && tabs.len() == inputs.len() && forall|i: int|
                    0 <= i < inputs.len() ==> #[trigger] table(w, inputs[i], input_at(at, i as nat))
                        == Ok::<Tuples, Stop>(tabs[i]),
        },
{
    union_is(w, p, at);
    reveal(tables);
    if let means_as::Plan::Union { inputs, tag } = p {
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        broadcast use each_same;

        assert(tables(w, inputs, at) == each(inputs.len(), f));
        lemma_one_stops(inputs.len(), f);
        match each(inputs.len(), f) {
            Err(stop) => {
                let i = choose|i: int|
                    0 <= i < inputs.len() && #[trigger] f(i) == Err::<Tuples, Stop>(stop);
                assert(table(w, inputs[i], input_at(at, i as nat)) == Err::<Tuples, Stop>(stop));
            },
            Ok(tabs) => {
                assert forall|i: int| 0 <= i < inputs.len() implies #[trigger] table(
                    w,
                    inputs[i],
                    input_at(at, i as nat),
                ) == Ok::<Tuples, Stop>(tabs[i]) by {
                    assert(f(i) == Ok::<Tuples, Stop>(tabs[i]));
                }
                lemma_union_rows(w, p, at, tabs);
            },
        }
    }
}

// ------------------------------------------------------------------ the rows
/// The rows of a table without what stands behind each, and with some columns set.
pub(in crate::kql) open spec fn set_in(kept: Seq<Kept>, rows: Seq<Record>) -> Seq<Record> {
    rows.map_values(|row: Record| as_kql_has(kept, row))
}

/// The same of each of some tables, as the plan of the tables shows its rows.
pub(in crate::kql) open spec fn set_in_each(
    kept: Seq<Kept>,
    inner: bool,
    known: Seq<(Text, Type)>,
    tabs: Seq<Tuples>,
) -> Seq<Seq<Record>> {
    tabs.map_values(|rows: Tuples| set_in(kept, shown(inner, known, bare_rows(rows))))
}

/// To set columns in the rows of several tables is to set them in each table's.
proof fn lemma_set_in_each(
    kept: Seq<Kept>,
    inner: bool,
    known: Seq<(Text, Type)>,
    tabs: Seq<Tuples>,
)
    ensures
        set_in(kept, shown(inner, known, bare_rows(tabs.flatten()))) == set_in_each(
            kept,
            inner,
            known,
            tabs,
        ).flatten(),
    decreases tabs.len(),
{
    let each = set_in_each(kept, inner, known, tabs);
    let all = set_in(kept, shown(inner, known, bare_rows(tabs.flatten())));
    if tabs.len() == 0 {
        assert(all =~= each.flatten());
    } else {
        lemma_set_in_each(kept, inner, known, tabs.drop_first());
        assert(each.drop_first() =~= set_in_each(kept, inner, known, tabs.drop_first()));
        assert(each.first() == set_in(kept, shown(inner, known, bare_rows(tabs.first()))));
        assert(tabs.flatten() == tabs.first() + tabs.drop_first().flatten());
        assert(all =~= each.first() + each.drop_first().flatten());
    }
}

/// What holds of each row of each table holds of all rows.
proof fn lemma_each_fits(q: Asked, t: Tabled, rows: Seq<Seq<Record>>)
    requires
        forall|i: int| 0 <= i < rows.len() ==> all_fit(q, t, #[trigger] rows[i]),
    ensures
        all_fit(q, t, rows.flatten()),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rest = rows.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies all_fit(q, t, #[trigger] rest[i]) by {
            assert(rest[i] == rows[i + 1]);
        }
        lemma_each_fits(q, t, rest);
        assert(rows.flatten() == rows.first() + rest.flatten());
        assert(all_fit(q, t, rows[0]));
    }
}

/// The rows of one table are its rows.
proof fn lemma_one_table(rows: Seq<Record>)
    ensures
        seq![rows].flatten() == rows,
{
    let all = seq![rows];
    assert(all.drop_first() =~= Seq::empty());
    assert(all.flatten() == all.first() + all.drop_first().flatten());
    assert(all.flatten() =~= rows);
}

/// The one element of a value is asked for once.
pub(in crate::kql) proof fn lemma_one_twice(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_twice(items[0]);
        }
    }
}

/// The texts that a `union` sets: each is one of its columns that the query names, and each
/// such column is set.
pub(in crate::kql) proof fn lemma_texts_among(
    names: vstd::set::Set<Text>,
    columns: Seq<(Text, Type)>,
    n: nat,
)
    requires
        n <= columns.len(),
    ensures
        ({
            let kept = texts_among(names, columns, n);
            &&& forall|i: int|
                0 <= i < kept.len() ==> {
                    &&& (#[trigger] kept[i]).is_text
                    &&& kept[i].of == kept[i].name
                    &&& names.contains(kept[i].name)
                    &&& columns.contains((kept[i].name, Type::Str))
                }
            &&& forall|m: int|
                0 <= m < n && (#[trigger] columns[m]).1 == Type::Str && names.contains(columns[m].0)
                    ==> sets_name(kept, columns[m].0)
        }),
    decreases n,
{
    if n > 0 {
        lemma_texts_among(names, columns, (n - 1) as nat);
        let (was, is) = (
            texts_among(names, columns, (n - 1) as nat),
            texts_among(names, columns, n),
        );
        let c = columns[n - 1];
        if c.1 == Type::Str && names.contains(c.0) {
            assert(is[was.len() as int].name == c.0);
            assert(columns.contains((c.0, Type::Str)));
        }
        assert forall|m: int|
            0 <= m < n && (#[trigger] columns[m]).1 == Type::Str && names.contains(
                columns[m].0,
            ) implies sets_name(is, columns[m].0) by {
            if m < n - 1 {
                let i = choose|i: int|
                    0 <= i < was.len() && (#[trigger] was[i]).name == columns[m].0;
                assert(is[i] == was[i]);
            }
        }
    }
}

/// Whether some column that is set has this name.
pub(in crate::kql) open spec fn sets_name(kept: Seq<Kept>, name: Text) -> bool {
    exists|i: int| 0 <= i < kept.len() && (#[trigger] kept[i]).name == name
}

/// The columns that are set, with their values.
pub(in crate::kql) open spec fn set_of(kept: Seq<Kept>, row: Record) -> Record {
    Seq::new(kept.len(), |k: int| (kept[k].name, kept_value(kept[k], row)))
}

/// What the last of the columns set to a name has is what each of them has.
pub(in crate::kql) proof fn lemma_set_has(kept: Seq<Kept>, row: Record, name: Text, n: nat)
    requires
        n <= kept.len(),
        forall|i: int|
            0 <= i < kept.len() ==> (#[trigger] kept[i]).is_text && kept[i].of == kept[i].name,
    ensures
        ({
            let has = as_map(set_of(kept, row).take(n as int));
            &&& has.contains_key(name) <==> exists|i: int|
                0 <= i < n && (#[trigger] kept[i]).name == name
            &&& has.contains_key(name) ==> has[name] == kept_value(
                Kept { name, of: name, is_text: true },
                row,
            )
        }),
    decreases n,
{
    let set = set_of(kept, row);
    if n == 0 {
        assert(set.take(0) =~= Seq::empty());
    } else {
        lemma_set_has(kept, row, name, (n - 1) as nat);
        assert(set.take(n as int).drop_last() =~= set.take(n - 1));
        assert(set.take(n as int).last() == set[n - 1]);
        lemma_as_map_last(set.take(n as int), name);
        if kept[n - 1].name != name && set.take(n as int).len() > 0 {
            assert forall|i: int| 0 <= i < n && (#[trigger] kept[i]).name == name implies i < n
                - 1 by {}
        }
    }
}

/// A row with the texts of a `union` set has them.
pub(in crate::kql) proof fn lemma_texts_fit(q: Asked, u: Tabled, row: Record)
    requires
        in_order(row),
        u.stored == Map::<Text, Text>::empty(),
        plain_names(u.columns),
    ensures
        fits_row(q, u, as_kql_has(texts_among(q.names, u.columns, u.columns.len()), row)),
{
    let kept = texts_among(q.names, u.columns, u.columns.len());
    let made = as_kql_has(kept, row);
    let set = set_of(kept, row);
    lemma_texts_among(q.names, u.columns, u.columns.len());
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        made,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(made)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_there(u.columns, name);
        let m = choose|m: int|
            0 <= m < u.columns.len() && #[trigger] u.columns[m] == (name, Type::Str);
        assert(sets_name(kept, name));
        lemma_set_has(kept, row, name, kept.len());
        assert(set.take(kept.len() as int) =~= set);
        lemma_one_twice(column(Value::Map(row), name));
        assert(doubled(u.columns[m].0) == name);
        assert(kept_as(u.stored, name) == name);
        assert(as_map(made)[name] == as_map(set)[name]);
    }
}

/// A row that has its texts is what it is with them set, but for lists of one.
proof fn lemma_texts_there(q: Asked, u: Tabled, row: Record)
    requires
        fits_row(q, u, row),
        u.stored == Map::<Text, Text>::empty(),
        plain_names(u.columns),
        forall|name: Text, ty: Type| #[trigger]
            u.columns.contains((name, ty)) ==> found(u.columns, name) == Some(ty),
    ensures
        same_but_nulls(row, as_kql_has(texts_among(q.names, u.columns, u.columns.len()), row)),
{
    let kept = texts_among(q.names, u.columns, u.columns.len());
    let made = as_kql_has(kept, row);
    let set = set_of(kept, row);
    lemma_texts_among(q.names, u.columns, u.columns.len());
    lemma_over_map(row, set);
    assert(set.take(kept.len() as int) =~= set);
    assert forall|c: Text| #[trigger] as_map(set).contains_key(c) implies as_map(row).contains_key(
        c,
    ) && as_map(set)[c] == one(as_map(row)[c]) by {
        lemma_set_has(kept, row, c, kept.len());
        let i = choose|i: int| 0 <= i < kept.len() && (#[trigger] kept[i]).name == c;
        assert(u.columns.contains((c, Type::Str)));
        assert(found(u.columns, c) == Some(Type::Str));
        let m = choose|m: int| 0 <= m < u.columns.len() && u.columns[m] == (c, Type::Str);
        assert(doubled(u.columns[m].0) == c);
        assert(kept_as(u.stored, c) == c);
        assert(as_map(row).contains_key(c));
        lemma_column_there(row, c);
    }
    assert forall|c: Text| #[trigger] as_map(row).contains_key(c) implies as_map(made).contains_key(
        c,
    ) && (as_map(row)[c] == as_map(made)[c] || one(as_map(row)[c]) == as_map(made)[c]) by {
        if as_map(set).contains_key(c) {
        }
    }
    assert forall|c: Text| #[trigger] as_map(made).contains_key(c) implies as_map(row).contains_key(
        c,
    ) by {
        if !as_map(row).contains_key(c) {
            assert(as_map(set).contains_key(c));
        }
    }
}

/// Where no name is of two types, a row of a `union` is the row with its table's name and its
/// texts.
proof fn lemma_row_of(
    names: vstd::set::Set<Text>,
    of: Seq<Seq<(Text, Type)>>,
    columns: Seq<(Text, Type)>,
    known: Seq<(Text, Type)>,
    inner: bool,
    row: Record,
    tag: Option<(Text, Text)>,
)
    requires
        forall|name: Text| !#[trigger] clashes(of, name),
    ensures
        union_row(names, of, columns, known, inner, tag, row) == as_kql_has(
            texts_among(names, known, known.len()),
            with_tag(
                tag,
                if inner {
                    only_columns(Map::empty(), row, names_of(known))
                } else {
                    row
                },
            ),
        ),
{
}

/// What the meaning says of a `union` that is covered.
proof fn lemma_unioned_is(q: Asked, all: Seq<Tabled>, inner: bool, tags: Option<(Text, Seq<Text>)>)
    requires
        unites(q, all),
        tag_apart(all, tags),
        inner ==> tags is None && shares(all),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
    ensures
        ({
            let u = unioned(q, all, inner, tags);
            &&& u.columns == known_of(all, inner, tags)
            &&& u.stored == Map::<Text, Text>::empty()
            &&& u.may == in_any_order(
                union_rows(q.names, all, known_of(all, inner, tags), inner, tags),
            )
            &&& plain_names(u.columns)
        }),
        inner ==> {
            let known = known_of(all, inner, tags);
            &&& all_simple(names_of(known))
            &&& forall|k: int|
                0 <= k < known.len() ==> union_columns(columns_in(all), false).contains(
                    #[trigger] known[k],
                )
            &&& forall|a: int, b: int|
                0 <= a < b < known.len() ==> (#[trigger] known[a]).0 != (#[trigger] known[b]).0
        },
{
    if !inner {
        lemma_tagged_is(q, all, tags);
    } else {
        let of = columns_in(all);
        let out = union_columns(of, false);
        assert(of.len() == all.len());
        lemma_shared_filter(of, out);
        let known = union_columns(of, true);
        assert(!exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).open);
        assert forall|k: int| 0 <= k < known.len() implies doubled((#[trigger] known[k]).0)
            == known[k].0 by {
            assert(out.contains(known[k]));
            let m = choose|m: int| 0 <= m < out.len() && out[m] == known[k];
            assert(doubled(out[m].0) == out[m].0);
        }
        assert forall|c: Text| #[trigger] names_of(known).contains(c) implies doubled(c) == c
            && !c.contains('.') by {
            let k = choose|k: int| 0 <= k < names_of(known).len() && names_of(known)[k] == c;
            assert(known[k].0 == c);
        }
    }
}

/// The texts of a `union` that `kind=inner` keeps are among its names.
proof fn lemma_shared_texts(names: vstd::set::Set<Text>, known: Seq<(Text, Type)>)
    ensures
        texts_of(texts_among(names, known, known.len()), names_of(known)),
{
    let kept = texts_among(names, known, known.len());
    lemma_texts_among(names, known, known.len());
    assert forall|i: int| 0 <= i < kept.len() implies {
        &&& (#[trigger] kept[i]).is_text
        &&& kept[i].of == kept[i].name
        &&& names_of(known).contains(kept[i].name)
    } by {
        assert(known.contains((kept[i].name, Type::Str)));
        let m = choose|m: int| 0 <= m < known.len() && known[m] == (kept[i].name, Type::Str);
        assert(names_of(known)[m] == kept[i].name);
    }
}

/// A row in order is itself.
proof fn lemma_same_itself(row: Record)
    requires
        in_order(row),
    ensures
        same_but_nulls(row, row),
{
}

/// The rows of the tables in turn are ones that the `union` gives, in the order they come.
proof fn lemma_in_turn(
    q: Asked,
    all: Seq<Tabled>,
    fates: Seq<Fate<Seq<Record>>>,
    rows: Seq<Seq<Record>>,
    f: Fate<Seq<Record>>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        unites(q, all),
        tag_apart(all, tags),
        inner ==> tags is None && shares(all),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
        union_gives(q.names, all, known_of(all, inner, tags), inner, tags, fates, rows, f),
    ensures
        (unioned(q, all, inner, tags).may)(f),
{
    let may = union_rows(q.names, all, known_of(all, inner, tags), inner, tags);
    lemma_unioned_is(q, all, inner, tags);
    assert(may(f));
    match f {
        Err(_) => {
            assert(reorders(may, f, Seq::empty(), f));
        },
        Ok(out) => {
            let order = Seq::new(out.len(), |i: int| i);
            assert(opentide_semantics::env::is_order(order, out.len()));
            assert(in_order_of(out, order) =~= out);
            assert(reorders(may, f, order, f));
        },
    }
}

/// The plan of a table alone gives what the `union` of it allows.
proof fn lemma_alone_here(q: Asked, all: Seq<Tabled>, w: World, p: means_as::Plan, at: Scope)
    requires
        unites(q, all),
        all.len() == 1,
        gives_so(q, all[0], w, p, at),
        merges(columns_in(all), 1, 0, union_columns(columns_in(all), false)),
    ensures
        gives_so(q, unioned(q, all, false, None), w, p, at),
{
    let u = unioned(q, all, false, None);
    let known = union_columns(columns_in(all), false);
    let kept = texts_among(q.names, known, known.len());
    match table(w, p, at) {
        Err(stop) => {
            let f = Err::<Seq<Record>, Stop>(stop);
            let fates = seq![f];
            assert(fates[0] == f);
            assert(union_gives(q.names, all, known, false, None, fates, Seq::empty(), f));
            assert(known_of(all, false, None) == known);
            lemma_in_turn(q, all, fates, Seq::empty(), f, false, None);
        },
        Ok(got) => {
            let rows = bare_rows(got);
            let f = Ok::<Seq<Record>, Stop>(rows);
            let (fates, each) = (seq![f], seq![rows]);
            lemma_one_table(rows);
            assert forall|j: int| 0 <= j < rows.len() implies fits_row(q, u, #[trigger] rows[j])
                && is_union_row(
                q.names,
                columns_in(all),
                all[0],
                known,
                false,
                None,
                rows[j],
                rows[j],
            ) by {
                assert(fits_row(q, all[0], rows[j]));
                lemma_alone_fits(q, all, rows[j]);
                lemma_found_all(known);
                lemma_texts_there(q, u, rows[j]);
                lemma_row_of(q.names, columns_in(all), all[0].columns, known, false, rows[j], None);
                assert(is_named_row(all[0].stored, rows[j], rows[j]));
            }
            assert(are_union_rows(q.names, all, known, false, None, fates[0], each[0], 0));
            assert(union_gives(q.names, all, known, false, None, fates, each, f));
            assert(known_of(all, false, None) == known);
            lemma_in_turn(q, all, fates, each, f, false, None);
        },
    }
}

/// Of columns each of a name of its own, each is the one that its name finds.
proof fn lemma_found_all(columns: Seq<(Text, Type)>)
    requires
        forall|a: int, b: int|
            0 <= a < b < columns.len() ==> (#[trigger] columns[a]).0 != (#[trigger] columns[b]).0,
    ensures
        forall|name: Text, ty: Type| #[trigger]
            columns.contains((name, ty)) ==> found(columns, name) == Some(ty),
{
    assert forall|name: Text, ty: Type| #[trigger] columns.contains((name, ty)) implies found(
        columns,
        name,
    ) == Some(ty) by {
        let m = choose|m: int| 0 <= m < columns.len() && columns[m] == (name, ty);
        lemma_found_at(columns, m);
        let k = choose|k: int|
            0 <= k < columns.len() && #[trigger] columns[k] == (name, found(columns, name)->0);
        if k < m {
            assert(columns[k].0 != columns[m].0);
        }
        if m < k {
            assert(columns[m].0 != columns[k].0);
        }
    }
}

/// A column that is there is found.
proof fn lemma_found_at(columns: Seq<(Text, Type)>, m: int)
    requires
        0 <= m < columns.len(),
    ensures
        found(columns, columns[m].0) is Some,
        exists|k: int|
            0 <= k < columns.len() && #[trigger] columns[k] == (
                columns[m].0,
                found(columns, columns[m].0)->0,
            ),
    decreases columns.len(),
{
    if columns[0].0 != columns[m].0 {
        lemma_found_at(columns.drop_first(), m - 1);
        assert(columns.drop_first()[m - 1] == columns[m]);
    }
    lemma_found_there(columns, columns[m].0);
}

/// A row of the only table has the texts of the `union`.
proof fn lemma_alone_fits(q: Asked, all: Seq<Tabled>, row: Record)
    requires
        unites(q, all),
        all.len() == 1,
        fits_row(q, all[0], row),
        merges(columns_in(all), 1, 0, union_columns(columns_in(all), false)),
    ensures
        fits_row(q, unioned(q, all, false, None), row),
{
    let u = unioned(q, all, false, None);
    let of = columns_in(all);
    assert(of[0] == all[0].columns);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        row,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(row)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_there(u.columns, name);
        let k = choose|k: int|
            0 <= k < u.columns.len() && #[trigger] u.columns[k] == (name, Type::Str);
        assert(has_typed(of, name, Type::Str));
        let (i, m) = choose|i: int, m: int|
            0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (name, Type::Str);
        lemma_found_at(all[0].columns, m);
        let j = choose|j: int|
            0 <= j < all[0].columns.len() && #[trigger] all[0].columns[j] == (
                name,
                found(all[0].columns, name)->0,
            );
        assert(of[0][j].0 == name);
        assert(has_typed(of, name, found(all[0].columns, name)->0));
        assert(!clashes(of, name));
        assert(found(all[0].columns, name) == Some(Type::Str));
    }
}

/// What a `union` of some plans gives, with the texts set, is what the meaning allows.
proof fn lemma_together_here(
    q: Asked,
    all: Seq<Tabled>,
    w: World,
    p: means_as::Plan,
    at: Scope,
    f: Fate<Seq<Record>>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        unites(q, all),
        tag_apart(all, tags),
        inner ==> tags is None && shares(all),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
        p matches means_as::Plan::Union { inputs, tag } && tag is None && inputs.len() == all.len()
            && forall|i: int|
            0 <= i < inputs.len() ==> leg_gives(
                q,
                all[i],
                tag_of(tags, i),
                w,
                #[trigger] inputs[i],
                input_at(at, i as nat),
            ),
        f == match table(w, p, at) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => {
                let known = known_of(all, inner, tags);
                Ok(
                    set_in(
                        texts_among(q.names, known, known.len()),
                        shown(inner, known, bare_rows(rows)),
                    ),
                )
            },
        },
    ensures
        (unioned(q, all, inner, tags).may)(f),
        f matches Ok(rows) ==> all_fit(q, unioned(q, all, inner, tags), rows),
{
    let u = unioned(q, all, inner, tags);
    let known = known_of(all, inner, tags);
    let kept = texts_among(q.names, known, known.len());
    let inputs = p->Union_inputs;
    lemma_unioned_is(q, all, inner, tags);
    lemma_shared_texts(q.names, known);
    let hads = Seq::new(
        all.len(),
        |i: int|
            choose|had: Seq<Record>| #[trigger]
                are_tagged(
                    q,
                    all[i],
                    tag_of(tags, i),
                    had,
                    bare_rows(table(w, inputs[i], input_at(at, i as nat))->Ok_0),
                ),
    );
    let fates = Seq::new(
        all.len(),
        |i: int|
            match table(w, inputs[i], input_at(at, i as nat)) {
                Ok(rows) => Ok::<Seq<Record>, Stop>(hads[i]),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            },
    );
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i].may)(fates[i]) by {
        assert(leg_gives(q, all[i], tag_of(tags, i), w, inputs[i], input_at(at, i as nat)));
    }
    lemma_union_told(w, p, at);
    match table(w, p, at) {
        Err(stop) => {
            let i = choose|i: int|
                0 <= i < inputs.len() && #[trigger] table(w, inputs[i], input_at(at, i as nat))
                    == Err::<Tuples, Stop>(stop);
            assert(fates[i] == Err::<Seq<Record>, Stop>(stop));
            assert(union_gives(q.names, all, known, inner, tags, fates, Seq::empty(), f));
            lemma_in_turn(q, all, fates, Seq::empty(), f, inner, tags);
        },
        Ok(got) => {
            let tabs = choose|tabs: Seq<Tuples>| #[trigger]
                tabs.flatten() == got && tabs.len() == inputs.len() && forall|i: int|
                    0 <= i < inputs.len() ==> #[trigger] table(w, inputs[i], input_at(at, i as nat))
                        == Ok::<Tuples, Stop>(tabs[i]);
            let each = set_in_each(kept, inner, known, tabs);
            lemma_set_in_each(kept, inner, known, tabs);
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] are_union_rows(
                q.names,
                all,
                known,
                inner,
                tags,
                fates[i],
                each[i],
                i,
            ) && all_fit(q, u, each[i]) by {
                assert(leg_gives(q, all[i], tag_of(tags, i), w, inputs[i], input_at(at, i as nat)));
                assert(table(w, inputs[i], input_at(at, i as nat)) == Ok::<Tuples, Stop>(tabs[i]));
                let (had, got, tag) = (hads[i], bare_rows(tabs[i]), tag_of(tags, i));
                let seen = shown(inner, known, got);
                assert(are_tagged(q, all[i], tag, had, got));
                assert(fates[i] == Ok::<Seq<Record>, Stop>(had));
                assert(all[i].stored == Map::<Text, Text>::empty());
                assert forall|j: int| 0 <= j < had.len() implies is_union_row(
                    q.names,
                    columns_in(all),
                    all[i],
                    known,
                    inner,
                    tag,
                    had[j],
                    #[trigger] each[i][j],
                ) && fits_row(q, u, each[i][j]) by {
                    assert(fits_row(q, all[i], had[j]));
                    assert(got[j] == with_tag(tag, had[j]));
                    assert(each[i][j] == as_kql_has(kept, seen[j]));
                    if let Some((name, called)) = tag {
                        lemma_with_in_order(had[j], name, Value::Str(called));
                    }
                    if inner {
                        assert(seen[j] == kept_of(had[j], names_of(known)));
                        lemma_shared_row(had[j], names_of(known), kept);
                        lemma_texts_fit(q, u, seen[j]);
                    } else {
                        lemma_texts_fit(q, u, got[j]);
                        lemma_same_itself(each[i][j]);
                    }
                    lemma_row_of(
                        q.names,
                        columns_in(all),
                        all[i].columns,
                        known,
                        inner,
                        had[j],
                        tag,
                    );
                    assert(is_named_row(all[i].stored, had[j], had[j]));
                }
            }
            assert forall|i: int| 0 <= i < each.len() implies all_fit(q, u, #[trigger] each[i]) by {
                assert(are_union_rows(q.names, all, known, inner, tags, fates[i], each[i], i));
            }
            lemma_each_fits(q, u, each);
            assert(union_gives(q.names, all, known, inner, tags, fates, each, f));
            lemma_in_turn(q, all, fates, each, f, inner, tags);
        },
    }
}

/// What a plan that sets columns gives: what the plan below it does, with them set.
pub(in crate::kql) proof fn lemma_kept_over(
    w: World,
    p: means_as::Plan,
    at: Scope,
    set: Seq<(String, Term)>,
    kept: Seq<Kept>,
)
    requires
        sets_kept(set, kept),
        p matches means_as::Plan::Map { input, set: made, keep, drop } && keep is None
            && drop.names.len() == 0 && drop.like.len() == 0 && made.len() == set.len() && forall|
            i: int,
        |
            0 <= i < made.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                made[i].1,
            ),
    ensures
        match table(w, *p->Map_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(got) && bare_rows(got) == set_in(
                kept,
                bare_rows(rows),
            ),
        },
{
    if let means_as::Plan::Map { input, set: made, keep, drop } = p {
        let values = |row: Record| Seq::new(kept.len(), |k: int| kept_value(kept[k], row));
        let good = |row: Record| true;
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < made.len() implies #[trigger] term_gives(
            w,
            made[k].1,
            here,
            values(here.row)[k],
        ) by {
            assert(set[k].0@ == kept[k].name && reads_kept(set[k].1, kept[k]));
            assert(worth(w, set[k].1, here, kept_value(kept[k], here.row)));
        }
        lemma_map_on(w, p, at, values, good);
        if let Ok(before) = table(w, *input, at.part(0)) {
            let after = table(w, p, at)->Ok_0;
            let want = set_in(kept, bare_rows(before));
            assert forall|i: int| 0 <= i < want.len() implies #[trigger] bare_rows(after)[i]
                == want[i] by {
                let row = before[i].row;
                assert(bare_rows(before)[i] == row);
                assert(staying(row, keep, drop) == row) by {
                    let stays = |c: (Text, Value)|
                        !nodes::names_it(drop, c.0) && match keep {
                            Some(of) => nodes::names_it(of, c.0),
                            None => true,
                        };
                    assert forall|j: int| 0 <= j < row.len() implies stays(#[trigger] row[j]) by {
                        assert(!drop.names.contains(row[j].0));
                    }
                    lemma_all_stay(row, stays);
                }
                assert(Seq::new(made.len(), |k: int| (made[k].0, values(row)[k])) =~= Seq::new(
                    kept.len(),
                    |k: int| (kept[k].name, kept_value(kept[k], row)),
                ));
            }
            assert(bare_rows(after) =~= want);
        }
    }
}

/// The plan of some tables together gives what the `union` allows.
proof fn lemma_together(
    q: Asked,
    names: BTreeSet<String>,
    all: Seq<Tabled>,
    of: Seq<Table>,
    r: Table,
    named: Seq<(Text, formal::Json)>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        unites(q, all),
        tag_apart(all, tags),
        inner ==> tags is None && shares(all),
        q.names == names_of_query(names),
        of.len() == all.len(),
        all_bare(of),
        is_together(names, of, inner, r),
        known(r.columns@) == known_of(all, inner, tags),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
        forall|i: int|
            0 <= i < of.len() ==> gives_leg(
                (#[trigger] of[i]).plan.formal(),
                named,
                q,
                all[i],
                tag_of(tags, i),
            ),
        tags is None ==> gives(of[0].plan.formal(), named, q, all[0]),
    ensures
        gives(r.plan.formal(), named, q, unioned(q, all, inner, tags)),
{
    let u = unioned(q, all, inner, tags);
    let kept = texts_among(q.names, u.columns, u.columns.len());
    assert forall|i: int| 0 <= i < of.len() implies gives_leg(
        #[trigger] plans_of(of)[i].formal(),
        named,
        q,
        all[i],
        tag_of(tags, i),
    ) by {
        assert(plans_of(of)[i] == of[i].plan);
    }
    lemma_unioned_is(q, all, inner, tags);
    reveal(gives);
    let j = r.plan.formal();
    if of.len() == 1 {
        assert(gives(of[0].plan.formal(), named, q, all[0]));
        assert forall|w: World, p: means_as::Plan, at: Scope|
            says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
            q,
            u,
            w,
            p,
            at,
        ) by {
            if inner {
                let keep = choose|keep: Seq<String>| #[trigger]
                    reads_names(keep, u.columns) && is_node(
                        j,
                        "map"@,
                        seq![
                            ("input"@, of[0].plan.formal()),
                            ("set"@, each_pair(Seq::empty())),
                            ("keep"@, each_name(keep)),
                        ],
                    );
                lemma_projects(j, of[0].plan.formal(), Seq::empty(), keep, p);
                let input = *p->Map_input;
                assert(gives_so(q, all[0], w, input, at.part(0)));
                lemma_shared_alone_here(q, all, w, p, at);
            } else {
                assert(gives_so(q, all[0], w, p, at));
                lemma_alone_here(q, all, w, p, at);
            }
        }
    } else {
        let parts = plans_of(of);
        let below = choose|below: formal::Json| #[trigger]
            puts_texts(names, below, known(r.columns@), j) && is_union_of(
                below,
                of,
                inner,
                known(r.columns@),
            );
        assert forall|w: World, p: means_as::Plan, at: Scope|
            says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
            q,
            u,
            w,
            p,
            at,
        ) by {
            if kept.len() == 0 {
                lemma_below_gives(q, all, of, below, named, w, p, at, inner, tags);
                if let Ok(rows) = table(w, p, at) {
                    assert(set_in(kept, bare_rows(rows)) =~= bare_rows(rows)) by {
                        assert forall|i: int| 0 <= i < rows.len() implies as_kql_has(
                            kept,
                            #[trigger] bare_rows(rows)[i],
                        ) == bare_rows(rows)[i] by {
                            assert(set_of(kept, bare_rows(rows)[i]) =~= Seq::empty());
                            assert(as_kql_has(kept, bare_rows(rows)[i]) == over(
                                bare_rows(rows)[i],
                                set_of(kept, bare_rows(rows)[i]),
                            ));
                        }
                    }
                }
            } else {
                let set = choose|set: Seq<(String, Term)>| #[trigger]
                    sets_kept(set, kept) && is_node(
                        j,
                        "map"@,
                        seq![("input"@, below), ("set"@, each_pair(set))],
                    );
                lemma_map_read(j, below, set, p);
                let input = *p->Map_input;
                lemma_below_gives(q, all, of, below, named, w, input, at.part(0), inner, tags);
                lemma_kept_over(w, p, at, set, kept);
            }
        }
    }
}

/// The `union` of some plans gives what the meaning allows once the texts are set.
proof fn lemma_parts_give(
    q: Asked,
    all: Seq<Tabled>,
    parts: Seq<Plan>,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        unites(q, all),
        tag_apart(all, tags),
        inner ==> tags is None && shares(all),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
        parts.len() == all.len(),
        forall|i: int|
            0 <= i < parts.len() ==> gives_leg(
                #[trigger] parts[i].formal(),
                named,
                q,
                all[i],
                tag_of(tags, i),
            ),
        is_node(j, "union"@, seq![("inputs"@, each_plan(parts))]),
        says_plan(j, p),
        runs(q, w, named),
        bare(at),
    ensures
        ({
            let u = unioned(q, all, inner, tags);
            let known = known_of(all, inner, tags);
            let kept = texts_among(q.names, known, known.len());
            match table(w, p, at) {
                Err(stop) => (u.may)(Err(stop)),
                Ok(rows) => (u.may)(Ok(set_in(kept, shown(inner, known, bare_rows(rows)))))
                    && all_fit(q, u, set_in(kept, shown(inner, known, bare_rows(rows)))),
            }
        }),
{
    let known = known_of(all, inner, tags);
    let kept = texts_among(q.names, known, known.len());
    lemma_union_read(j, parts, p);
    let inputs = p->Union_inputs;
    assert forall|i: int| 0 <= i < inputs.len() implies leg_gives(
        q,
        all[i],
        tag_of(tags, i),
        w,
        #[trigger] inputs[i],
        input_at(at, i as nat),
    ) by {
        assert(says_plan(parts[i].formal(), inputs[i]));
        reveal(gives_leg);
    }
    let f = match table(w, p, at) {
        Err(stop) => Err::<Seq<Record>, Stop>(stop),
        Ok(rows) => Ok(set_in(kept, shown(inner, known, bare_rows(rows)))),
    };
    lemma_together_here(q, all, w, p, at, f, inner, tags);
}

/// So does what stands below the texts: that `union`, or with `kind=inner` the columns kept of
/// it.
proof fn lemma_below_gives(
    q: Asked,
    all: Seq<Tabled>,
    of: Seq<Table>,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        unites(q, all),
        tag_apart(all, tags),
        inner ==> tags is None && shares(all),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
        of.len() == all.len(),
        forall|i: int|
            0 <= i < of.len() ==> gives_leg(
                #[trigger] plans_of(of)[i].formal(),
                named,
                q,
                all[i],
                tag_of(tags, i),
            ),
        is_union_of(j, of, inner, known_of(all, inner, tags)),
        says_plan(j, p),
        runs(q, w, named),
        bare(at),
    ensures
        ({
            let u = unioned(q, all, inner, tags);
            let known = known_of(all, inner, tags);
            let kept = texts_among(q.names, known, known.len());
            match table(w, p, at) {
                Err(stop) => (u.may)(Err(stop)),
                Ok(rows) => (u.may)(Ok(set_in(kept, bare_rows(rows)))) && all_fit(
                    q,
                    u,
                    set_in(kept, bare_rows(rows)),
                ),
            }
        }),
{
    let parts = plans_of(of);
    let known = known_of(all, inner, tags);
    let under = choose|under: formal::Json| #[trigger]
        is_node(under, "union"@, seq![("inputs"@, each_plan(parts))]) && if inner {
            is_kept(under, known, j)
        } else {
            j == under
        };
    if inner {
        let keep = choose|keep: Seq<String>| #[trigger]
            reads_names(keep, known) && is_node(
                j,
                "map"@,
                seq![
                    ("input"@, under),
                    ("set"@, each_pair(Seq::empty())),
                    ("keep"@, each_name(keep)),
                ],
            );
        lemma_projects(j, under, Seq::empty(), keep, p);
        let input = *p->Map_input;
        lemma_parts_give(q, all, parts, under, named, w, input, at.part(0), inner, tags);
        lemma_kept_here(w, p, at);
        assert((p->Map_keep->0).names =~= names_of(known));
    } else {
        lemma_parts_give(q, all, parts, under, named, w, p, at, inner, tags);
    }
}

/// The columns kept of the only table's rows are what `kind=inner` allows of it.
proof fn lemma_shared_alone_here(q: Asked, all: Seq<Tabled>, w: World, p: means_as::Plan, at: Scope)
    requires
        unites(q, all),
        shares(all),
        all.len() == 1,
        merges(columns_in(all), 1, 0, union_columns(columns_in(all), false)),
        p matches means_as::Plan::Map { input, set, keep, drop } && gives_so(
            q,
            all[0],
            w,
            *input,
            at.part(0),
        ) && set.len() == 0 && (keep matches Some(named) && named.like.len() == 0 && named.names
            =~= names_of(union_columns(columns_in(all), true))) && drop.names.len() == 0
            && drop.like.len() == 0,
    ensures
        gives_so(q, unioned(q, all, true, None), w, p, at),
{
    let u = unioned(q, all, true, None);
    let known = union_columns(columns_in(all), true);
    let kept = texts_among(q.names, known, known.len());
    let names = names_of(known);
    lemma_unioned_is(q, all, true, None);
    lemma_shared_texts(q.names, known);
    lemma_kept_here(w, p, at);
    match table(w, *p->Map_input, at.part(0)) {
        Err(stop) => {
            let f = Err::<Seq<Record>, Stop>(stop);
            let fates = seq![f];
            assert(fates[0] == f);
            assert(union_gives(q.names, all, known, true, None, fates, Seq::empty(), f));
            lemma_in_turn(q, all, fates, Seq::empty(), f, true, None);
        },
        Ok(got) => {
            let had = bare_rows(got);
            let rows = kept_rows(names, had);
            let f = Ok::<Seq<Record>, Stop>(rows);
            let (fates, each) = (seq![Ok::<Seq<Record>, Stop>(had)], seq![rows]);
            lemma_one_table(rows);
            assert forall|j: int| 0 <= j < rows.len() implies fits_row(q, u, #[trigger] rows[j])
                && is_union_row(
                q.names,
                columns_in(all),
                all[0],
                known,
                true,
                None,
                had[j],
                rows[j],
            ) by {
                assert(fits_row(q, all[0], had[j]));
                assert(rows[j] == kept_of(had[j], names));
                lemma_alone_has(q, all, had[j]);
                lemma_shared_alone(had[j], names, kept);
                lemma_shared_row(had[j], names, kept);
                lemma_row_of(q.names, columns_in(all), all[0].columns, known, true, had[j], None);
                assert(is_named_row(all[0].stored, had[j], had[j]));
                assert forall|name: Text| #[trigger]
                    found(u.columns, name) == Some(Type::Str) && q.names.contains(
                        name,
                    ) implies as_map(rows[j]).contains_key(kept_as(u.stored, name)) && !(one(
                    as_map(rows[j])[kept_as(u.stored, name)],
                ) is Missing) by {
                    lemma_found_there(known, name);
                    let m = choose|m: int|
                        0 <= m < known.len() && #[trigger] known[m] == (name, Type::Str);
                    assert(sets_name(kept, name)) by {
                        lemma_texts_among(q.names, known, known.len());
                    }
                    let i = choose|i: int| 0 <= i < kept.len() && (#[trigger] kept[i]).name == name;
                    assert(names[m] == name);
                    assert(doubled(name) == name);
                    lemma_kept_has(had[j], names, name);
                }
            }
            assert(are_union_rows(q.names, all, known, true, None, fates[0], each[0], 0));
            assert(union_gives(q.names, all, known, true, None, fates, each, f));
            lemma_in_turn(q, all, fates, each, f, true, None);
        },
    }
}

/// A column that is kept is there as it was.
proof fn lemma_kept_has(row: Record, names: Seq<Text>, name: Text)
    requires
        names.contains(name),
    ensures
        as_map(kept_of(row, names)).contains_key(name) == as_map(row).contains_key(name),
        as_map(row).contains_key(name) ==> as_map(kept_of(row, names))[name] == as_map(row)[name],
{
    let gone = |c: Text| !names.contains(c);
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names.contains(c.0);
    assert(left =~= same);
    assert(kept_of(row, names) == less(row, gone));
    lemma_less_map(row, gone);
}

/// A row of the only table has every text that `kind=inner` keeps.
proof fn lemma_alone_has(q: Asked, all: Seq<Tabled>, row: Record)
    requires
        unites(q, all),
        shares(all),
        all.len() == 1,
        fits_row(q, all[0], row),
        merges(columns_in(all), 1, 0, union_columns(columns_in(all), false)),
    ensures
        ({
            let known = union_columns(columns_in(all), true);
            let kept = texts_among(q.names, known, known.len());
            forall|i: int|
                0 <= i < kept.len() ==> as_map(row).contains_key((#[trigger] kept[i]).name) && !(
                one(as_map(row)[kept[i].name]) is Missing)
        }),
{
    let known = union_columns(columns_in(all), true);
    let kept = texts_among(q.names, known, known.len());
    let wide = unioned(q, all, false, None);
    lemma_alone_fits(q, all, row);
    lemma_unioned_is(q, all, true, None);
    lemma_unioned_is(q, all, false, None);
    lemma_texts_among(q.names, known, known.len());
    let out = union_columns(columns_in(all), false);
    assert(wide.columns == out);
    lemma_found_all(out);
    assert forall|i: int| 0 <= i < kept.len() implies as_map(row).contains_key(
        (#[trigger] kept[i]).name,
    ) && !(one(as_map(row)[kept[i].name]) is Missing) by {
        let name = kept[i].name;
        assert(known.contains((name, Type::Str)));
        let m = choose|m: int| 0 <= m < known.len() && known[m] == (name, Type::Str);
        assert(out.contains(known[m]));
        assert(found(out, name) == Some(Type::Str));
        let k = choose|k: int| 0 <= k < out.len() && out[k] == (name, Type::Str);
        assert(doubled(out[k].0) == name);
        assert(kept_as(wide.stored, name) == name);
    }
}

// ------------------------------------------------------------------ the walk
/// A `union` of which nothing is claimed.
pub(in crate::kql) proof fn lemma_no_union(
    k: Kql,
    input: Option<Table>,
    after: Kql,
    r: Table,
    of: Union,
)
    requires
        of.tag matches Some(tag) && tag@.len() == 0,
    ensures
        walks_union(k, input, after, r, of),
{
}

/// One of which too much was made: the query is one box.
pub(in crate::kql) proof fn lemma_union_past(
    k: Kql,
    input: Option<Table>,
    mid: Kql,
    tables: Seq<Table>,
    after: Kql,
    r: Table,
    of: Union,
    n: nat,
)
    requires
        n <= of.legs@.len(),
        gathers(k, input, mid, tables, of.legs@, n),
        after.s == mid.s,
        after.given@ == mid.given@,
        after.work >= mid.work,
        after.work >= super::MOST_WORK,
    ensures
        walks_union(k, input, after, r, of),
{
    reveal(gathers);
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(k, input, q, first)
            && covers_union(q, first, of) implies after.s.large().len() >= k.s.large().len() && (
    after.s.large().len() == k.s.large().len() ==> moves_on(k, after)) by {
        assert(has_gathered(k, input, mid, tables, of.legs@, n, q, first));
    }
}

/// Whether the column of `withsource` is one that none of several tables has.
pub(in crate::kql) open spec fn is_one_more(of: Seq<Table>, tag: Option<String>) -> bool {
    match tag {
        Some(name) => of.len() > 1 && in_none(columns_seen(of), name@),
        None => true,
    }
}

/// Whether some column of a table has a name that a `union` gave it.
pub(in crate::kql) open spec fn has_renamed(of: Table) -> bool {
    exists|m: int, k: int|
        0 <= m < of.columns@.len() && 0 <= k < of.split@.len() && (#[trigger] of.split@[k]).0@ == (
        #[trigger] of.columns@[m]).0@
}

/// Whether the columns of some tables tell that their `union` is not covered.
pub(in crate::kql) open spec fn is_split(of: Seq<Table>, tag: Option<String>) -> bool {
    ||| !is_one_more(of, tag)
    ||| exists|i: int| 0 <= i < of.len() && has_renamed(#[trigger] of[i])
    ||| exists|name: Text| #[trigger] clashes(columns_seen(of), name)
}

/// The columns of the tables are those that the meaning has.
proof fn lemma_columns_seen(k: Kql, of: Seq<Table>, q: Asked, all: Seq<Tabled>)
    requires
        are_at_work(k, of, q, all),
    ensures
        columns_seen(of) == columns_in(all),
        all_bare(of),
        forall|i: int| 0 <= i < of.len() ==> typed_split((#[trigger] of[i]).split@),
        (exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).open) == exists|i: int|
            0 <= i < all.len() && (#[trigger] all[i]).open,
{
    assert forall|i: int| 0 <= i < of.len() implies columns_seen(of)[i] == columns_in(all)[i] && (
    #[trigger] of[i]).open == all[i].open && of[i].copies.keeps_none() && of[i].order@.len() == 0
        && typed_split(of[i].split@) by {
        assert(at_work(k, of[i], q, all[i]));
    }
    assert(columns_seen(of) =~= columns_in(all));
    if exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).open {
        let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).open;
        assert(of[i].open);
    }
}

/// Whether the tables of a `union` with `kind=inner` tell that it is not covered: it names
/// them, or one has columns that are not known.
pub(in crate::kql) open spec fn is_unshared(of: Seq<Table>, u: Union) -> bool {
    u.inner && (u.tag is Some || exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).open)
}

/// A `union` that the walk leaves unproved is not covered: one whose columns are not those
/// of one type each, or `kind=inner` with `withsource` or with a table that is not closed, and
/// none of it a name of several types that [`unites_typed`] takes.
pub(in crate::kql) proof fn lemma_union_split(
    k: Kql,
    input: Option<Table>,
    mid: Kql,
    tables: Seq<Table>,
    after: Kql,
    r: Table,
    of: Union,
)
    requires
        gathers(k, input, mid, tables, of.legs@, of.legs@.len()),
        is_split(tables, of.tag) || is_unshared(tables, of),
        of.tag is Some || of.inner || (exists|i: int|
            0 <= i < tables.len() && has_renamed(#[trigger] tables[i])) || unknown_clash(
            columns_seen(tables),
        ),
        after.s == mid.s,
        after.given@ == mid.given@,
        after.work >= mid.work,
    ensures
        walks_union(k, input, after, r, of),
{
    reveal(gathers);
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(k, input, q, first)
            && covers_union(q, first, of) implies after.s.large().len() >= k.s.large().len() && (
    after.s.large().len() == k.s.large().len() ==> moves_on(k, after) && after.work
        >= super::MOST_WORK) by {
        let all = tables_of(q, first, of.legs@, of.legs@.len());
        assert(has_gathered(k, input, mid, tables, of.legs@, of.legs@.len(), q, first));
        if mid.s.large().len() == k.s.large().len() && mid.work < super::MOST_WORK {
            lemma_columns_seen(mid, tables, q, all);
            assert forall|i: int| 0 <= i < tables.len() implies !has_renamed(
                #[trigger] tables[i],
            ) by {
                if has_renamed(tables[i]) {
                    let (m, n) = choose|m: int, n: int|
                        0 <= m < tables[i].columns@.len() && 0 <= n < tables[i].split@.len() && (
                        #[trigger] tables[i].split@[n]).0@ == (#[trigger] tables[i].columns@[m]).0@;
                    assert(typed_split(tables[i].split@));
                    assert(columns_seen(tables)[i] == columns_in(all)[i]);
                    assert(all[i].columns[m].0 == tables[i].columns@[m].0@);
                    assert(!is_typed(all[i].columns[m].0));
                }
            }
        }
    }
}

/// Where no column looks typed, the meaning gives each column of several types the plain name.
proof fn lemma_plain_free(of: Seq<Seq<(Text, Type)>>)
    requires
        forall|i: int, j: int|
            0 <= i < of.len() && 0 <= j < of[i].len() ==> !is_typed((#[trigger] of[i][j]).0),
    ensures
        forall|name: Text| #[trigger]
            clashes(of, name) ==> forall|ty: Type|
                union_name(of, name, ty) == #[trigger] plain_of(name, ty),
{
    assert forall|name: Text| #[trigger] clashes(of, name) implies forall|ty: Type|
        union_name(of, name, ty) == #[trigger] plain_of(name, ty) by {
        assert forall|ty: Type| union_name(of, name, ty) == #[trigger] plain_of(name, ty) by {
            let plain = plain_of(name, ty);
            assert(typed_as(name, ty, None) == plain);
            assert(looks_typed(plain, ty));
            assert(is_typed(plain));
            assert forall|i: int| 0 <= i < of.len() implies !has_column(
                #[trigger] of[i],
                plain,
            ) by {
                if has_column(of[i], plain) {
                    let j = choose|j: int| 0 <= j < of[i].len() && (#[trigger] of[i][j]).0 == plain;
                    assert(!is_typed(of[i][j].0));
                }
            }
            assert(in_none(of, plain));
            assert(with_number(plain, 0) == plain);
            assert(is_first_free(of, plain, plain));
            assert forall|free: Text| #[trigger] is_first_free(of, plain, free) implies free
                == plain by {
                let n = choose|n: nat| #[trigger]
                    with_number(plain, n) == free && in_none(of, free) && forall|k: nat|
                        k < n ==> !in_none(of, #[trigger] with_number(plain, k));
                if n > 0 {
                    assert(!in_none(of, with_number(plain, 0)));
                }
            }
        }
    }
}

/// Whether these are rows that the table of a leg may have, and a plan gives them reshaped.
pub(in crate::kql) open spec fn are_reshaped(
    q: Asked,
    t: Tabled,
    moved: Seq<(Text, Type)>,
    had: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    &&& (t.may)(Ok::<Seq<Record>, Stop>(had))
    &&& all_fit(q, t, had)
    &&& rows == had.map_values(|row: Record| reshaped(moved, row))
}

/// The plan of a leg gives such rows, or a stop that its table may have.
proof fn lemma_typed_leg(
    q: Asked,
    all: Seq<Tabled>,
    i: int,
    input: formal::Json,
    part: formal::Json,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        0 <= i < all.len(),
        all[i].beside is None,
        gives(input, named, q, all[i]),
        is_leg(input, columns_in(all), i, part),
        says_plan(part, p),
        runs(q, w, named),
        bare(at),
    ensures
        match table(w, p, at) {
            Err(stop) => (all[i].may)(Err::<Seq<Record>, Stop>(stop)),
            Ok(rows) => exists|had: Seq<Record>| #[trigger]
                are_reshaped(
                    q,
                    all[i],
                    columns_in(all)[i].filter(clashing(columns_in(all))),
                    had,
                    bare_rows(rows),
                ),
        },
{
    let moved = columns_in(all)[i].filter(clashing(columns_in(all)));
    lemma_leg_plain(input, named, q, all[i]);
    reveal(gives_leg);
    if moved.len() == 0 {
        assert(leg_gives(q, all[i], None, w, p, at));
        if let Ok(rows) = table(w, p, at) {
            let had = choose|had: Seq<Record>| #[trigger]
                are_tagged(q, all[i], None, had, bare_rows(rows));
            assert(bare_rows(rows) =~= had.map_values(|row: Record| reshaped(moved, row)));
            assert(are_reshaped(q, all[i], moved, had, bare_rows(rows)));
        }
    } else {
        let (set, gone) = choose|set: Seq<(String, Term)>, gone: Seq<String>|
            #![trigger each_pair(set), each_name(gone)]
            sets_moved(set, moved) && gone.map_values(|n: String| n@) == names_of(moved) && is_node(
                part,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(set)), ("drop"@, each_name(gone))],
            );
        lemma_retyped_here(w, p, at, part, input, set, gone, moved);
        let below = *p->Map_input;
        assert(leg_gives(q, all[i], None, w, below, at.part(0)));
        if let Ok(rows) = table(w, below, at.part(0)) {
            let had = choose|had: Seq<Record>| #[trigger]
                are_tagged(q, all[i], None, had, bare_rows(rows));
            assert(bare_rows(rows) =~= had);
            let got = table(w, p, at)->Ok_0;
            assert(bare_rows(got) =~= had.map_values(|row: Record| reshaped(moved, row)));
            assert(are_reshaped(q, all[i], moved, had, bare_rows(got)));
        }
    }
}

/// The `union` of the legs' plans gives what the meaning allows once the texts are set.
proof fn lemma_typed_parts(
    q: Asked,
    all: Seq<Tabled>,
    of: Seq<Table>,
    parts: Seq<Plan>,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        unites_typed(q, all),
        of.len() == all.len(),
        columns_seen(of) == columns_in(all),
        is_legs(j, of, parts),
        forall|i: int|
            0 <= i < of.len() ==> gives((#[trigger] of[i]).plan.formal(), named, q, all[i]),
        says_plan(j, p),
        runs(q, w, named),
        bare(at),
    ensures
        ({
            let u = unioned(q, all, false, None);
            let known = union_columns(columns_in(all), false);
            let kept = texts_among(q.names, known, known.len());
            match table(w, p, at) {
                Err(stop) => (u.may)(Err(stop)),
                Ok(rows) => (u.may)(Ok(set_in(kept, bare_rows(rows)))) && all_fit(
                    q,
                    u,
                    set_in(kept, bare_rows(rows)),
                ),
            }
        }),
{
    let u = unioned(q, all, false, None);
    let seen = columns_in(all);
    let known = union_columns(seen, false);
    let kept = texts_among(q.names, known, known.len());
    let may = union_rows(q.names, all, known, false, None);
    assert(u.columns == known && u.stored == Map::<Text, Text>::empty() && u.may == in_any_order(
        may,
    ));
    lemma_union_read(j, parts, p);
    let inputs = p->Union_inputs;
    assert forall|i: int| 0 <= i < all.len() implies match table(
        w,
        #[trigger] inputs[i],
        input_at(at, i as nat),
    ) {
        Err(stop) => (all[i].may)(Err::<Seq<Record>, Stop>(stop)),
        Ok(rows) => exists|had: Seq<Record>| #[trigger]
            are_reshaped(q, all[i], seen[i].filter(clashing(seen)), had, bare_rows(rows)),
    } by {
        assert(says_plan(parts[i].formal(), inputs[i]));
        assert(gives(of[i].plan.formal(), named, q, all[i]));
        lemma_typed_leg(
            q,
            all,
            i,
            of[i].plan.formal(),
            parts[i].formal(),
            named,
            w,
            inputs[i],
            input_at(at, i as nat),
        );
    }
    let hads = Seq::new(
        all.len(),
        |i: int|
            choose|had: Seq<Record>| #[trigger]
                are_reshaped(
                    q,
                    all[i],
                    seen[i].filter(clashing(seen)),
                    had,
                    bare_rows(table(w, inputs[i], input_at(at, i as nat))->Ok_0),
                ),
    );
    let fates = Seq::new(
        all.len(),
        |i: int|
            match table(w, inputs[i], input_at(at, i as nat)) {
                Ok(rows) => Ok::<Seq<Record>, Stop>(hads[i]),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            },
    );
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i].may)(fates[i]) by {
        let there = inputs[i];
    }
    lemma_plain_free(seen);
    lemma_texts_among(q.names, known, known.len());
    assert forall|k: int| 0 <= k < kept.len() implies (#[trigger] kept[k]).is_text && kept[k].of
        == kept[k].name && !kept[k].name.contains('.') by {
        assert(known.contains((kept[k].name, Type::Str)));
        let m = choose|m: int| 0 <= m < known.len() && known[m] == (kept[k].name, Type::Str);
        assert(!known[m].0.contains('.'));
    }
    lemma_union_told(w, p, at);
    let f = match table(w, p, at) {
        Err(stop) => Err::<Seq<Record>, Stop>(stop),
        Ok(rows) => Ok(set_in(kept, bare_rows(rows))),
    };
    match table(w, p, at) {
        Err(stop) => {
            let i = choose|i: int|
                0 <= i < inputs.len() && #[trigger] table(w, inputs[i], input_at(at, i as nat))
                    == Err::<Tuples, Stop>(stop);
            assert(fates[i] == Err::<Seq<Record>, Stop>(stop));
            assert(union_gives(q.names, all, known, false, None, fates, Seq::empty(), f));
            assert(may(f));
            assert(reorders(may, f, Seq::empty(), f));
        },
        Ok(got) => {
            let tabs = choose|tabs: Seq<Tuples>| #[trigger]
                tabs.flatten() == got && tabs.len() == inputs.len() && forall|i: int|
                    0 <= i < inputs.len() ==> #[trigger] table(w, inputs[i], input_at(at, i as nat))
                        == Ok::<Tuples, Stop>(tabs[i]);
            let each = set_in_each(kept, false, known, tabs);
            lemma_set_in_each(kept, false, known, tabs);
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] are_union_rows(
                q.names,
                all,
                known,
                false,
                None,
                fates[i],
                each[i],
                i,
            ) && all_fit(q, u, each[i]) by {
                assert(table(w, inputs[i], input_at(at, i as nat)) == Ok::<Tuples, Stop>(tabs[i]));
                let moved = seen[i].filter(clashing(seen));
                let (had, rows) = (hads[i], bare_rows(tabs[i]));
                assert(are_reshaped(q, all[i], moved, had, rows));
                assert(fates[i] == Ok::<Seq<Record>, Stop>(had));
                assert(seen[i] == all[i].columns);
                assert(all[i].stored == Map::<Text, Text>::empty());
                assert forall|n: int| 0 <= n < had.len() implies is_union_row(
                    q.names,
                    seen,
                    all[i],
                    known,
                    false,
                    None,
                    had[n],
                    #[trigger] each[i][n],
                ) && fits_row(q, u, each[i][n]) by {
                    assert(fits_row(q, all[i], had[n]));
                    assert(rows[n] == reshaped(moved, had[n]));
                    assert(each[i][n] == as_kql_has(kept, rows[n]));
                    lemma_retyped_row(seen, all[i].columns, had[n], kept);
                    lemma_texts_fit(q, u, rows[n]);
                    assert(is_named_row(all[i].stored, had[n], had[n]));
                }
            }
            assert forall|i: int| 0 <= i < each.len() implies all_fit(q, u, #[trigger] each[i]) by {
                assert(are_union_rows(q.names, all, known, false, None, fates[i], each[i], i));
            }
            lemma_each_fits(q, u, each);
            assert(union_gives(q.names, all, known, false, None, fates, each, f));
            assert(may(f));
            let out = f->Ok_0;
            let order = Seq::new(out.len(), |i: int| i);
            assert(opentide_semantics::env::is_order(order, out.len()));
            assert(in_order_of(out, order) =~= out);
            assert(reorders(may, f, order, f));
        },
    }
}

/// The plan of such tables gives what the `union` allows.
proof fn lemma_typed_together(
    q: Asked,
    names: BTreeSet<String>,
    all: Seq<Tabled>,
    of: Seq<Table>,
    r: Table,
    named: Seq<(Text, formal::Json)>,
)
    requires
        unites_typed(q, all),
        q.names == names_of_query(names),
        of.len() == all.len(),
        columns_seen(of) == columns_in(all),
        all_bare(of),
        is_retyped(names, of, r),
        known(r.columns@) == union_columns(columns_in(all), false),
        forall|i: int|
            0 <= i < of.len() ==> gives((#[trigger] of[i]).plan.formal(), named, q, all[i]),
    ensures
        gives(r.plan.formal(), named, q, unioned(q, all, false, None)),
{
    let u = unioned(q, all, false, None);
    let known = union_columns(columns_in(all), false);
    let kept = texts_among(q.names, known, known.len());
    let j = r.plan.formal();
    let (below, parts) = choose|below: formal::Json, parts: Seq<Plan>|
        #![trigger puts_texts(names, below, known, j), is_legs(below, of, parts)]
        puts_texts(names, below, known, j) && is_legs(below, of, parts);
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        if kept.len() == 0 {
            lemma_typed_parts(q, all, of, parts, below, named, w, p, at);
            if let Ok(rows) = table(w, p, at) {
                assert(set_in(kept, bare_rows(rows)) =~= bare_rows(rows)) by {
                    assert forall|i: int| 0 <= i < rows.len() implies as_kql_has(
                        kept,
                        #[trigger] bare_rows(rows)[i],
                    ) == bare_rows(rows)[i] by {
                        assert(set_of(kept, bare_rows(rows)[i]) =~= Seq::empty());
                        assert(as_kql_has(kept, bare_rows(rows)[i]) == over(
                            bare_rows(rows)[i],
                            set_of(kept, bare_rows(rows)[i]),
                        ));
                    }
                }
            }
        } else {
            let set = choose|set: Seq<(String, Term)>| #[trigger]
                sets_kept(set, kept) && is_node(
                    j,
                    "map"@,
                    seq![("input"@, below), ("set"@, each_pair(set))],
                );
            lemma_map_read(j, below, set, p);
            let input = *p->Map_input;
            lemma_typed_parts(q, all, of, parts, below, named, w, input, at.part(0));
            lemma_kept_over(w, p, at, set, kept);
        }
    }
}

/// The plan of a `union` whose tables give a name two types is the `union`.
pub(in crate::kql) proof fn lemma_typed_union(
    k: Kql,
    input: Option<Table>,
    mid: Kql,
    tables: Seq<Table>,
    after: Kql,
    r: Table,
    of: Union,
)
    requires
        gathers(k, input, mid, tables, of.legs@, of.legs@.len()),
        mid.work < super::MOST_WORK,
        after.s == mid.s,
        after.work >= mid.work,
        of.tag is None,
        !of.inner,
        is_split(tables, of.tag),
        forall|i: int| 0 <= i < tables.len() ==> !has_renamed(#[trigger] tables[i]),
        untaken(named_types(columns_seen(tables))) && closed(
            names_of_query(*mid.names),
            named_types(columns_seen(tables)),
        ) ==> after == (Kql { work: after.work, ..mid }) && is_retyped(*mid.names, tables, r),
    ensures
        walks_union(k, input, after, r, of),
{
    reveal(gathers);
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(k, input, q, first)
            && covers_union(q, first, of) && after.s.large().len()
            == k.s.large().len() implies moves_on(k, after) && works(
        after,
        r,
        q,
        united(q, first, of),
    ) && (had_room(k, after) && begins_well(k, input, q, first) ==> stands(
        after,
        r,
        q,
        united(q, first, of),
    )) by {
        let all = tables_of(q, first, of.legs@, of.legs@.len());
        assert(has_gathered(k, input, mid, tables, of.legs@, of.legs@.len(), q, first));
        lemma_columns_seen(mid, tables, q, all);
        let seen = columns_in(all);
        let i = choose|name: Text| #[trigger] clashes(columns_seen(tables), name);
        assert(clashes(seen, i));
        assert(unites_typed(q, all));
        assert forall|i: int, j: int|
            0 <= i < seen.len() && 0 <= j < seen[i].len() implies !is_typed(
            (#[trigger] seen[i][j]).0,
        ) by {
            assert(seen[i] == all[i].columns);
            assert(!is_typed(all[i].columns[j].0));
        }
        lemma_all_free(seen);
        lemma_closed(q.names, seen);
        lemma_flat_columns(seen);
        lemma_knows_on(mid, after, q);
        assert(at_work(after, r, q, united(q, first, of)));
        if begins_well(k, input, q, first) {
            assert forall|i: int| 0 <= i < tables.len() implies gives(
                (#[trigger] tables[i]).plan.formal(),
                after.s.named(),
                q,
                all[i],
            ) by {
                assert(stands(mid, tables[i], q, all[i]));
            }
            lemma_typed_together(q, *after.names, all, tables, r, after.s.named());
        }
    }
}

/// Tables with their names are as bare, and as open, as they were.
proof fn lemma_put_bare(of: Seq<Table>, put: Seq<Table>, tags: Option<(Text, Seq<Text>)>)
    requires
        all_bare(of),
        all_tagged(of, put, tags),
    ensures
        all_bare(put),
        (exists|i: int| 0 <= i < put.len() && (#[trigger] put[i]).open) == exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).open,
{
    assert forall|i: int| 0 <= i < put.len() implies (#[trigger] put[i]).copies.keeps_none()
        && put[i].order@.len() == 0 && put[i].open == of[i].open by {
        assert(of[i].copies.keeps_none());
    }
    if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).open {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).open;
        assert(put[i].open);
    }
}

/// The tables together are the `union`.
pub(in crate::kql) proof fn lemma_united(
    k: Kql,
    input: Option<Table>,
    mid: Kql,
    tables: Seq<Table>,
    put: Seq<Table>,
    columns: Seq<(Text, Type)>,
    after: Kql,
    r: Table,
    of: Union,
)
    requires
        gathers(k, input, mid, tables, of.legs@, of.legs@.len()),
        after == (Kql { work: after.work, ..mid }),
        after.work >= mid.work,
        merges(columns_seen(tables), tables.len(), 0, columns),
        is_one_more(tables, of.tag),
        of.inner ==> of.tag is None && forall|i: int|
            0 <= i < tables.len() ==> !(#[trigger] tables[i]).open,
        known(r.columns@) == match of.tag {
            Some(name) => seq![(name@, Type::Str)] + columns,
            None => if of.inner {
                columns.filter(held(columns_seen(tables)))
            } else {
                columns
            },
        },
        (of.tag is Some ==> names_legs(of.legs@)) ==> all_tagged(
            tables,
            put,
            tags_of(input is Some, of),
        ),
        is_together(*after.names, put, of.inner, r),
    ensures
        walks_union(k, input, after, r, of),
{
    reveal(gathers);
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(k, input, q, first)
            && covers_union(q, first, of) && after.s.large().len()
            == k.s.large().len() implies works(after, r, q, united(q, first, of)) && (had_room(
        k,
        after,
    ) && begins_well(k, input, q, first) ==> stands(after, r, q, united(q, first, of))) by {
        let all = tables_of(q, first, of.legs@, of.legs@.len());
        assert(has_gathered(k, input, mid, tables, of.legs@, of.legs@.len(), q, first));
        if after.work < super::MOST_WORK {
            lemma_columns_seen(mid, tables, q, all);
            lemma_merged(columns_in(all), columns);
            let tags = tags_of(first is Some, of);
            if let Some((name, _)) = tags {
                lemma_tag_free(columns_in(all), columns, name);
                lemma_tag_first(columns, name);
            }
            if of.inner {
                lemma_shared_filter(columns_in(all), columns);
            }
            lemma_unioned_is(q, all, of.inner, tags);
            lemma_put_bare(tables, put, tags);
            lemma_knows_on(mid, after, q);
            assert(at_work(after, r, q, united(q, first, of)));
            if begins_well(k, input, q, first) {
                assert forall|i: int| 0 <= i < put.len() implies gives_leg(
                    (#[trigger] put[i]).plan.formal(),
                    after.s.named(),
                    q,
                    all[i],
                    tag_of(tags, i),
                ) by {
                    assert(stands(mid, tables[i], q, all[i]));
                    assert(at_work(mid, tables[i], q, all[i]));
                    match tags {
                        Some((name, names)) => {
                            lemma_leg_tagged(
                                put[i].plan.formal(),
                                tables[i].plan.formal(),
                                after.s.named(),
                                q,
                                all[i],
                                name,
                                names[i],
                            );
                        },
                        None => {
                            lemma_leg_plain(put[i].plan.formal(), after.s.named(), q, all[i]);
                        },
                    }
                }
                assert(stands(mid, tables[0], q, all[0]));
                lemma_together(q, *after.names, all, put, r, after.s.named(), of.inner, tags);
            }
        }
    }
    assert forall|q: Asked, w: World, first: Option<Tabled>|
        #![trigger sees(q, w), begins_at(k, input, q, first)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && begins_at(k, input, q, first)
            && covers_union(q, first, of) implies after.s.large().len() >= k.s.large().len() && (
    after.s.large().len() == k.s.large().len() ==> moves_on(k, after)) by {
        assert(has_gathered(k, input, mid, tables, of.legs@, of.legs@.len(), q, first));
    }
}

// ------------------------------------------------------------------ in its place
/// The legs of a stage are the tables that the walk has.
proof fn lemma_legs(q: Asked, start: Tabled, s: Stage, n: nat)
    requires
        s.is matches Does::Union(u) && n <= u.legs@.len() && start.given == q.given && forall|
            i: int,
        |
            0 <= i < u.legs@.len() ==> source(outside(q), (#[trigger] u.legs@[i]).of).given
                == q.given,
    ensures
        s.is matches Does::Union(u) && legs(q, s, start, n) =~= Seq::new(
            n,
            |i: int| source(outside(q), u.legs@[i].of),
        ),
    decreases n,
{
    if n > 0 {
        lemma_legs(q, start, s, (n - 1) as nat);
        if let Does::Union(u) = s.is {
            let done = legs(q, s, start, (n - 1) as nat);
            if n > 1 {
                assert(done.last() == source(outside(q), u.legs@[n - 2].of));
            }
            assert(Asked { given: q.given, ..after(q, start) } == outside(q));
        }
    }
}

/// So are those of a `union` that a pipeline begins with.
proof fn lemma_source_legs(q: Asked, s: Source, n: nat)
    requires
        s.is matches Primary::Union(u) && n <= u.legs@.len() && forall|i: int|
            0 <= i < u.legs@.len() ==> source(q, (#[trigger] u.legs@[i]).of).given == q.given,
    ensures
        s.is matches Primary::Union(u) && source_legs(q, s, n) =~= Seq::new(
            n,
            |i: int| source(q, u.legs@[i].of),
        ),
    decreases n,
{
    if n > 0 {
        lemma_source_legs(q, s, (n - 1) as nat);
        if let Primary::Union(u) = s.is {
            let done = source_legs(q, s, (n - 1) as nat);
            if n > 1 {
                assert(done.last() == source(q, u.legs@[n - 2].of));
            }
            assert(Asked { given: q.given, ..q } == q);
        }
    }
}

/// The shapes of the legs of a stage have the columns of its tables.
proof fn lemma_shape_legs(q: Asked, start: Tabled, s: Stage, n: nat)
    requires
        s.is matches Does::Union(u) && n <= u.legs@.len() && start.given == q.given && forall|
            i: int,
        |
            0 <= i < u.legs@.len() ==> source(outside(q), (#[trigger] u.legs@[i]).of).given
                == q.given && same_columns(
                shape_source(outside(q), u.legs@[i].of),
                source(outside(q), u.legs@[i].of),
            ),
    ensures
        s.is matches Does::Union(u) && shape_legs(q, s, start, n) =~= Seq::new(
            n,
            |i: int| shape_source(outside(q), u.legs@[i].of),
        ),
    decreases n,
{
    if n > 0 {
        lemma_shape_legs(q, start, s, (n - 1) as nat);
        if let Does::Union(u) = s.is {
            let done = shape_legs(q, s, start, (n - 1) as nat);
            if n > 1 {
                assert(done.last() == shape_source(outside(q), u.legs@[n - 2].of));
            }
            assert(Asked { given: q.given, ..after(q, start) } == outside(q));
        }
    }
}

/// So have those of a `union` that a pipeline begins with.
proof fn lemma_shape_source_legs(q: Asked, s: Source, n: nat)
    requires
        s.is matches Primary::Union(u) && n <= u.legs@.len() && forall|i: int|
            0 <= i < u.legs@.len() ==> source(q, (#[trigger] u.legs@[i]).of).given == q.given
                && same_columns(shape_source(q, u.legs@[i].of), source(q, u.legs@[i].of)),
    ensures
        s.is matches Primary::Union(u) && shape_source_legs(q, s, n) =~= Seq::new(
            n,
            |i: int| shape_source(q, u.legs@[i].of),
        ),
    decreases n,
{
    if n > 0 {
        lemma_shape_source_legs(q, s, (n - 1) as nat);
        if let Primary::Union(u) = s.is {
            let done = shape_source_legs(q, s, (n - 1) as nat);
            if n > 1 {
                assert(done.last() == shape_source(q, u.legs@[n - 2].of));
            }
            assert(Asked { given: q.given, ..q } == q);
        }
    }
}

/// Tables of the same columns have a `union` of the same columns.
proof fn lemma_union_alike(
    q: Asked,
    a: Seq<Tabled>,
    b: Seq<Tabled>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> same_columns(#[trigger] a[i], b[i]),
    ensures
        same_columns(unioned(q, a, inner, tags), unioned(q, b, inner, tags)),
{
    assert forall|i: int|
        #![trigger columns_in(a)[i]]
        #![trigger columns_in(b)[i]]
        0 <= i < a.len() implies columns_in(a)[i] == columns_in(b)[i] && a[i].open == b[i].open by {
        assert(same_columns(a[i], b[i]));
    }
    assert(columns_in(a) =~= columns_in(b));
    if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]).open {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).open;
        assert(b[i].open);
    }
    if exists|i: int| 0 <= i < b.len() && (#[trigger] b[i]).open {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).open;
        assert(same_columns(a[i], b[i]));
        assert(a[i].open);
    }
    if a.len() > 0 {
        assert(same_columns(a[a.len() - 1], b[a.len() - 1]));
    }
}

/// Each table of a `union` that is covered has the names that were given before.
proof fn lemma_all_given(q: Asked, first: Option<Tabled>, u: Union)
    requires
        covers_union(q, first, u),
    ensures
        forall|i: int|
            0 <= i < u.legs@.len() ==> source(q, (#[trigger] u.legs@[i]).of).given == q.given,
{
    let all = tables_of(q, first, u.legs@, u.legs@.len());
    let before: int = if first is Some {
        1
    } else {
        0
    };
    assert forall|i: int| 0 <= i < u.legs@.len() implies source(q, (#[trigger] u.legs@[i]).of).given
        == q.given by {
        assert(all[before + i] == source(q, u.legs@[i].of));
    }
}

/// What a stage makes of a table is what the walk of its `union` makes, with the columns of its
/// shape.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_union_step(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is matches Does::Union(u) && covers_stage(q, before, s) && forall|k: int|
            0 <= k < u.legs@.len() ==> same_columns(
                shape_source(outside(q), (#[trigger] u.legs@[k]).of),
                source(outside(q), u.legs@[k].of),
            ),
        same_columns(was, before),
    ensures
        same_columns(shape_step(q, was, s), after_stage(q, before, s)),
        s.is matches Does::Union(u) && after_stage(q, before, s) == united(
            outside(q),
            Some(before),
            u,
        ),
{
    if let Does::Union(u) = s.is {
        let (o, n, tags) = (outside(q), u.legs@.len(), tags_of(true, u));
        assert(outside(o) == o);
        lemma_all_given(o, Some(before), u);
        lemma_legs(q, before, s, n);
        lemma_shape_legs(q, before, s, n);
        lemma_shape_legs(q, was, s, n);
        let all = tables_of(o, Some(before), u.legs@, n);
        let here = seq![before] + legs(q, s, before, n);
        assert(here =~= all);
        let shapes = seq![before] + shape_legs(q, s, before, n);
        let others = seq![was] + shape_legs(q, s, was, n);
        assert forall|i: int| 0 <= i < all.len() implies same_columns(#[trigger] shapes[i], all[i])
            && same_columns(others[i], all[i]) by {
            if i > 0 {
                assert(u.legs@[i - 1] == u.legs@[i - 1]);
            }
        }
        lemma_union_alike(q, shapes, all, u.inner, tags);
        lemma_union_alike(q, others, all, u.inner, tags);
        assert(step(q, before, s) == unioned(q, all, u.inner, tags));
        assert(shape_step(q, before, s) == unioned(q, shapes, u.inner, tags));
        assert(shape_step(q, was, s) == unioned(q, others, u.inner, tags));
        assert(unioned(q, all, u.inner, tags) == unioned(o, all, u.inner, tags));
    }
}

/// The same of one that a pipeline begins with.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_union_begins(q: Asked, s: Source)
    requires
        s.is matches Primary::Union(u) && covers_source(q, s) && forall|k: int|
            0 <= k < u.legs@.len() ==> same_columns(
                shape_source(q, (#[trigger] u.legs@[k]).of),
                source(q, u.legs@[k].of),
            ),
    ensures
        same_columns(shape_source(q, s), source(q, s)),
        s.is matches Primary::Union(u) && source(q, s) == united(q, None, u),
{
    if let Primary::Union(u) = s.is {
        let (n, tags) = (u.legs@.len(), tags_of(false, u));
        lemma_all_given(q, None, u);
        lemma_source_legs(q, s, n);
        lemma_shape_source_legs(q, s, n);
        let all = tables_of(q, None, u.legs@, n);
        assert(source_legs(q, s, n) =~= all);
        let shapes = shape_source_legs(q, s, n);
        assert forall|i: int| 0 <= i < all.len() implies same_columns(
            #[trigger] shapes[i],
            all[i],
        ) by {
            assert(u.legs@[i] == u.legs@[i]);
        }
        lemma_union_alike(q, shapes, all, u.inner, tags);
    }
}

/// `union` as a stage.
pub(in crate::kql) proof fn lemma_union_stage(k: Kql, from: Table, after: Kql, to: Table, of: Stage)
    requires
        of.is matches Does::Union(u) && walks_union(k, Some(from), after, to, u),
    ensures
        walks_stage(k, from, after, to, of),
{
    if let Does::Union(u) = of.is {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) implies carries(
            k,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, of),
        ) by {
            let o = outside(q);
            lemma_leg_shapes(o, u);
            lemma_union_step(q, t, t, of);
            let r = united(o, Some(t), u);
            lemma_knows_outside(k, q);
            assert(sees(o, w));
            assert(at_work(k, from, o, t));
            assert(begins_at(k, Some(from), o, Some(t)));
            lemma_knows_outside(after, q);
            lemma_gives_outside(from.plan.formal(), k.s.named(), q, t, t);
            lemma_gives_outside(to.plan.formal(), after.s.named(), q, r, r);
        }
    }
}

/// What the lowering knows of what is asked it knows of it outside of every row.
pub(in crate::kql) proof fn lemma_knows_outside(k: Kql, q: Asked)
    ensures
        knows(k, outside(q)) == knows(k, q),
{
    let o = outside(q);
    lemma_remembers_alike(k.s.named(), k.made@, q, outside(q));
    if knows(k, o) {
        assert forall|name: Text| #[trigger]
            (q.catalog)(name) == super::sourced::catalog_says(*k.catalog, name) by {
            assert((o.catalog)(name) == super::sourced::catalog_says(*k.catalog, name));
        }
    }
    if knows(k, q) {
        assert forall|name: Text| #[trigger]
            (o.catalog)(name) == super::sourced::catalog_says(*k.catalog, name) by {
            assert((q.catalog)(name) == super::sourced::catalog_says(*k.catalog, name));
        }
    }
}

/// `union` as what a pipeline begins with.
pub(in crate::kql) proof fn lemma_union_source(k: Kql, after: Kql, r: Table, of: Source)
    requires
        of.is matches Primary::Union(u) && walks_union(k, None, after, r, u),
    ensures
        walks_source(k, after, r, of),
{
    if let Primary::Union(u) = of.is {
        assert forall|q: Asked, w: World|
            #![trigger knows(k, q), sees(q, w)]
            knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(
                q,
                of,
            ) implies makes(k, after, r, q, source(q, of)) by {
            lemma_leg_shapes(q, u);
            lemma_union_begins(q, of);
            assert(begins_at(k, None, q, None));
        }
    }
}

/// What a `union` is covered by, each said of its tables.
#[verifier::spinoff_prover]
proof fn lemma_covers_union(o: Asked, t: Tabled, u: Union, all: Seq<Tabled>)
    requires
        u.legs@.len() == 1,
        tables_of(o, Some(t), u.legs@, 1) == all,
        u.inner ==> u.tag is None && shares(all),
        u.tag is Some ==> names_legs(u.legs@),
        tag_apart(all, tags_of(true, u)),
        unites(o, all),
        covers_source(o, u.legs@[0].of),
    ensures
        covers_union(o, Some(t), u),
{
    hide(tables_of);
    hide(shares);
    hide(names_legs);
    hide(tag_apart);
    hide(tags_of);
    hide(unites);
    hide(unites_typed);
}

/// What a table of the workspace has, where it is covered.
proof fn lemma_workspace_has(o: Asked, name: Text)
    requires
        covers_workspace(o, name),
    ensures
        ({
            let one = super::meaning::tables::workspace(o, name);
            one.stored == Map::<Text, Text>::empty() && one.given == o.given && one.beside is None
        }),
{
}

/// A table and one of the workspace by its name are the two of a `union`.
#[verifier::spinoff_prover]
proof fn lemma_of_the_workspace(o: Asked, t: Tabled, u: Union, name: Text)
    requires
        u.legs@.len() == 1,
        u.legs@[0].of.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name,
        covers_workspace(o, name),
        outside(o) == o,
    ensures
        tables_of(o, Some(t), u.legs@, 1) == seq![t, super::meaning::tables::workspace(o, name)],
        covers_source(o, u.legs@[0].of),
{
    hide(super::meaning::tables::workspace);
    hide(covers_workspace);
    assert(source(o, u.legs@[0].of) == super::meaning::tables::workspace(o, name));
    assert(tables_of(o, Some(t), u.legs@, 1) =~= seq![
        t,
        super::meaning::tables::workspace(o, name),
    ]);
}

/// The two tables of [`check_two_tables_are_covered`] are covered as a `union`.
#[verifier::spinoff_prover]
proof fn lemma_two_together(o: Asked, t: Tabled, u: Union, name: Text, all: Seq<Tabled>)
    requires
        outside(o) == o,
        !u.inner && u.legs@.len() == 1 && (u.tag matches Some(tag) ==> u.legs@[0].called is Some
            && tag@.len() > 0 && doubled(tag@) == tag@ && in_none(columns_in(all), tag@)) && (
        u.legs@[0].of.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name),
        covers_workspace(o, name),
        t.beside is None,
        t.given == o.given,
        t.stored == Map::<Text, Text>::empty(),
        all == seq![t, super::meaning::tables::workspace(o, name)],
        forall|i: int| 0 <= i < all.len() ==> all_declared(#[trigger] all[i]),
        forall|c: Text| !#[trigger] clashes(columns_in(all), c),
        plain_names(union_columns(columns_in(all), false)),
        forall|i: int, m: int|
            0 <= i < all.len() && 0 <= m < all[i].columns.len() ==> !is_typed(
                #[trigger] all[i].columns[m].0,
            ),
    ensures
        covers_union(o, Some(t), u),
{
    hide(covers_union);
    hide(covers_source);
    hide(covers_workspace);
    hide(columns_in);
    hide(union_columns);
    hide(clashes);
    hide(source);
    hide(super::meaning::tables::workspace);
    lemma_of_the_workspace(o, t, u, name);
    lemma_workspace_has(o, name);
    assert(all[0] == t && all[1] == super::meaning::tables::workspace(o, name));
    assert(unites(o, all));
    assert(tag_apart(all, tags_of(true, u)));
    lemma_covers_union(o, t, u, all);
}

/// Two tables of the workspace are covered together where no name of a column has two types,
/// also with a column of their names.
proof fn check_two_tables_are_covered(q: Asked, t: Tabled, s: Stage, name: Text, all: Seq<Tabled>)
    requires
        s.is matches Does::Union(u) && !u.inner && u.legs@.len() == 1 && (u.tag matches Some(tag)
            ==> u.legs@[0].called is Some && tag@.len() > 0 && doubled(tag@) == tag@ && in_none(
            columns_in(all),
            tag@,
        )) && (u.legs@[0].of.is matches Primary::Named(n) && n.stands is Nothing && n.text@
            == name),
        covers_workspace(outside(q), name),
        t.beside is None,
        t.given == q.given,
        t.stored == Map::<Text, Text>::empty(),
        all == seq![t, super::meaning::tables::workspace(outside(q), name)],
        forall|i: int| 0 <= i < all.len() ==> all_declared(#[trigger] all[i]),
        forall|c: Text| !#[trigger] clashes(columns_in(all), c),
        plain_names(union_columns(columns_in(all), false)),
        forall|i: int, m: int|
            0 <= i < all.len() && 0 <= m < all[i].columns.len() ==> !is_typed(
                #[trigger] all[i].columns[m].0,
            ),
    ensures
        covers_stage(q, t, s),
{
    hide(covers_stage);
    hide(covers_union);
    if let Does::Union(u) = s.is {
        assert(outside(outside(q)) == outside(q));
        lemma_two_together(outside(q), t, u, name, all);
        lemma_union_covered(q, t, s, u);
    }
}

/// Such a stage is covered where its tables are.
#[verifier::spinoff_prover]
proof fn lemma_union_covered(q: Asked, t: Tabled, s: Stage, u: Union)
    requires
        s.is matches Does::Union(of) && of == u,
        t.beside is None,
        t.given == q.given,
        covers_union(outside(q), Some(t), u),
    ensures
        covers_stage(q, t, s),
{
}

/// Those of [`check_two_tables_are_shared`] are.
#[verifier::spinoff_prover]
proof fn lemma_two_shared(o: Asked, t: Tabled, u: Union, name: Text, all: Seq<Tabled>)
    requires
        outside(o) == o,
        u.inner && u.tag is None && u.legs@.len() == 1 && (u.legs@[0].of.is matches Primary::Named(
            n,
        ) && n.stands is Nothing && n.text@ == name),
        covers_workspace(o, name),
        t.beside is None,
        t.given == o.given,
        t.stored == Map::<Text, Text>::empty(),
        all == seq![t, super::meaning::tables::workspace(o, name)],
        forall|i: int| 0 <= i < all.len() ==> all_declared(#[trigger] all[i]) && !all[i].open,
        union_columns(columns_in(all), true).len() > 0,
        forall|c: Text| !#[trigger] clashes(columns_in(all), c),
        plain_names(union_columns(columns_in(all), false)),
        forall|i: int, m: int|
            0 <= i < all.len() && 0 <= m < all[i].columns.len() ==> !is_typed(
                #[trigger] all[i].columns[m].0,
            ),
        forall|m: int|
            0 <= m < union_columns(columns_in(all), true).len() ==> !(#[trigger] union_columns(
                columns_in(all),
                true,
            )[m]).0.contains('.'),
    ensures
        covers_union(o, Some(t), u),
{
    hide(covers_union);
    hide(covers_source);
    hide(covers_workspace);
    hide(columns_in);
    hide(union_columns);
    hide(clashes);
    hide(source);
    hide(super::meaning::tables::workspace);
    lemma_of_the_workspace(o, t, u, name);
    lemma_workspace_has(o, name);
    assert(all[0] == t && all[1] == super::meaning::tables::workspace(o, name));
    assert(unites(o, all));
    assert(tag_apart(all, tags_of(true, u)));
    lemma_covers_union(o, t, u, all);
}

/// So are they with `kind=inner`, where no column that both have has a `.` in its name.
proof fn check_two_tables_are_shared(q: Asked, t: Tabled, s: Stage, name: Text, all: Seq<Tabled>)
    requires
        s.is matches Does::Union(u) && u.inner && u.tag is None && u.legs@.len() == 1 && (
        u.legs@[0].of.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name),
        covers_workspace(outside(q), name),
        t.beside is None,
        t.given == q.given,
        t.stored == Map::<Text, Text>::empty(),
        all == seq![t, super::meaning::tables::workspace(outside(q), name)],
        forall|i: int| 0 <= i < all.len() ==> all_declared(#[trigger] all[i]) && !all[i].open,
        union_columns(columns_in(all), true).len() > 0,
        forall|c: Text| !#[trigger] clashes(columns_in(all), c),
        plain_names(union_columns(columns_in(all), false)),
        forall|i: int, m: int|
            0 <= i < all.len() && 0 <= m < all[i].columns.len() ==> !is_typed(
                #[trigger] all[i].columns[m].0,
            ),
        forall|m: int|
            0 <= m < union_columns(columns_in(all), true).len() ==> !(#[trigger] union_columns(
                columns_in(all),
                true,
            )[m]).0.contains('.'),
    ensures
        covers_stage(q, t, s),
{
    hide(covers_stage);
    hide(covers_union);
    if let Does::Union(u) = s.is {
        assert(outside(outside(q)) == outside(q));
        lemma_two_shared(outside(q), t, u, name, all);
        lemma_union_covered(q, t, s, u);
    }
}

/// So are two tables that give one name two types, `a:long` and `a:string`: each becomes a
/// column of its type.
proof fn check_a_name_of_two_types_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    name: Text,
    all: Seq<Tabled>,
)
    requires
        s.is matches Does::Union(u) && !u.inner && u.tag is None && u.legs@.len() == 1 && (
        u.legs@[0].of.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name),
        covers_workspace(outside(q), name),
        t.beside is None,
        all == seq![t, super::meaning::tables::workspace(outside(q), name)],
        forall|i: int|
            0 <= i < all.len() ==> (#[trigger] all[i]).given == q.given && all[i].stored == Map::<
                Text,
                Text,
            >::empty() && all_declared(all[i]),
        all[0].columns == seq![("a"@, Type::Long)],
        all[1].columns == seq![("a"@, Type::Str)],
        forall|i: int| 0 <= i < all.len() ==> all_declared(#[trigger] all[i]),
        q.names.contains("a"@) ==> q.names.contains(plain_of("a"@, Type::Str)),
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("a");
    reveal_strlit("_");
    let of = columns_in(all);
    assert(of[0] == all[0].columns && of[1] == all[1].columns);
    assert(of[0][0] == ("a"@, Type::Long) && of[1][0] == ("a"@, Type::Str));
    assert(has_typed(of, "a"@, Type::Long) && has_typed(of, "a"@, Type::Str));
    assert(clashes(of, "a"@));
    assert(!is_typed("a"@)) by {
        if is_typed("a"@) {
            let ty = choose|ty: Type| #[trigger] looks_typed("a"@, ty);
            let (stem, number) = choose|stem: Text, number: Option<nat>|
                "a"@ == #[trigger] typed_as(stem, ty, number);
            assert(typed_as(stem, ty, number)[stem.len() as int] == '_');
        }
    }
    assert forall|i: int, m: int|
        0 <= i < all.len() && 0 <= m < all[i].columns.len() implies !is_typed(
        #[trigger] all[i].columns[m].0,
    ) by {
        assert(all[i].columns[m].0 == "a"@);
    }
    assert(!unknown_clash(of)) by {
        assert forall|c: Text| !has_typed(of, c, Type::Unknown) by {
            if has_typed(of, c, Type::Unknown) {
                let (i, m) = choose|i: int, m: int|
                    0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (
                        c,
                        Type::Unknown,
                    );
                assert(i == 0 || i == 1);
            }
        }
    }
    assert forall|c: Text|
        q.names.contains(c) && #[trigger] clashes(of, c) && has_typed(
            of,
            c,
            Type::Str,
        ) implies q.names.contains(plain_of(c, Type::Str)) by {
        let (i, m) = choose|i: int, m: int|
            0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (c, Type::Str);
        assert(i == 0 || i == 1);
    }
    // Its columns are `a_long` and `a_string`.
    lemma_all_free(of);
    lemma_typed_columns(of);
    reveal_strlit("long");
    reveal_strlit("string");
    reveal_with_fuel(more_names, 2);
    reveal_with_fuel(names_in, 3);
    reveal_with_fuel(more_types, 2);
    reveal_with_fuel(types_in, 3);
    reveal_with_fuel(flat, 2);
    assert(names_in(of, 2) =~= seq!["a"@]);
    assert(types_in(of, "a"@, 2) =~= seq![Type::Long, Type::Str]);
    let columns = union_columns(of, false);
    assert(columns =~= seq![
        (plain_of("a"@, Type::Long), Type::Long),
        (plain_of("a"@, Type::Str), Type::Str),
    ]);
    assert forall|m: int| 0 <= m < columns.len() implies doubled((#[trigger] columns[m]).0)
        == columns[m].0 && !columns[m].0.contains('.') by {
        let name = columns[m].0;
        assert(name =~= if m == 0 {
            seq!['a', '_', 'l', 'o', 'n', 'g']
        } else {
            seq!['a', '_', 's', 't', 'r', 'i', 'n', 'g']
        });
    }
    assert(unites_typed(q, all));
    if let Does::Union(u) = s.is {
        let o = outside(q);
        assert(tables_of(o, Some(t), u.legs@, 1) =~= all);
        assert(covers_source(o, u.legs@[0].of));
        assert(covers_union(o, Some(t), u));
    }
}

/// `kind=inner` of the columns `a` and `b`, and `b` and `c`, is `b`.
proof fn check_kind_inner_keeps_the_column_of_both() {
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("c");
    let a = ("a"@, Type::Long);
    let b = ("b"@, Type::Long);
    let c = ("c"@, Type::Long);
    let of = seq![seq![a, b], seq![b, c]];
    assert("a"@[0] != "b"@[0] && "a"@[0] != "c"@[0] && "b"@[0] != "c"@[0]);
    reveal_with_fuel(more_names, 3);
    reveal_with_fuel(names_in, 3);
    reveal_with_fuel(more_types, 3);
    reveal_with_fuel(types_in, 3);
    reveal_with_fuel(columns_until, 4);
    let first = more_names(Seq::empty(), of[0], 2);
    assert(first =~= seq!["a"@, "b"@]);
    assert(more_names(first, of[1], 1) =~= first) by {
        assert(first[1] == "b"@);
    }
    assert(names_in(of, 2) =~= seq!["a"@, "b"@, "c"@]);
    assert(!has_column(of[1], "a"@));
    assert(!has_column(of[0], "c"@));
    assert(has_column(of[0], "b"@) && has_column(of[1], "b"@)) by {
        assert(of[0][1] == b && of[1][0] == b);
    }
    assert(!clashes(of, "b"@));
    assert(has_typed(of, "b"@, Type::Long)) by {
        assert(of[0][1] == b);
    }
    lemma_only_type(of, "b"@, Type::Long);
    assert(columns_for(of, "b"@, true) =~= seq![b]);
    assert(union_columns(of, true) =~= seq![b]);
}

} // verus!

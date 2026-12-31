//! What the keys of `order_by` are over: what each field asked for is ordered by, and
//! one key more over a column that holds it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field, is_number, read};
#[cfg(verus_keep_ghost)]
use super::super::transform::By as Named;
#[cfg(verus_keep_ghost)]
use super::columns::lemma_reads;
#[cfg(verus_keep_ghost)]
use super::sort_nodes::*;
#[cfg(verus_keep_ghost)]
use super::sorts::{Key, column_says, key_says, lemma_column_worth, lemma_one_more, order_says};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, plain_column};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, one, value_at};
use vstd::prelude::*;

verus! {

// ---- The keys of `order_by`
/// Whether a field is ordered by the column that holds the time of the events.
pub(in crate::cql) open spec fn timed(cols: Layout, field: Text) -> bool {
    &&& field == "@timestamp"@
    &&& !cols.made.contains(column_of("@timestamp"@))
    &&& !cols.lists.contains(column_of("@timestamp"@))
    &&& !cols.no_time
}

/// Whether a key is ordered by that column: the last one, of a field read as a
/// number. The column is finer than the field, which is in milliseconds, so it may
/// not tie where a later key would decide.
pub(in crate::cql) open spec fn timed_key(cols: Layout, by: Named, last: bool) -> bool {
    last && by.number && timed(cols, by.field@)
}

/// What a key is ordered by: the time of the event, or what the field holds.
pub(in crate::cql) open spec fn source_of(cols: Layout, by: Named, last: bool) -> Says {
    if timed_key(cols, by, last) {
        |q: Asked| read(q, "$time"@)
    } else {
        |q: Asked| field(q, by.field@)
    }
}

/// What a key is ordered by is no list of one.
pub(in crate::cql) proof fn lemma_settled_next(
    names: Names,
    query: Text,
    cols: Layout,
    by: Named,
    last: bool,
    time: bool,
    kept: bool,
    column: Text,
    says: super::super::flow::Says,
)
    requires
        says == (if time || !kept {
            source_of(cols, by, last)
        } else {
            column_says(column)
        }),
    ensures
        super::sort_reads::settled_says(names, query, cols, says),
{
    if time || !kept {
        if timed_key(cols, by, last) {
            super::sort_reads::lemma_settled_column(names, query, cols, "$time"@, says);
        } else {
            super::sort_reads::lemma_settled_field(names, query, cols, by.field@, says);
        }
    } else {
        super::sort_reads::lemma_settled_column(names, query, cols, column, says);
    }
}

/// The column of the time is one of the module's own that reads what stands in it.
pub(in crate::cql) proof fn lemma_time_column()
    ensures
        plain_column("$time"@),
{
    reveal_strlit("$time");
}

/// What is true of the way and the source of one key that was asked for.
pub(in crate::cql) open spec fn key_of(
    cols: Layout,
    present: Set<Text>,
    by: Named,
    way: Way,
    source: Says,
    last: bool,
) -> bool {
    &&& way.0 == "$time"@ <==> timed_key(cols, by, last)
    &&& plain_column(way.0)
    &&& way.1 == by.descending
    &&& way.3 == (timed_key(cols, by, last) || present.contains(by.field@))
    &&& timed_key(cols, by, last) ==> way.2 is AsTheyAre
    &&& way.2 is AsTheyAre && !timed_key(cols, by, last) ==> by.number && forall|q: Asked|
        q.cols == cols ==> #[trigger] is_number(q, by.field@)
    &&& way.2 is Mixed ==> by.number
    &&& way.2 is Texts ==> !by.number
    &&& source == source_of(cols, by, last)
}

/// The same of all keys, one by one.
pub(in crate::cql) open spec fn keys_of(
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    ways: Seq<Way>,
    sources: Seq<Says>,
) -> bool {
    &&& ways.len() == by.len()
    &&& sources.len() == by.len()
    &&& forall|k: int|
        0 <= k < by.len() ==> key_of(
            cols,
            present,
            by[k],
            #[trigger] ways[k],
            sources[k],
            k == by.len() - 1,
        )
}

/// What holds of the columns of the keys made so far: those that are set, and that of
/// the time, hold what their key is ordered by.
pub(in crate::cql) open spec fn also_in(
    query: Text,
    cols: Layout,
    ways: Seq<Way>,
    sources: Seq<Says>,
    keeps: bool,
) -> spec_fn(Ground, Record) -> bool {
    |g: Ground, row: Record|
        forall|k: int|
            0 <= k < ways.len() && (keeps || (#[trigger] ways[k]).0 == "$time"@) ==> one(
                value_at(row, ways[k].0),
            ) == sources[k](asked(g, query, cols, row))
}

/// One more key of an order, over a column that holds what it is ordered by wherever
/// it is set.
pub(in crate::cql) proof fn lemma_next_key(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    more: Seq<Key>,
    ways: Seq<Way>,
    way: Way,
    back: bool,
    sources: Seq<Says>,
    says: Says,
    source: Says,
    keeps: bool,
)
    requires
        order_says(
            names,
            query,
            cols,
            of,
            ways,
            back,
            also_in(query, cols, ways, sources, keeps),
            sources,
        ),
        key_says(names, query, cols, more, way, back, says),
        says == source || (keeps && plain_column(way.0) && says == column_says(way.0)),
    ensures
        order_says(
            names,
            query,
            cols,
            of + more,
            ways.push(way),
            back,
            also_in(query, cols, ways.push(way), sources.push(source), keeps),
            sources.push(source),
        ),
{
    let was = also_in(query, cols, ways, sources, keeps);
    let is = also_in(query, cols, ways.push(way), sources.push(source), keeps);
    assert forall|g: Ground, row: Record| #[trigger] is(g, row) implies was(g, row) by {
        assert forall|k: int|
            0 <= k < ways.len() && (keeps || (#[trigger] ways[k]).0 == "$time"@) implies one(
            value_at(row, ways[k].0),
        ) == sources[k](asked(g, query, cols, row)) by {
            assert(ways.push(way)[k] == ways[k]);
            assert(sources.push(source)[k] == sources[k]);
        }
    }
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] is(g, row) implies says(asked(g, query, cols, row))
        == source(asked(g, query, cols, row)) by {
        if says != source {
            let n = ways.len() as int;
            assert(ways.push(way)[n] == way);
            assert(sources.push(source)[n] == source);
            lemma_reads(g, query, cols, row, way.0);
        }
    }
    lemma_one_more(names, query, cols, of, more, ways, way, back, was, is, sources, says, source);
}

/// An order says the same over rows of which more is known.
pub(in crate::cql) proof fn lemma_says_of_fewer(
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Key>,
    ways: Seq<Way>,
    back: bool,
    also: spec_fn(Ground, Record) -> bool,
    more: spec_fn(Ground, Record) -> bool,
    sources: Seq<Says>,
)
    requires
        order_says(names, query, cols, of, ways, back, also, sources),
        forall|g: Ground, row: Record|
            sound(g, query, cols, row) && #[trigger] more(g, row) ==> also(g, row),
    ensures
        order_says(names, query, cols, of, ways, back, more, sources),
{
}

// ---- What a term of a key has
/// The term of a field that is not ordered by the time has what the field holds.
pub(in crate::cql) proof fn lemma_reads_field(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    by: Named,
    last: bool,
)
    requires
        !timed_key(cols, by, last),
        worth_there(names, query, cols, term, |q: Asked| field(q, by.field@)),
    ensures
        worth_there(names, query, cols, term, source_of(cols, by, last)),
{
    assert(source_of(cols, by, last) =~= (|q: Asked| field(q, by.field@)));
}

/// The term of the column of the time has what a field ordered by it is ordered by.
pub(in crate::cql) proof fn lemma_reads_time(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    by: Named,
    last: bool,
)
    requires
        timed_key(cols, by, last),
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> x == means::Term::Field("$time"@, None),
    ensures
        worth_there(names, query, cols, term, source_of(cols, by, last)),
{
    lemma_column_worth(names, query, cols, term, "$time"@);
    let source = source_of(cols, by, last);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        term,
        here,
        source(asked(ground(w), query, cols, here.row)),
    ) by {
        let q = asked(ground(w), query, cols, here.row);
        assert(source(q) == column_says("$time"@)(q));
    }
}

/// Two terms that are written alike have the same.
pub(in crate::cql) proof fn lemma_written_alike(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    again: Term,
    says: Says,
)
    requires
        worth_there(names, query, cols, term, says),
        again.formal() == term.formal(),
    ensures
        worth_there(names, query, cols, again, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        again,
        here,
        says(asked(ground(w), query, cols, here.row)),
    ) by {
        assert(worth(w, term, here, says(asked(ground(w), query, cols, here.row))));
    }
}

} // verus!

//! The rows as `order_by` leaves them for a `keep`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::each;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_own_columns, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::layouts::{of_the_event, sets};
#[cfg(verus_keep_ghost)]
use super::maps::says_map;
#[cfg(verus_keep_ghost)]
use super::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::sort_keys::*;
#[cfg(verus_keep_ghost)]
use super::sort_nodes::*;
#[cfg(verus_keep_ghost)]
use super::sorts::{Key, order_says, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, in_columns};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, one, own, value_at};
use vstd::prelude::*;

verus! {

/// What is known of the rows once the columns of the keys are set: they have the
/// fields that every row has and, unless the order is lost, the columns of the keys
/// hold what each is ordered by.
pub(in crate::cql) open spec fn ready_also(
    query: Text,
    cols: Layout,
    present: Set<Text>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    lost: bool,
) -> spec_fn(Ground, Record) -> bool {
    |g: Ground, row: Record|
        all_there(present, row) && (!lost ==> in_columns(ways, row) == seen(
            sources,
            asked(g, query, cols, row),
        ))
}

/// The rows as `order_by` leaves them for a `keep`: they are those of `may` in any
/// order, and the keys read of them what they are ordered by.
pub(in crate::cql) open spec fn ready(
    j: formal::Json,
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    may: May,
    order: Seq<Key>,
    back: bool,
    ways: Seq<Way>,
    sources: Seq<Says>,
    lost: bool,
) -> bool {
    let also = ready_also(query, cols, present, ways, sources, lost);
    &&& flows(
        j,
        names,
        Shape { query, cols, by: any_order(), also },
        behind(shuffled(may), each_by(unchanged())),
    )
    &&& order_says(names, query, cols, order, ways, back, also, sources)
}

/// The `map` that sets the columns of the keys, or no node where none is set, leaves
/// the rows ready for a `keep`.
pub(in crate::cql) proof fn lemma_ready(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    present: Set<Text>,
    may: May,
    says: Seq<Says>,
    order: Seq<Key>,
    back: bool,
    ways: Seq<Way>,
    sources: Seq<Says>,
    keeps: bool,
    lost: bool,
)
    requires
        flows(input, names, s, may),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == all_there(present, row),
        of.len() == 0 ==> forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_plan(input, p),
        of.len() > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, None, Seq::empty()),
        says.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> own((#[trigger] of[k]).0@) && !of_the_event(of[k].0@),
        forall|k: int, m: int|
            0 <= k < of.len() && 0 <= m < of.len() && k != m ==> (#[trigger] of[k]).0@ != (
            #[trigger] of[m]).0@,
        forall|k: int|
            0 <= k < of.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of[k]).1,
                says[k],
            ),
        forall|k: int| 0 <= k < of.len() ==> steady(s.query, s.cols, #[trigger] says[k]),
        order_says(
            names,
            s.query,
            s.cols,
            order,
            ways,
            back,
            also_in(s.query, s.cols, ways, sources, keeps),
            sources,
        ),
        lost ==> !keeps,
        forall|k: int|
            0 <= k < ways.len() && !lost && !keeps ==> (#[trigger] ways[k]).0 == "$time"@,
        forall|k: int|
            0 <= k < ways.len() && (#[trigger] ways[k]).0 == "$time"@ ==> sources[k] == (|q: Asked|
                read(q, "$time"@)),
        forall|k: int|
            0 <= k < ways.len() && keeps && (#[trigger] ways[k]).0 != "$time"@ ==> exists|m: int|
                0 <= m < of.len() && (#[trigger] of[m]).0@ == ways[k].0 && says[m] == sources[k],
    ensures
        ready(j, names, s.query, s.cols, present, may, order, back, ways, sources, lost),
{
    let (query, cols) = (s.query, s.cols);
    let any = Shape { by: any_order(), ..s };
    let also = ready_also(query, cols, present, ways, sources, lost);
    let was = also_in(query, cols, ways, sources, keeps);
    let made = behind(shuffled(may), each_by(unchanged()));
    lemma_own_columns();
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] also(g, row) implies was(g, row) by {
        assert forall|k: int|
            0 <= k < ways.len() && (keeps || (#[trigger] ways[k]).0 == "$time"@) implies one(
            value_at(row, ways[k].0),
        ) == sources[k](asked(g, query, cols, row)) by {
            if lost {
                lemma_reads(g, query, cols, row, "$time"@);
                super::sort_terms::lemma_one_one(value_at(row, "$time"@));
            } else {
                assert(in_columns(ways, row)[k] == seen(sources, asked(g, query, cols, row))[k]);
            }
        }
    }
    lemma_says_of_fewer(names, query, cols, order, ways, back, was, also, sources);
    lemma_forget(input, names, s, may);
    let set = |g: Ground, row: Record|
        (s.also)(g, row) && forall|k: int|
            0 <= k < of.len() ==> one(value_at(row, (#[trigger] of[k]).0@)) == says[k](
                asked(g, query, cols, row),
            );
    assert forall|g: Ground, row: Record|
        sound(g, query, cols, row) && #[trigger] set(g, row) implies also(g, row) by {
        assert((s.also)(g, row));
        if !lost {
            let q = asked(g, query, cols, row);
            assert forall|k: int| 0 <= k < ways.len() implies #[trigger] in_columns(ways, row)[k]
                == seen(sources, q)[k] by {
                if ways[k].0 == "$time"@ {
                    lemma_reads(g, query, cols, row, "$time"@);
                } else {
                    assert(keeps);
                    let m = choose|m: int|
                        0 <= m < of.len() && (#[trigger] of[m]).0@ == ways[k].0 && says[m]
                            == sources[k];
                }
            }
            assert(in_columns(ways, row) =~= seen(sources, q));
        }
    }
    if of.len() == 0 {
        lemma_as_flows(j, input, names, any, shuffled(may));
        lemma_behind_unchanged(shuffled(may));
        assert forall|g: Ground, row: Record|
            sound(g, query, cols, row) && #[trigger] (any.also)(g, row) implies also(g, row) by {
            assert(set(g, row));
        }
        lemma_weaker(j, names, any, also, shuffled(may), made);
    } else {
        assert forall|g: Ground, row: Record, new: Record|
            #![trigger (any.also)(g, new), (any.also)(g, row)]
            sound(g, query, cols, row) && (any.also)(g, row) && same_columns(row, new) implies (
        any.also)(g, new) by {
            lemma_there_same(present, row, new);
        }
        lemma_own_map(j, input, of, names, any, set, shuffled(may), says);
        lemma_weaker(j, names, Shape { also: set, ..any }, also, made, made);
    }
}

/// A row has the fields that another has where they hold the same columns.
proof fn lemma_there_same(present: Set<Text>, row: Record, new: Record)
    requires
        same_columns(row, new),
        all_there(present, row),
    ensures
        all_there(present, new),
{
    assert forall|name: Text| #[trigger] present.contains(name) implies !(value_at(
        new,
        column_of(name),
    ) is Missing) by {
        super::columns::lemma_columns_apart(name, name);
        assert(value_at(new, column_of(name)) == value_at(row, column_of(name)));
    }
}

} // verus!

//! What a query with its exclusions gives, `(Q) AND NOT (E)`: the events that `Q` finds
//! and `E` does not describe.
//!
//! The compiled query is one chain of `AND`: the terms of `Q`, then the `NOT` of `E`. A
//! term may be asked by its place in the text, so both are read where they stand in it.
//!
//! Not of a query that looks in a context table: it finds nothing while the table is
//! empty.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_exabeam::Profile as Runs;
#[cfg(verus_keep_ghost)]
use opentide_exabeam::reading::{Link, Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, has_unjoined, holds, looks_in};
#[cfg(verus_keep_ghost)]
use super::place::declared;
#[cfg(verus_keep_ghost)]
use super::{asked_of, events_read, gives, gives_in, keeps};
#[cfg(verus_keep_ghost)]
use crate::exclusions::apart::{lemma_named_gives, lemma_without, without};
#[cfg(verus_keep_ghost)]
use crate::exclusions::related::same_rows;

verus! {

/// Whether a tree is that of `(Q) AND NOT (E)`: the terms of `Q`, then the `NOT` of `E`.
pub(super) open spec fn excludes(whole: Part, query: Seq<Link>, entries: Part) -> bool {
    &&& whole.says matches Says::And(of) && of@ == query.push(of@.last()) && (
    of@.last().part.says matches Says::Not(denied) && *denied == entries)
}

/// Whether the chain has no terms side by side that may be `AND` or `OR`.
pub(super) open spec fn joined_through(whole: Part) -> bool {
    whole.says matches Says::And(of) && !has_unjoined(of@)
}

/// Whether every term of `Q` holds, as the chain reads it.
pub(super) open spec fn found(q: Asked, query: Seq<Link>) -> bool {
    forall|i: int| 0 <= i < query.len() ==> holds(q, (#[trigger] query[i]).part, 1)
}

/// Whether `E` holds, as the `NOT` of the chain reads it.
pub(super) open spec fn described(q: Asked, entries: Part) -> bool {
    holds(q, entries, 3)
}

/// **An event meets `(Q) AND NOT (E)` just when it meets every term of `Q` and not `E`.**
proof fn theorem_excludes(q: Asked, whole: Part, query: Seq<Link>, entries: Part)
    requires
        excludes(whole, query, entries),
        joined_through(whole),
    ensures
        holds(q, whole, 0) == (found(q, query) && !described(q, entries)),
{
    let of = match whole.says {
        Says::And(of) => of@,
        _ => Seq::empty(),
    };
    let denial = of.last().part;
    assert(holds(q, denial, 1) == !described(q, entries));
    assert(of.len() == query.len() + 1);
    assert forall|i: int| 0 <= i < query.len() implies #[trigger] query[i] == of[i] by {}
    if holds(q, whole, 0) {
        assert(holds(q, of[of.len() - 1].part, 1));
        assert forall|i: int| 0 <= i < query.len() implies holds(
            q,
            (#[trigger] query[i]).part,
            1,
        ) by {
            assert(holds(q, of[i].part, 1));
        }
    }
    if found(q, query) && !described(q, entries) {
        assert forall|i: int| 0 <= i < of.len() implies holds(q, (#[trigger] of[i]).part, 1) by {
            if i < query.len() {
                assert(holds(q, query[i].part, 1));
            }
        }
    }
}

/// **Several exclusions describe an event just when one of them does**, each where it
/// stands in the compiled query.
proof fn theorem_any_describes(q: Asked, entries: Part)
    requires
        entries.says is Or,
    ensures
        entries.says matches Says::Or(parts) && (described(q, entries) <==> exists|i: int|
            0 <= i < parts@.len() && holds(q, #[trigger] parts@[i], 4)),
{
}

/// **The module of a query with its exclusions, each by its name, gives of the events that
/// `Q` finds and no exclusion describes what a run of its kind gives, and no others.**
///
/// A rule gives all of them, in their order; a search the first of them in an order that
/// nothing gives, no more than one returns. `m` is the module of the compiled query
/// `text`, one filter, and `n` the same with the exclusions named.
pub(super) proof fn theorem_excluded(
    m: Module,
    n: Module,
    text: Text,
    runs: Runs,
    place: ByteSpan,
    whole: Part,
    query: Seq<Link>,
    entries: Part,
)
    requires
        same_rows(m, n),
        m.plans.dom().contains("main"@),
        keeps(m.plans["main"@], text, runs, Some((&whole, place))),
        excludes(whole, query, entries),
        joined_through(whole),
        forall|name: Text| !#[trigger] looks_in(whole, name),
    ensures
        n.plans.dom().contains("main"@),
        forall|w: World, at: Scope|
            #![trigger table(w, n.plans["main"@], at)]
            admits(w.module, w.env) && declared(w.module.tokenizers) ==> {
                let left = without(
                    Ok(events_read(w)),
                    |row: Record| found(asked_of(w, text, row), query),
                    |row: Record| described(asked_of(w, text, row), entries),
                );
                &&& gives(w, n.plans["main"@], at, runs, left->Ok_0)
                &&& runs is Rule ==> table(w, n.plans["main"@], at) == left
            },
{
    let p = m.plans["main"@];
    let filter = Some((&whole, place));
    assert forall|w: World, at: Scope|
        #![trigger table(w, n.plans["main"@], at)]
        admits(w.module, w.env) && declared(w.module.tokenizers) implies {
        let left = without(
            Ok(events_read(w)),
            |row: Record| found(asked_of(w, text, row), query),
            |row: Record| described(asked_of(w, text, row), entries),
        );
        &&& gives(w, n.plans["main"@], at, runs, left->Ok_0)
        &&& runs is Rule ==> table(w, n.plans["main"@], at) == left
    } by {
        lemma_named_gives(m, n, "main"@, w, at);
        let whole_finds = |row: Record| super::finds(w, text, filter, row);
        let finds = |row: Record| found(asked_of(w, text, row), query);
        let describes = |row: Record| described(asked_of(w, text, row), entries);
        assert forall|row: Record| #[trigger]
            whole_finds(row) == (finds(row) && !describes(row)) by {
            theorem_excludes(asked_of(w, text, row), whole, query, entries);
        }
        lemma_without(events_read(w), whole_finds, finds, describes);
        assert(gives_in(w, p, at, text, runs, filter));
    }
}

} // verus!

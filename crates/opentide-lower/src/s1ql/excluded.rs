//! What a query with its exclusions gives, `(Q) AND NOT (E)`: the events that `Q` finds
//! and `E` does not describe.
//!
//! The compiled query is one chain of `AND`: the parts of `Q`, then the `NOT` of `E`. A
//! part may be asked by its place in the text, so both are read where they stand in it.
#[cfg(verus_keep_ghost)]
use opentide_s1ql::reading::{Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, holds, steady};
#[cfg(verus_keep_ghost)]
use super::{asked_of, keeps};
#[cfg(verus_keep_ghost)]
use crate::exclusions::apart::{lemma_named_gives, lemma_without, without};
#[cfg(verus_keep_ghost)]
use crate::exclusions::related::same_rows;
#[cfg(verus_keep_ghost)]
use crate::told::kept;

verus! {

/// Whether a tree is that of `(Q) AND NOT (E)`: the parts of `Q`, then the `NOT` of `E`.
pub(super) open spec fn excludes(whole: Part, query: Seq<Part>, entries: Part) -> bool {
    &&& whole.says matches Says::All(of) && of@ == query.push(of@.last()) && (
    of@.last().says matches Says::Not(denied) && *denied == entries)
}

/// Whether every part of `Q` holds, as the chain reads it.
pub(super) open spec fn found(q: Asked, query: Seq<Part>) -> bool {
    forall|i: int| 0 <= i < query.len() ==> holds(q, #[trigger] query[i], true)
}

/// Whether `E` holds, as the `NOT` of the chain reads it.
pub(super) open spec fn described(q: Asked, entries: Part) -> bool {
    holds(q, entries, true)
}

/// **An event meets `(Q) AND NOT (E)` just when it meets every part of `Q` and not `E`.**
proof fn theorem_excludes(q: Asked, whole: Part, query: Seq<Part>, entries: Part)
    requires
        excludes(whole, query, entries),
    ensures
        holds(q, whole, true) == (found(q, query) && !described(q, entries)),
{
    let of = match whole.says {
        Says::All(of) => of@,
        _ => Seq::empty(),
    };
    let denial = of.last();
    assert(holds(q, denial, true) == !described(q, entries));
    assert(of.len() == query.len() + 1);
    assert forall|i: int| 0 <= i < query.len() implies #[trigger] query[i] == of[i] by {}
    if holds(q, whole, true) {
        assert(holds(q, of[of.len() - 1], true));
        assert forall|i: int| 0 <= i < query.len() implies holds(q, #[trigger] query[i], true) by {
            assert(holds(q, of[i], true));
        }
    }
    if found(q, query) && !described(q, entries) {
        assert forall|i: int| 0 <= i < of.len() implies holds(q, #[trigger] of[i], true) by {
            if i < query.len() {
                assert(holds(q, query[i], true));
            }
        }
    }
}

/// **Several exclusions describe an event just when one of them does**, each where it
/// stands in the compiled query.
proof fn theorem_any_describes(q: Asked, entries: Part)
    requires
        entries.says is Any,
    ensures
        entries.says matches Says::Any(parts) && (described(q, entries) <==> exists|i: int|
            0 <= i < parts@.len() && described(q, #[trigger] parts@[i])),
{
}

/// **The module of a rule body with its exclusions, each by its name, gives the events
/// that `Q` finds and no exclusion describes, in their order, and no others.**
///
/// `m` is the module of the compiled query `text`, `n` the same with the exclusions named.
/// The events are those of the source that the filter of `m` reads.
pub(super) proof fn theorem_excluded(
    m: Module,
    n: Module,
    text: &str,
    whole: Part,
    query: Seq<Part>,
    entries: Part,
)
    requires
        same_rows(m, n),
        m.plans.dom().contains("main"@),
        keeps(m.plans["main"@], text, whole),
        excludes(whole, query, entries),
    ensures
        n.plans.dom().contains("main"@),
        forall|w: World, at: Scope|
            #![trigger table(w, n.plans["main"@], at)]
            admits(w.module, w.env) && steady(w.env) ==> table(w, n.plans["main"@], at) == without(
                table(w, *m.plans["main"@]->Filter_input, at.part(0)),
                |row: Record| found(asked_of(w, text, at, row), query),
                |row: Record| described(asked_of(w, text, at, row), entries),
            ),
{
    let p = m.plans["main"@];
    assert forall|w: World, at: Scope|
        #![trigger table(w, n.plans["main"@], at)]
        admits(w.module, w.env) && steady(w.env) implies table(w, n.plans["main"@], at) == without(
        table(w, *p->Filter_input, at.part(0)),
        |row: Record| found(asked_of(w, text, at, row), query),
        |row: Record| described(asked_of(w, text, at, row), entries),
    ) by {
        lemma_named_gives(m, n, "main"@, w, at);
        let whole_holds = |row: Record| holds(asked_of(w, text, at, row), whole, true);
        let finds = |row: Record| found(asked_of(w, text, at, row), query);
        let describes = |row: Record| described(asked_of(w, text, at, row), entries);
        assert forall|row: Record| #[trigger]
            whole_holds(row) == (finds(row) && !describes(row)) by {
            theorem_excludes(asked_of(w, text, at, row), whole, query, entries);
        }
        let read = table(w, *p->Filter_input, at.part(0));
        assert(table(w, p, at) == match read {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(kept(rows, whole_holds)),
        });
        if let Ok(rows) = read {
            lemma_without(rows, whole_holds, finds, describes);
        }
    }
}

} // verus!

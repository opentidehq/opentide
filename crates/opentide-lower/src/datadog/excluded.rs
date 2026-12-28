//! What a query with its exclusions gives, `(Q) AND NOT (E)`: the events that `Q` finds
//! and `E` does not describe.
//!
//! The tree of a query is flat: the parts of `Q` and then `NOT (E)` are one list. A box is
//! asked at the place of its part, so what is said here is of the compiled query's own tree.
#[cfg(verus_keep_ghost)]
use opentide_datadog::Profile as Surface;
#[cfg(verus_keep_ghost)]
use opentide_datadog::reading::{Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, Module};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, clause, free, holds};
#[cfg(verus_keep_ghost)]
use super::{asked_of, keeps};
#[cfg(verus_keep_ghost)]
use crate::exclusions::apart::{lemma_named_gives, lemma_without, without};
#[cfg(verus_keep_ghost)]
use crate::exclusions::related::same_rows;
#[cfg(verus_keep_ghost)]
use crate::words::Clock;

verus! {

/// Whether a tree is that of `(Q) AND NOT (E)`: the parts of `Q`, and then `NOT (E)`.
pub open(super) spec fn excludes(whole: Part, query: Seq<Part>, entries: Part) -> bool {
    &&& whole.says matches Says::And(parts) && parts@ == query.push(parts@.last()) && (
    parts@.last().says matches Says::Not(e) && *e == entries)
}

/// Whether every part of `Q` holds, each as deep as it stands in the compiled query.
pub open(super) spec fn found(q: Asked, query: Seq<Part>) -> bool {
    forall|i: int| 0 <= i < query.len() ==> clause(q, #[trigger] query[i], 1)
}

/// What `NOT (E)` denies: whether `E` describes the event. A term or a phrase alone is read
/// as one that a negation stands before.
pub open(super) spec fn described(q: Asked, entries: Part) -> bool {
    match entries.says {
        Says::Term(source) | Says::Phrase(source) => free(q, source@, entries.at, true),
        _ => clause(q, entries, 3),
    }
}

/// The events, as the plan of a query reads them.
pub open(super) spec fn events() -> means::Plan {
    means::Plan::Source {
        names: seq!["events"@],
        clock: means::Choice::Set(Clock::Time),
        window: means::Reach::Run,
    }
}

/// **An event meets `(Q) AND NOT (E)` just when every part of `Q` holds and `E` does not
/// describe it.**
proof fn theorem_excludes(q: Asked, whole: Part, query: Seq<Part>, entries: Part)
    requires
        excludes(whole, query, entries),
    ensures
        holds(q, whole) == (found(q, query) && !described(q, entries)),
{
    let parts = match whole.says {
        Says::And(parts) => parts@,
        _ => arbitrary(),
    };
    let denied = parts.last();
    assert(clause(q, denied, 1) == !described(q, entries));
    assert(holds(q, whole) == forall|i: int|
        0 <= i < parts.len() ==> clause(q, #[trigger] parts[i], 1));
    assert(parts.len() == query.len() + 1);
    assert forall|i: int| 0 <= i < query.len() implies #[trigger] query[i] == parts[i] by {}
    if holds(q, whole) {
        assert(clause(q, parts[query.len() as int], 1));
        assert forall|i: int| 0 <= i < query.len() implies clause(q, #[trigger] query[i], 1) by {
            assert(clause(q, parts[i], 1));
        }
    }
    if found(q, query) && !described(q, entries) {
        assert forall|i: int| 0 <= i < parts.len() implies clause(q, #[trigger] parts[i], 1) by {
            if i < query.len() {
                assert(clause(q, query[i], 1));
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
            0 <= i < parts@.len() && clause(q, #[trigger] parts@[i], 4)),
{
}

/// **The module of a query with its exclusions, each by its name, gives the events that the
/// parts of the query find and no exclusion describes, and no others.**
///
/// `m` is the module of the compiled query, whose text is `text`, and `n` the same with the
/// exclusions named.
pub proof fn theorem_excluded(
    m: Module,
    n: Module,
    text: Text,
    surface: Surface,
    whole: Part,
    query: Seq<Part>,
    entries: Part,
)
    requires
        same_rows(m, n),
        m.plans.dom().contains("main"@),
        keeps(m.plans["main"@], text, surface, whole),
        excludes(whole, query, entries),
    ensures
        n.plans.dom().contains("main"@),
        forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] table(w, n.plans["main"@], at) == without(
                table(w, events(), at.part(0)),
                |row: Record| found(asked_of(w, text, surface, row), query),
                |row: Record| described(asked_of(w, text, surface, row), entries),
            ),
{
    let input = *m.plans["main"@]->Filter_input;
    assert(input == events());
    assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(
        w,
        n.plans["main"@],
        at,
    ) == without(
        table(w, events(), at.part(0)),
        |row: Record| found(asked_of(w, text, surface, row), query),
        |row: Record| described(asked_of(w, text, surface, row), entries),
    ) by {
        lemma_named_gives(m, n, "main"@, w, at);
        let hold = |row: Record| holds(asked_of(w, text, surface, row), whole);
        let finds = |row: Record| found(asked_of(w, text, surface, row), query);
        let describes = |row: Record| described(asked_of(w, text, surface, row), entries);
        assert forall|row: Record| #[trigger] hold(row) == (finds(row) && !describes(row)) by {
            theorem_excludes(asked_of(w, text, surface, row), whole, query, entries);
        }
        if let Ok(rows) = table(w, input, at.part(0)) {
            lemma_without(rows, hold, finds, describes);
        }
    }
}

} // verus!

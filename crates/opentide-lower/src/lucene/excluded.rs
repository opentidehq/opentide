//! What a query with its exclusions gives, `(Q) AND NOT (E)`: the events that `Q` finds
//! and `E` does not describe. So too beside the filter that deploy adds to an Elastic
//! rule, which leaves out the events that a clause of an exclusion holds for.
#[cfg(verus_keep_ghost)]
use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_lucene::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_lucene::reading::{Clause, Part, Role, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, Module};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, crowded, gone, holds, said, unstated};
#[cfg(verus_keep_ghost)]
use super::{Context, asked_of, keeps, lemma_same_said, same_says, told};
#[cfg(verus_keep_ghost)]
use crate::exclusions::Entry;
#[cfg(verus_keep_ghost)]
use crate::exclusions::apart::{lemma_named_gives, lemma_without, less, without};
#[cfg(verus_keep_ghost)]
use crate::exclusions::filters::{lemma_gives, narrowed, taken};
#[cfg(verus_keep_ghost)]
use crate::exclusions::related::same_rows;
#[cfg(verus_keep_ghost)]
use crate::kuery::{meaning as kibana, reads_all};
#[cfg(verus_keep_ghost)]
use crate::told::tells;

verus! {

/// Whether a tree is that of `(Q) AND NOT (E)`, wherever its parts stand.
pub open(super) spec fn excludes(whole: Part, query: Part, entries: Part) -> bool {
    whole.says matches Says::List { of, mixed } && !mixed && of@.len() == 2 && of@[0].role is Must
        && of@[1].role is Not && same_says(of@[0].part, query) && same_says(of@[1].part, entries)
}

/// Whether a query means the same within a list as by itself: it is a clause ("a query of
/// nothing else finds nothing", but beside an exclusion it asks nothing), and for Carbon
/// Black no list of nothing but `NOT`, which is a box within another.
pub open(super) spec fn stands_within(dialect: Dialect, part: Part) -> bool {
    !gone(dialect, part) && !only_denies(dialect, part)
}

/// Whether Carbon Black reads this only by itself.
pub open(super) spec fn only_denies(dialect: Dialect, part: Part) -> bool {
    dialect is CarbonBlack && (part.says matches Says::List { of, .. } && forall|i: int|
        0 <= i < of@.len() ==> (#[trigger] of@[i]).role is Not)
}

/// A part that is not gone is a clause of every document.
proof fn lemma_is_a_clause(q: Asked, part: Part, top: bool)
    requires
        !gone(q.dialect, part),
    ensures
        said(q, part, top) is Some,
    decreases part,
{
    if let Says::List { of, .. } = part.says {
        let i = choose|i: int| 0 <= i < of@.len() && !gone(q.dialect, (#[trigger] of@[i]).part);
        lemma_is_a_clause(q, of@[i].part, false);
    }
}

/// What Carbon Black does not read only by itself means the same there as within a list.
proof fn lemma_reads_alike(q: Asked, part: Part)
    requires
        !only_denies(q.dialect, part),
    ensures
        said(q, part, true) == said(q, part, false),
{
}

/// **A document meets `(Q) AND NOT (E)` just when it meets `Q` and not `E`**, each as it is
/// read by itself.
proof fn theorem_excludes(q: Asked, whole: Part, query: Part, entries: Part)
    requires
        excludes(whole, query, entries),
        stands_within(q.dialect, query),
        !only_denies(q.dialect, entries),
        whole.says matches Says::List { of, .. } && !crowded(q.dialect, of@),
    ensures
        holds(q, whole) == (holds(q, query) && !holds(q, entries)),
{
    let of = match whole.says {
        Says::List { of, .. } => of,
        _ => arbitrary(),
    };
    lemma_is_a_clause(q, query, false);
    lemma_reads_alike(q, query);
    lemma_reads_alike(q, entries);
    lemma_same_said(of@[0].part, query);
    lemma_same_said(of@[1].part, entries);
    assert(!unstated(q.dialect, of@, false, true));
    assert(said(q, of@[0].part, false) == said(q, query, true));
    assert(said(q, of@[1].part, false) == said(q, entries, true));
}

/// **Several exclusions describe an event just when one of them does**, each as it is read
/// by itself. For Carbon Black none of them is a list of nothing but `NOT`.
proof fn theorem_any_describes(q: Asked, entries: Part)
    requires
        entries.says matches Says::List { of, mixed } && !mixed && !crowded(q.dialect, of@) && (
        forall|i: int|
            0 <= i < of@.len() ==> (#[trigger] of@[i]).role is Should && !only_denies(
                q.dialect,
                of@[i].part,
            )) && of@.len() > 0,
    ensures
        entries.says matches Says::List { of, .. } && (holds(q, entries) <==> exists|i: int|
            0 <= i < of@.len() && holds(q, (#[trigger] of@[i]).part)),
{
    if let Says::List { of, mixed } = entries.says {
        assert(of@[0].role is Should);
        assert(!unstated(q.dialect, of@, mixed, true));
        assert forall|i: int| 0 <= i < of@.len() implies said(q, (#[trigger] of@[i]).part, false)
            == said(q, of@[i].part, true) by {
            lemma_reads_alike(q, of@[i].part);
        }
    }
}

/// **The module of a query with its exclusions, each by its name, gives the events that the
/// query's own module gives and no exclusion describes, and no others.**
///
/// `alone` is the plan that the query by itself is lowered to, `m` the module of the compiled
/// query, `n` the same with the exclusions named.
pub proof fn theorem_excluded(
    m: Module,
    n: Module,
    alone: means::Plan,
    context: Context<'_>,
    whole: Part,
    query: Part,
    entries: Part,
)
    requires
        same_rows(m, n),
        m.plans.dom().contains("main"@),
        keeps(m.plans["main"@], context, whole),
        keeps(alone, context, query),
        excludes(whole, query, entries),
        stands_within(context.dialect, query),
        !only_denies(context.dialect, entries),
        whole.says matches Says::List { of, .. } && !crowded(context.dialect, of@),
    ensures
        n.plans.dom().contains("main"@),
        forall|w: World, at: Scope|
            admits(w.module, w.env) ==> {
                let ecs = context.indices@.len() > 0 && kibana::hold_ecs(context.indices@);
                #[trigger] table(w, n.plans["main"@], at) == less(
                    table(w, alone, at),
                    |row: Record| holds(asked_of(w, context.dialect, ecs, row), entries),
                )
            },
{
    let ecs = context.indices@.len() > 0 && kibana::hold_ecs(context.indices@);
    let named = m.plans["main"@];
    let input = *named->Filter_input;
    assert(*alone->Filter_input == input);
    assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(
        w,
        n.plans["main"@],
        at,
    ) == less(
        table(w, alone, at),
        |row: Record| holds(asked_of(w, context.dialect, ecs, row), entries),
    ) by {
        lemma_named_gives(m, n, "main"@, w, at);
        let hold = |row: Record| holds(asked_of(w, context.dialect, ecs, row), whole);
        let found = |row: Record| holds(asked_of(w, context.dialect, ecs, row), query);
        let described = |row: Record| holds(asked_of(w, context.dialect, ecs, row), entries);
        assert forall|row: Record| #[trigger] hold(row) == (found(row) && !described(row)) by {
            theorem_excludes(asked_of(w, context.dialect, ecs, row), whole, query, entries);
        }
        if let Ok(rows) = table(w, input, at.part(0)) {
            lemma_without(rows, hold, found, described);
        }
    }
}

/// **The module of a query of Elastic's Lucene with the exclusions of a filter gives the
/// events that its own module gives and no clause holds for, and no others.**
///
/// `m` is the module of the query alone, `n` the one `filtered` makes of it for the
/// `entries` of a rule with these `indices`.
pub proof fn theorem_filtered(
    m: Module,
    n: Module,
    context: Context<'_>,
    part: Part,
    entries: Seq<(Entry, Json)>,
    indices: Seq<&str>,
)
    requires
        m.plans.dom().contains("main"@),
        keeps(m.plans["main"@], context, part),
        narrowed(m, n, entries, indices),
    ensures
        n.plans.dom().contains("main"@),
        forall|w: World, at: Scope|
            admits(w.module, w.env) ==> {
                let ecs = indices.len() > 0 && kibana::hold_ecs(indices);
                #[trigger] table(w, n.plans["main"@], at) == less(
                    table(w, m.plans["main"@], at),
                    |row: Record| taken(w, m.language == "lucene"@, ecs, row, entries),
                )
            },
{
    let names = kibana::sources(context.indices@);
    let asked = context.indices@.len() > 0 && kibana::hold_ecs(context.indices@);
    let condition = m.plans["main"@]->Filter_condition;
    assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(
        w,
        n.plans["main"@],
        at,
    ) == less(
        table(w, m.plans["main"@], at),
        |row: Record|
            taken(
                w,
                m.language == "lucene"@,
                indices.len() > 0 && kibana::hold_ecs(indices),
                row,
                entries,
            ),
    ) by {
        let hold = |row: Record| holds(asked_of(w, context.dialect, asked, row), part);
        assert forall|here: Scope| #[trigger] tells(w, condition, here, hold(here.row)) by {
            assert(told(w, condition, here, context, part));
        }
        lemma_gives(m, n, entries, indices, w, at, names, hold);
    }
    assert(m.plans.dom().contains("main"@));
    if entries.len() > 0 {
        assert(n.plans.dom().contains("main"@));
    }
}

} // verus!

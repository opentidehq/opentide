//! What a Kibana query gives beside the filter that deploy adds for a rule's
//! exclusions: its own events that no clause of them holds for.
use opentide_core::json::Json;
use opentide_semantics::env::Scope;
use opentide_semantics::formed::admits;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module::{self as means, Module};
use opentide_semantics::value::Record;
use vstd::prelude::*;

use super::{Context, asked_of, keeps, meaning, told};
use crate::exclusions::Entry;
use crate::exclusions::apart::less;
use crate::exclusions::filters::{lemma_gives, narrowed, taken};
use crate::told::tells;
use opentide_kuery::reading::Part;

verus! {

/// **The module of a Kibana query with the exclusions of a filter gives the events that
/// its own module gives and no clause holds for, and no others.**
///
/// `m` is the module of the query alone, `n` the one `filtered` makes of it for the
/// `entries` of a rule with these `indices`.
pub proof fn theorem_filtered(
    m: Module,
    n: Module,
    context: Context<'_>,
    part: Option<&Part>,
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
                let ecs = indices.len() > 0 && meaning::hold_ecs(indices);
                #[trigger] table(w, n.plans["main"@], at) == less(
                    table(w, m.plans["main"@], at),
                    |row: Record| taken(w, m.language == "lucene"@, ecs, row, entries),
                )
            },
{
    let names = meaning::sources(context.indices@);
    let asked = context.indices@.len() > 0 && meaning::hold_ecs(context.indices@);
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
                indices.len() > 0 && meaning::hold_ecs(indices),
                row,
                entries,
            ),
    ) by {
        let hold = |row: Record|
            part matches Some(part) && meaning::holds(
                asked_of(w, context.reader, asked, row),
                *part,
            );
        if let Some(part) = part {
            let condition = m.plans["main"@]->Filter_condition;
            assert forall|here: Scope| #[trigger] tells(w, condition, here, hold(here.row)) by {
                assert(told(w, condition, here, context, *part));
            }
        }
        lemma_gives(m, n, entries, indices, w, at, names, hold);
    }
    assert(m.plans.dom().contains("main"@));
    if entries.len() > 0 {
        assert(n.plans.dom().contains("main"@));
    }
}

} // verus!

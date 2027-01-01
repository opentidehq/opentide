//! A table of the tenant as a hunt's source, and the values that subqueries find.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
use opentide_semantics::equation::reference_is;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::flows::{Hunting, carries, flow_of, flows, hunted, new_table};
use super::meaning::combine::{dataset, holds_rows};
use super::whole::from_start;
use crate::made::nodes::{is_node, lemma_reference_says};
use crate::made::says_plan;
use crate::told::plans::{Names, ground, lemma_node};
use opentide_s1ql::hunt::Start;

verus! {

// ---- `dataset`
/// A `reference` to a table that has a name is the meaning's `dataset`.
pub proof fn lemma_dataset(
    j: formal::Json,
    name: Text,
    columns: formal::Json,
    names: Names,
    of: Hunting,
    start: Start,
)
    requires
        is_node(j, "reference"@, seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)]),
        start matches Start::Table(table, _, _) && table@ == name,
        name.len() > 0,
    ensures
        flows(j, names, of, new_table(true), from_start(start)),
{
    reveal(flows);
    let known = new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && super::flows::plain(at) && #[trigger] says_plan(j, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && from_start(start)(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        let parts = seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)];
        assert("name"@ != "node"@ && "columns"@ != "node"@ && "name"@ != "columns"@) by {
            reveal_strlit("node");
            reveal_strlit("name");
            reveal_strlit("columns");
        }
        lemma_node(j, "reference"@, parts);
        assert(parts[0].0 == "name"@ && parts[1].0 == "columns"@);
        lemma_reference_says(j, p);
        reference_is(w, p, at);
        let s = hunted(ground(w), of);
        let rows = gives_table(w, p, at)->Ok_0;
        let f = flow_of(s, known, rows);
        let all = (s.env.references)(name);
        let which = Seq::new(all.len(), |i: int| i);
        assert(f.ways =~= Seq::empty());
        assert forall|i: int| 0 <= i < f.rows.len() implies (#[trigger] f.rows[i]).rank.len()
            == 0 by {}
        assert(is_order(which, all.len()));
        assert(holds_rows(f, all, which));
        if let Start::Table(_, _, read) = start {
            assert(dataset(s, name, read@, f));
        }
        assert(from_start(start)(s, f));
    }
}

} // verus!

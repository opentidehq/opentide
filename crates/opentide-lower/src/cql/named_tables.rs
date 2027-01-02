//! Whether the query itself defines the table that a name of `match()` writes.
//!
//! What is proved: where `table_named` says that the name is a file's, no `defineTable()`
//! among the query's own stages names it (`defined_table`), so the pages read the name as
//! a file's. Where it says that it is a table's, it is the one of the only stage that does.
//!
//! Two texts can define one name, the query and a saved search it calls, and one text can
//! do so twice. "Used to reference the table in other functions within the primary query"
//! (functions-definetable) does not say which of them a stage then reads, so the stage is
//! left to the vendor.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;
use opentide_cql::reading::{Stage as Written, Step};
use vstd::prelude::*;

use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

use super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::kept_tables::table_plan;
use super::read_written;
#[cfg(verus_keep_ghost)]
use super::stages::read::joins::{defined_table, defines, last_defining};
use super::steps::written::{given, text_written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// No stage of these defines the table, so none is the last that does.
proof fn lemma_none_defines(steps: Seq<Step>, name: Text)
    requires
        forall|i: int| 0 <= i < steps.len() ==> !defines(#[trigger] steps[i], name),
    ensures
        last_defining(steps, name) is None,
    decreases steps.len(),
{
    if steps.len() > 0 {
        assert(!defines(steps[steps.len() - 1], name));
        assert forall|i: int| 0 <= i < steps.drop_last().len() implies !defines(
            #[trigger] steps.drop_last()[i],
            name,
        ) by {
            assert(steps.drop_last()[i] == steps[i]);
        }
        lemma_none_defines(steps.drop_last(), name);
    }
}

/// The call that a stage is, where it is one.
spec fn called(step: Step) -> Option<Call> {
    match step.is {
        Written::Call(call) => Some(call),
        _ => None,
    }
}

/// The only stage of these that defines the table is the last that does.
proof fn lemma_one_defines(steps: Seq<Step>, name: Text, at: int)
    requires
        0 <= at < steps.len(),
        defines(steps[at], name),
        forall|i: int| 0 <= i < steps.len() && i != at ==> !defines(#[trigger] steps[i], name),
    ensures
        last_defining(steps, name) == called(steps[at]),
    decreases steps.len(),
{
    if at != steps.len() - 1 {
        let before = steps.drop_last();
        assert(!defines(steps[steps.len() - 1], name));
        assert(before[at] == steps[at]);
        assert forall|i: int| 0 <= i < before.len() && i != at implies !defines(
            #[trigger] before[i],
            name,
        ) by {
            assert(before[i] == steps[i]);
        }
        lemma_one_defines(before, name, at);
    }
}

} // verus!

/// What the stages of a text say a name is, that `match()` or `readFile()` reads.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Said {
    /// None of them defines a table of this name.
    File,
    /// One of them does, which stands here.
    Table(ByteSpan),
    /// More than one does, or the text has no reading.
    Unclear,
}

/// What a name is that a stage reads.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Named {
    /// A lookup file.
    File,
    /// The table that the query defines.
    Table,
    /// One or the other, and no page says which.
    Unclear,
}

/// Whether a stage is a `defineTable()` of the table `name` ([`defines`]).
#[verus_spec(r =>
    ensures
        r == defines(*step, name@),
)]
fn names_table(step: &Step, name: &str) -> bool {
    let Written::Call(call) = &step.is else {
        return false;
    };
    if call.name.as_str() != "defineTable" {
        return false;
    }
    let Some(arg) = given(call, "name") else {
        return false;
    };
    let Some(text) = text_written(arg) else {
        return false;
    };
    text.as_str() == name
}

#[verus_verify]
impl Lowerer<'_> {
    /// What the query's own stages say this name is.
    #[verus_spec(r =>
        ensures
            r is File ==> defined_table(self.query@, name@) is None,
            r matches Said::Table(at) ==> (defined_table(self.query@, name@) matches Some(call) && call.at == at),
    )]
    fn said_of(&self, name: &str) -> Said {
        let Some(pipeline) = read_written(self.query) else {
            return Said::Unclear;
        };
        let mut found = Said::File;
        proof_decl! { let ghost mut one: int = 0; }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= pipeline.steps@.len(),
                !(found is Unclear),
                found is File ==> forall|i: int| 0 <= i < next ==> !defines(#[trigger] pipeline.steps@[i], name@),
                found matches Said::Table(at) ==> {
                    &&& 0 <= one < next
                    &&& defines(pipeline.steps@[one], name@)
                    &&& called(pipeline.steps@[one]) matches Some(call) && call.at == at
                    &&& forall|i: int| 0 <= i < next && i != one ==> !defines(#[trigger] pipeline.steps@[i], name@)
                },
            decreases pipeline.steps@.len() - next,
        ))]
        while next < pipeline.steps.len() {
            let step = &pipeline.steps[next];
            if names_table(step, name) {
                if let (Said::File, Written::Call(call)) = (found, &step.is) {
                    found = Said::Table(call.at);
                    proof! { one = next as int; }
                } else {
                    return Said::Unclear;
                }
            }
            next += 1;
        }
        proof! {
            if found is File {
                lemma_none_defines(pipeline.steps@, name@);
            } else {
                lemma_one_defines(pipeline.steps@, name@, one);
            }
        }
        found
    }

    /// Whether a stage of the query is a `defineTable()` of this name. It says
    /// yes too where the query has no reading.
    #[verus_spec(r =>
        ensures
            !r ==> defined_table(self.query@, name@) is None,
    )]
    pub(super) fn defines_table(&self, name: &str) -> bool {
        !matches!(self.said_of(name), Said::File)
    }

    /// What a name is that a stage reads: a table only where the one stage of this text that
    /// defines it made the table that the lowering has, and a file only where no stage of any
    /// text before this one defined a table of the name.
    #[verus_spec(r =>
        ensures
            r is File ==> defined_table(self.query@, name@) is None,
            r is Table ==> defined_table(self.query@, name@) is Some,
    )]
    pub(super) fn table_named(&self, name: &str) -> Named {
        match (self.said_of(name), self.table_made(name)) {
            (Said::File, None) => Named::File,
            (Said::Table(at), Some((base, made)))
                if base == self.base && made.start == at.start =>
            {
                Named::Table
            }
            _ => Named::Unclear,
        }
    }

    /// Where the table of this name that the lowering has was defined: which text, and where
    /// in it.
    #[verus_spec(r =>
        ensures
            r is None ==> !self.tables.has(name@),
    )]
    fn table_made(&self, name: &str) -> Option<(usize, ByteSpan)> {
        let table = self.tables.get(name)?;
        Some((table.base, table.call))
    }

    /// A reference to the plan of a table, which gets its name where a stage reads it first.
    /// `None` where another table of the name has been read: one that the query or a saved
    /// search defined before.
    #[verus_spec(r =>
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            r matches Some(rows) ==> refers(rows.formal(), table_plan(name@)),
    )]
    pub(super) fn named_table(&mut self, name: &str) -> Option<Plan> {
        proof_decl! { let ghost was = *self; }
        let read = self.tables.get(name)?.plan.is_none();
        let mut named = "table::".to_owned();
        named.push_str(name);
        proof! { assert(named@ =~= table_plan(name@)); }
        if !read {
            if self.s.has_plan(named.as_str()) {
                return None;
            }
            if let Some(plan) = self.tables.taken(name) {
                proof_decl! { let ghost formal = plan.formal(); }
                self.s.plan(named.as_str(), plan, true);
                proof! {
                    let (of, more) = (was.raw_plans(), self.raw_plans());
                    assert(more.plans =~= of.plans.push((named@, formal)));
                    assert(more.plans[of.plans.len() as int] == (named@, formal));
                    assert(has_all(more, of));
                    self.kept@ = was.sure();
                    if was.sure() {
                        assert(was.tables.fit(of));
                        assert(self.tables.fit(more));
                    }
                }
            }
        }
        Some(Plan::named(named.as_str()))
    }
}

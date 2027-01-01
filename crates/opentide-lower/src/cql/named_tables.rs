//! Whether the query itself defines the table that a name of `match()` writes.
//!
//! What is proved: where `defines_table` says no, no `defineTable()` among the
//! query's own stages names it (`defined_table`), so the pages read the name as
//! a file's.

use opentide_cql::reading::{Stage as Written, Step};
use vstd::prelude::*;

use super::Lowerer;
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

} // verus!

/// Whether a stage is a `defineTable()` of the table `name` ([`defines`]).
#[verus_spec(r =>
    ensures
        r == defines(*step, name@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "the step of !match() asks it")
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
    /// Whether a stage of the query is a `defineTable()` of this name. It says
    /// yes too where the query has no reading.
    #[verus_spec(r =>
        ensures
            !r ==> defined_table(self.query@, name@) is None,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "the step of !match() asks it")
    )]
    pub(super) fn defines_table(&self, name: &str) -> bool {
        let Some(pipeline) = read_written(self.query) else {
            return true;
        };
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= pipeline.steps@.len(),
                forall|i: int| 0 <= i < next ==> !defines(#[trigger] pipeline.steps@[i], name@),
            decreases pipeline.steps@.len() - next,
        ))]
        while next < pipeline.steps.len() {
            if names_table(&pipeline.steps[next], name) {
                return true;
            }
            next += 1;
        }
        proof! {
            lemma_none_defines(pipeline.steps@, name@);
        }
        false
    }
}

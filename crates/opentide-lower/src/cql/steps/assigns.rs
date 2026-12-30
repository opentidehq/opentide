//! `field := value`.
use opentide_core::ByteSpan;
use opentide_cql::reading::Assignment;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::flow::{self, assigns, each_by};
use super::super::given::is_ticked;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{self, Asked, column_of};
use super::super::names::bare;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;
use super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::chain::between;
#[cfg(verus_keep_ghost)]
use super::drops::lemma_columns_of_list;
use super::written::text_written;

#[verus_verify]
impl Lowerer<'_> {
    /// `field := value` where the value is an expression. `false` where the name is
    /// not written out, or is that of an array that is one column or of its element,
    /// and the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
            final(self).depth == old(self).depth,
            !r ==> *final(flow) == *old(flow),
            between(*old(flow), *final(flow)),
            r ==> assign_stage(*assignment, old(self).depth as nat) is Some
                && final(flow).told(final(self).query@, final(self).plans())
                && final(flow).may() == flow::behind(
                    old(flow).may(),
                    assign_stage(*assignment, old(self).depth as nat)->0,
                ),
    )]
    pub(in crate::cql) fn assigning(
        &mut self,
        assignment: &Assignment,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        let Some(written) = text_written(&assignment.field) else {
            return false;
        };
        // No page says what a name in backticks inside a text is.
        if is_ticked(written.as_str()) {
            return false;
        }
        let name = bare(written.as_str());
        proof! { lemma_columns_of_list(flow.cols, name@); }
        if name.is_empty() || flow.cols.lists.contains(&name) || flow.cols.within(&name) {
            return false;
        }
        proof_decl! {
            let ghost depth = self.depth as nat;
            let ghost says: flow::Says = |q: Asked| meaning::value(q, *assignment.value, depth);
        }
        let (value, number) = self.valued(&assignment.value, &flow.cols);
        proof_with! { Ghost(says) }
        self.set(flow, at, &name, value, number);
        true
    }
}

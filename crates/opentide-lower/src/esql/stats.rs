//! `STATS` and `INLINE STATS`.
//!
//! Verus: proved in #6287
//!
//! `asked`, `aggregated` and the small helpers are in `stats_made`.

use opentide_core::ByteSpan;
use opentide_esql::reading::Stats;
use vstd::prelude::*;

use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends};
#[cfg(verus_keep_ghost)]
use super::inline_proof::{window_ready, window_said};
#[cfg(verus_keep_ghost)]
use super::staged::How;
#[cfg(verus_keep_ghost)]
use super::stages::single_keys;
#[cfg(verus_keep_ghost)]
use super::stats_proof::stats_ready;
#[cfg(verus_keep_ghost)]
use super::stats_whole::{known_single, quiet_keys};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

/// Why a field of `STATS` whose name another one takes is left out.
pub(super) const REPLACED: &str = "another field of the same name is the column";

#[verus_verify]
impl Lower<'_> {
    /// An `INLINE STATS` of which no key is a list: a row is in one group.
    ///
    /// Where the meaning says that each key is single: the rows of `inline_command`, each with
    /// what its groups give, in the order of the `SORT` before.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None && final(self).carried == old(self).carried,
            old(self).aggs is None && !old(self).env.series && stats.gives@.len() > 0 ==> {
                &&& r is None && known_single(cols_of(old(self).env), stats.by@) ==> forall|h: How|
                    !#[trigger] window_ready(h, *old(self), plan.formal(), *stats)
                &&& r is Some && single_keys(cols_of(old(self).env), stats.by@) ==> window_said(
                    *old(self), *final(self), plan.formal(), *stats, r->0.formal(),
                )
            },
    )]
    pub(super) fn inline_window(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        if self.env.series || self.aggs.is_some() || !self.is_one_node(stats) {
            proof! {
                if self.aggs is None && !self.env.series {
                    assert forall|h: How| !#[trigger] window_ready(h, *self, plan.formal(), *stats) by {
                        if window_ready(h, *self, plan.formal(), *stats) {
                            assert(h.t.text == self.text@);
                            assert(stats_ready(h.t, cols_of(self.env), *stats));
                            assert(quiet_keys(h.t, cols_of(self.env), *stats));
                        }
                    }
                }
            }
            return None;
        }
        self.one_window(plan, stats, at)
    }
}

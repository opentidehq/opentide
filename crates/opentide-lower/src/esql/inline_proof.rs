//! What an `INLINE STATS` of which no key is a list gives: the statement that
//! [`Lower::inline_window`](super::expr::Lower::inline_window) owes, and what it asks. Not proved
//! yet: `one_window`, which it calls, is trusted with it, and nothing proved calls either. As
//! stated it is false of a `COUNT_DISTINCT`, whose estimate the module's `window` takes at a
//! site of each row.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5242
use opentide_esql::reading::Stats;
use opentide_semantics::json::Json;
use vstd::prelude::*;

use super::expr::Lower;
use super::fits::cols_of;
use super::staged::How;
use super::stages::{Flow, Told, inline_command};
use super::stats_over_proof::reads_alike;
use super::stats_proof::stats_ready;
use super::stats_whole::{covers_stats, quiet_keys};

verus! {

/// Rows that read as those that `inline_command` says of the rows before: the same columns,
/// series and number of rows, and each row reads alike, behind the same events.
pub(super) open spec fn inline_step(t: Told, of: Stats) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|bare: Flow|
            {
                &&& #[trigger] inline_command(t, of.by@, of.gives@, before, bare)
                &&& after.cols == bare.cols
                &&& after.series == bare.series
                &&& after.rows.len() == bare.rows.len()
                &&& forall|i: int|
                    0 <= i < after.rows.len() ==> reads_alike(
                        (#[trigger] after.rows[i]).row,
                        bare.rows[i].row,
                        Seq::empty(),
                    ) && after.rows[i].behind == bare.rows[i].behind
            }
}

/// What is asked of the query and of the rows that come in: what a `STATS` asks. Nothing is
/// asked of a plan that is only said to exist.
pub(super) open spec fn window_ready(h: How, l: Lower<'_>, input: Json, of: Stats) -> bool {
    let cols = cols_of(l.env);
    &&& h.t.text == l.text@
    &&& h.named == l.s.named()
    &&& stats_ready(h.t, cols, of)
    &&& quiet_keys(h.t, cols, of)
    &&& covers_stats(input, h, cols, of)
}

} // verus!

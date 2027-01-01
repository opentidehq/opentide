//! What is said of a `chart` is said of some: a definition in `told_chart` that is emptied fails
//! this.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::charted::{chart_asks, chart_by};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted_said::{has_clock, keyed_groups};
#[cfg(verus_keep_ghost)]
use super::covers_stats::{is_count, lemma_its_count};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{all_asked, names_of, said_again};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Counts, Does, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::told_stage;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// `chart count by x`, where `x` holds no times.
#[verifier::spinoff_prover]
proof fn check_chart(cols: Layout, of: Stage, counts: Counts)
    requires
        of.name@ == "chart"@,
        of.options@.len() == 0,
        of.does == Does::Counts(counts),
        !counts.has_where && counts.over@.len() == 0,
        counts.by matches Some(by) && by@.len() == 1 && texts_of(by@) == seq!["x"@],
        counts.items@.len() == 1,
        is_count(counts.items@[0]),
        !cols.known.contains_key("x"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(super::meaning::values::typing::known);
    hide(super::counted::is_plain_item);
    hide(is_count);
    hide(super::meaning::stages::statistics::asked);
    reveal_strlit("x");
    reveal_strlit("count");
    reveal(chart_asks);
    let items = counts.items@;
    lemma_its_count(items);
    let (by, all) = (seq!["x"@], all_asked(items));
    assert(chart_by(counts) =~= by);
    assert(names_of(all) =~= seq!["count"@]);
    assert(by[0] == "x"@ && by.no_duplicates());
    assert("x"@ != "count"@);
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(!has_clock(cols, by));
    assert(!said_again(all, 0));
    assert(keyed_groups(cols, by, all));
}

} // verus!

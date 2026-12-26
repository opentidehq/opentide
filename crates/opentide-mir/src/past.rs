//! What a rule remembers from one run to the next (specs/mir.md, "The alert
//! level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, History, carried, found_in, waiting};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, behind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use crate::alike::Keys;
#[cfg(verus_keep_ghost)]
use crate::alike::{alike_by, keys_are};
use crate::behind::Behind;
use crate::given::Row;
#[cfg(verus_keep_ghost)]
use crate::scope::{Here, suits};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::lines_of;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, values_of};

/// An alert that a run finds, or that waited for it.
#[verus_verify]
pub(crate) struct Found {
    /// Its rows.
    pub(crate) rows: Vec<Line>,
    /// What it is known by.
    pub(crate) keys: Keys,
    /// The events behind its rows, where a later alert or
    /// run looks for them.
    pub(crate) events: Option<Behind>,
}

/// An alert that was raised, on its own or inside the one more alert of a
/// `cap`, as later runs know it.
#[verus_verify]
pub(crate) struct Known {
    /// When.
    pub(crate) at: i64,
    /// The alert.
    pub(crate) found: Found,
}

/// An alert as a consumer gets it.
#[verus_verify]
pub(crate) struct Raised {
    /// When.
    pub(crate) at: i64,
    /// Its rows.
    pub(crate) rows: Vec<Line>,
    /// "One more alert, which holds the rest or the whole result."
    pub(crate) more: bool,
    /// What it shows.
    pub(crate) payload: Row,
}

/// An alert that matches still join.
#[verus_verify]
pub(crate) struct Opened {
    /// Its values of `by`.
    pub(crate) key: Vec<Value>,
    /// When it opened.
    pub(crate) since: i64,
    /// When a match last joined it.
    pub(crate) last: i64,
}

/// What the runs so far leave.
#[verus_verify]
pub(crate) struct Past {
    /// The alerts raised.
    pub(crate) raised: Vec<Raised>,
    /// What counts as an earlier alert.
    pub(crate) known: Vec<Known>,
    /// The rows of those that wait.
    pub(crate) waiting: Vec<Vec<Line>>,
    /// Those that are open.
    pub(crate) open: Vec<Opened>,
    /// How many rows each guardrail's plan gave, run by run.
    pub(crate) counts: Vec<(i64, Vec<usize>)>,
    /// Whether the platform turned the rule off.
    pub(crate) off: bool,
}

verus! {

impl Found {
    /// The events are those of its rows.
    #[verifier::type_invariant]
    pub(crate) open(crate) spec fn wf(self) -> bool {
        self.events matches Some(all) ==> all.ids() == behind(rows_in(self))
    }
}

/// The rows of an alert, to the definition.
pub open(crate) spec fn rows_in(of: Found) -> Table {
    lines_of(of.rows@)
}

/// Those of some.
pub open(crate) spec fn all_rows_in(of: Seq<Found>) -> Seq<Table> {
    of.map_values(|x: Found| rows_in(x))
}

/// Whether an alert's keys are those it has in a world, with the key that `dedup`
/// compares, and its events where `dedup` reads them. A run stops where an alert
/// has no key.
pub open(crate) spec fn is_known(of: Found, f: World, rule: means::Alert) -> bool {
    &&& keys_are(of.keys, f, rule, rows_in(of))
    &&& alike_by(rule) is Some ==> of.keys.dedup is Some
    &&& rule.dedup matches Some(means::Dedup::SameEvents(_)) ==> of.events is Some
}

/// Whether the keys of some are, in every world.
pub open(crate) spec fn are_known(w: Here, of: Seq<Found>, rule: means::Alert) -> bool {
    forall|i: int, f: World|
        0 <= i < of.len() && #[trigger] suits(w, f) ==> is_known(#[trigger] of[i], f, rule)
}

/// What an alert shows, to the definition.
pub open(crate) spec fn payload_in(f: World, rule: means::Alert, rows: Table) -> Seq<
    (Text, opentide_semantics::value::Value),
> {
    rule.payload.map_values(|p: (Text, means::Term)| (p.0, carried(f, p.1, rows)))
}

/// Whether both are the same raised alert.
pub open(crate) spec fn raised_is(
    x: Raised,
    h: formal::Raised,
    f: World,
    rule: means::Alert,
) -> bool {
    &&& h.at == x.at
    &&& h.run.now == x.at
    &&& h.more == x.more
    &&& h.rows == lines_of(x.rows@)
    &&& record_of(x.payload) == payload_in(found_in(f, h), rule, h.rows)
}

/// Whether both are the same raised alerts.
pub open(crate) spec fn raised_are(
    x: Seq<Raised>,
    h: Seq<formal::Raised>,
    f: World,
    rule: means::Alert,
) -> bool {
    &&& x.len() == h.len()
    &&& forall|i: int| 0 <= i < x.len() ==> raised_is(#[trigger] x[i], h[i], f, rule)
}

/// Whether both are the same earlier alert.
pub open(crate) spec fn known_is(
    x: Known,
    h: formal::Raised,
    f: World,
    rule: means::Alert,
) -> bool {
    &&& h.at == x.at
    &&& h.run.now == x.at
    &&& h.rows == rows_in(x.found)
    &&& is_known(x.found, found_in(f, h), rule)
}

/// Whether both are the same earlier alerts.
pub open(crate) spec fn all_known_are(
    x: Seq<Known>,
    h: Seq<formal::Raised>,
    f: World,
    rule: means::Alert,
) -> bool {
    &&& x.len() == h.len()
    &&& forall|i: int| 0 <= i < x.len() ==> known_is(#[trigger] x[i], h[i], f, rule)
}

/// An open alert, to the definition.
pub open(crate) spec fn opened_of(of: Opened) -> formal::Opened {
    formal::Opened { key: as_keys(values_of(of.key)), since: of.since as int, last: of.last as int }
}

/// Some, likewise.
pub open(crate) spec fn all_opened(of: Seq<Opened>) -> Seq<formal::Opened> {
    of.map_values(|x: Opened| opened_of(x))
}

/// How many rows the plans of the guardrails gave, to the definition.
pub open(crate) spec fn counts_of(of: Seq<(i64, Vec<usize>)>) -> Seq<(int, Seq<nat>)> {
    of.map_values(|x: (i64, Vec<usize>)| (x.0 as int, x.1@.map_values(|n: usize| n as nat)))
}

/// Whether the runs so far leave this, in the environment and the module of a
/// world.
pub open(crate) spec fn past_is(of: Past, h: History, f: World, rule: means::Alert) -> bool {
    &&& raised_are(of.raised@, h.raised, f, rule)
    &&& all_known_are(of.known@, h.known, f, rule)
    &&& waiting(h) == crate::plans::tables_of(of.waiting@)
    &&& all_opened(of.open@) == h.open
    &&& counts_of(of.counts@) == h.counts
    &&& of.off == h.off
}

/// Whether a world and what came before are those at hand.
pub open(crate) spec fn is_now(
    w: Here,
    of: Past,
    f: World,
    h: History,
    rule: means::Alert,
) -> bool {
    suits(w, f) && past_is(of, h, f, rule)
}

/// Some alerts, by their numbers.
pub open(crate) spec fn chosen_of(all: Seq<Table>, of: Seq<usize>) -> Seq<Table> {
    of.map_values(|i: usize| all[i as int])
}

/// Whether these are numbers of so many.
pub open(crate) spec fn all_below(of: Seq<usize>, n: int) -> bool {
    forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] < n
}

/// One number more.
pub(crate) proof fn lemma_one_chosen(all: Seq<Table>, of: Seq<usize>, i: usize)
    ensures
        chosen_of(all, of.push(i)) == chosen_of(all, of).push(all[i as int]),
{
    assert(chosen_of(all, of.push(i)) =~= chosen_of(all, of).push(all[i as int]));
}

} // verus!

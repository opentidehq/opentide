//! What a `sequence` is looked for with, and the rules that need no term:
//! which row comes first, how far apart they are, what comes between
//! (specs/mir.md, "Sequences").
//!
//! A [`Hunt`] has everything the rules read. [`plain`] is it to the
//! definition, without the terms and predicates; the rules say the same of
//! any other search that is [`alike`].

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Run;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, against as formal_against, measured as formal_measured, places,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{first_in, last_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    self as formal, Entry, Found, Search, SequenceOf, Slot, StepOf,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Value as Means};
use opentide_semantics::words::{Edge, Edges, StepTies};

#[cfg(verus_keep_ghost)]
use crate::apart::end_of as limit_of;
use crate::apart::{against, far, measured};
#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::entered::Entered;
#[cfg(verus_keep_ghost)]
use crate::entered::entry_of;
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
use crate::keyed::same_keys;
use crate::stand::lengths;
use crate::standing::{Way, stand_places};
#[cfg(verus_keep_ghost)]
use crate::standing::{lemma_stands, runs};
use crate::table::Line;
use crate::value::Value;

/// A row of a step, with its turn among all the different rows of the
/// `sequence`: two are the same row when they have one turn.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Met<'a> {
    /// The row.
    pub(crate) of: &'a Entered,
    /// Its turn.
    pub(crate) turn: usize,
}

/// The options of a step.
#[verus_verify]
pub(crate) struct Limits {
    /// The longest from the first of its rows to the last.
    pub(crate) within: Option<Value>,
    /// What a time equal to it does.
    pub(crate) edge: Option<Edge>,
    /// Its own `ties`.
    pub(crate) ties: Option<StepTies>,
}

/// One of the steps after each stands as often as its `times` says.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Slotted {
    /// Which step it is of.
    pub(crate) step: usize,
    /// Whether it is forbidden.
    pub(crate) forbid: bool,
}

/// What a `sequence` is looked for with.
#[verus_verify]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        dead_code,
        reason = "the rows and their turns are there for the contracts"
    )
)]
pub(crate) struct Hunt<'a> {
    /// The options of its steps.
    pub(crate) limits: &'a Vec<Limits>,
    /// Whether the steps come in their order.
    pub(crate) in_order: bool,
    /// Whether one row may fill several steps.
    pub(crate) reuse: bool,
    /// How tied rows stand.
    pub(crate) ties: StepTies,
    /// The longest from the first row to the last.
    pub(crate) within: Option<Value>,
    /// What a time equal to it does.
    pub(crate) edge: Option<Edge>,
    /// Whether the ends count as between for `until`, where there is one.
    pub(crate) edges: Option<Edges>,
    /// Whether `within` must have passed.
    pub(crate) settled: bool,
    /// How the order runs.
    pub(crate) ways: &'a Vec<Way>,
    /// Its slots.
    pub(crate) slots: &'a Vec<Slotted>,
    /// Those that are not forbidden.
    pub(crate) wanted: &'a Vec<usize>,
    /// The rows of each step.
    pub(crate) tables: &'a Vec<Vec<Met<'a>>>,
    /// The rows of `until`.
    pub(crate) until: &'a Vec<Met<'a>>,
    /// All the different rows, by their turns.
    pub(crate) broken: &'a Vec<&'a Entered>,
    /// The end of the run's window.
    pub(crate) end: i64,
    /// The rows of each step as they came.
    pub(crate) lines: &'a Vec<Vec<Line>>,
    /// Those of `until`.
    pub(crate) last: &'a Vec<Line>,
}

verus! {

/// A row, to the definition.
pub open(crate) spec fn met_of(of: Met) -> Entry {
    entry_of(*of.of)
}

/// Some rows, to the definition.
pub open(crate) spec fn found_of(of: Seq<Met>) -> Found {
    of.map_values(|m: Met| met_of(m))
}

/// The rows of each step, to the definition.
pub open(crate) spec fn steps_of(of: Seq<Vec<Met>>) -> Seq<Seq<Entry>> {
    of.map_values(|rows: Vec<Met>| found_of(rows@))
}

/// The different rows by their turns, to the definition.
pub open(crate) spec fn turns_of(of: Seq<&Entered>) -> Seq<Entry> {
    of.map_values(|x: &Entered| entry_of(*x))
}

/// The slots, to the definition.
pub open(crate) spec fn slots_of(of: Seq<Slotted>) -> Seq<Slot> {
    of.map_values(|s: Slotted| Slot { step: s.step as int, forbid: s.forbid })
}

/// The end of a run's window.
pub open(crate) spec fn end_of_run(run: Run) -> int {
    match run.end {
        Some(end) => end,
        None => run.now,
    }
}

/// What a hunt is to the definition, its terms and predicates left out.
pub open(crate) spec fn plain(h: Hunt) -> Search {
    Search {
        seq: SequenceOf {
            steps: Seq::new(
                h.limits@.len(),
                |i: int|
                    StepOf {
                        within: limit_of(h.limits@[i].within),
                        edge: h.limits@[i].edge,
                        ties: h.limits@[i].ties,
                        ..arbitrary()
                    },
            ),
            order: Seq::new(
                h.ways@.len(),
                |i: int| By { dir: h.ways@[i].0, missing: h.ways@[i].1, ..arbitrary() },
            ),
            in_order: h.in_order,
            reuse: h.reuse,
            ties: h.ties,
            within: limit_of(h.within),
            edge: h.edge,
            until: match h.edges {
                Some(edges) => Some((Seq::empty(), Seq::empty(), edges)),
                None => None,
            },
            settled: h.settled,
            ..arbitrary()
        },
        slots: slots_of(h.slots@),
        wanted: ints_of(h.wanted@),
        tables: steps_of(h.tables@),
        until: found_of(h.until@),
        broken: turns_of(h.broken@),
        run: Run { now: h.end as int, end: None, ..arbitrary() },
        at: arbitrary(),
    }
}

/// Whether two searches differ at most in their terms and predicates.
pub open(crate) spec fn alike(x: Search, y: Search) -> bool {
    &&& x.seq.steps.len() == y.seq.steps.len()
    &&& forall|i: int|
        0 <= i < x.seq.steps.len() ==> {
            let (a, b) = (#[trigger] x.seq.steps[i], y.seq.steps[i]);
            a.within == b.within && a.edge == b.edge && a.ties == b.ties
        }
    &&& same_ways(x.seq.order, y.seq.order)
    &&& x.seq.in_order == y.seq.in_order
    &&& x.seq.reuse == y.seq.reuse
    &&& x.seq.ties == y.seq.ties
    &&& x.seq.within == y.seq.within
    &&& x.seq.edge == y.seq.edge
    &&& match (x.seq.until, y.seq.until) {
        (Some(a), Some(b)) => a.2 == b.2,
        (None, None) => true,
        _ => false,
    }
    &&& x.seq.settled == y.seq.settled
    &&& x.slots == y.slots
    &&& x.wanted == y.wanted
    &&& x.tables == y.tables
    &&& x.until == y.until
    &&& x.broken == y.broken
    &&& end_of_run(x.run) == end_of_run(y.run)
}

/// Whether two orders run the same ways.
pub open(crate) spec fn same_ways(a: Seq<By>, b: Seq<By>) -> bool {
    a.len() == b.len() && forall|i: int|
        0 <= i < a.len() ==> (#[trigger] a[i]).dir == b[i].dir && a[i].missing == b[i].missing
}

/// Whether a row has its turn among these, and a place of so many values.
pub open(crate) spec fn has_turn(broken: Seq<&Entered>, many: nat, m: Met) -> bool {
    &&& m.turn < broken.len()
    &&& turns_of(broken)[m.turn as int].who == met_of(m).who
    &&& formal::turn(turns_of(broken), met_of(m).who) == m.turn
    &&& m.of.place@.len() == many
}

/// Whether a row has its turn.
pub open(crate) spec fn is_met(h: Hunt, m: Met) -> bool {
    has_turn(h.broken@, h.ways@.len(), m)
}

/// Whether each has.
pub open(crate) spec fn all_met(h: Hunt, of: Seq<Met>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_met(h, #[trigger] of[i])
}

/// Whether a hunt's parts fit together.
pub open(crate) spec fn is_sound(h: Hunt) -> bool {
    &&& h.tables@.len() == h.limits@.len()
    &&& forall|i: int| 0 <= i < h.tables@.len() ==> all_met(h, (#[trigger] h.tables@[i])@)
    &&& all_met(h, h.until@)
    &&& forall|i: int| 0 <= i < h.slots@.len() ==> (#[trigger] h.slots@[i]).step < h.limits@.len()
    &&& forall|i: int| 0 <= i < h.wanted@.len() ==> #[trigger] h.wanted@[i] < h.slots@.len()
}

proof fn lemma_same_places(
    a: Seq<By>,
    b: Seq<By>,
    x: Seq<opentide_semantics::value::Key>,
    y: Seq<opentide_semantics::value::Key>,
    n: nat,
)
    requires
        same_ways(a, b),
    ensures
        places(a, x, y, n) == places(b, x, y, n),
    decreases n,
{
    if 0 < n <= a.len() {
        lemma_same_places(a, b, x, y, (n - 1) as nat);
        assert(a[n - 1].dir == b[n - 1].dir);
    }
}

/// Rows stand the same in searches that are alike.
pub(crate) proof fn lemma_alike_stands(x: Search, y: Search)
    requires
        alike(x, y),
    ensures
        forall|ties: StepTies, a: Entry, b: Entry| #[trigger]
            formal::stands(x, ties, a, b) == formal::stands(y, ties, a, b),
        forall|ties: StepTies, a: Entry, b: Entry| #[trigger]
            formal::before(x, ties, a, b) == formal::before(y, ties, a, b),
{
    assert forall|ties: StepTies, a: Entry, b: Entry| #[trigger]
        formal::stands(x, ties, a, b) == formal::stands(y, ties, a, b) by {
        lemma_same_places(x.seq.order, y.seq.order, a.place, b.place, x.seq.order.len());
    }
    assert forall|ties: StepTies, a: Entry, b: Entry| #[trigger]
        formal::before(x, ties, a, b) == formal::before(y, ties, a, b) by {
        assert(formal::stands(x, ties, a, b) == formal::stands(y, ties, a, b));
    }
}

/// And a state machine reads them in the same order.
pub(crate) proof fn lemma_alike_turns(x: Search, y: Search)
    requires
        alike(x, y),
    ensures
        formal::in_turn(x) == formal::in_turn(y),
{
    lemma_alike_stands(x, y);
    assert(formal::in_turn(x) =~= formal::in_turn(y));
}

/// The same rows can fill the next slot.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_alike_extends(x: Search, y: Search, found: Found, row: Entry)
    requires
        alike(x, y),
        found.len() < x.wanted.len(),
        forall|i: int|
            0 <= i < x.wanted.len() ==> 0 <= x.slots[#[trigger] x.wanted[i]].step
                < x.seq.steps.len(),
    ensures
        formal::extends(x, found, row) == formal::extends(y, found, row),
{
    lemma_alike_stands(x, y);
    let step = x.slots[x.wanted[found.len() as int]].step;
    assert(x.seq.steps[step].within == y.seq.steps[step].within);
}

/// The same row is the earliest, or the latest.
pub(crate) proof fn lemma_alike_ends(
    x: Search,
    y: Search,
    ties: StepTies,
    found: Found,
    latest: bool,
)
    requires
        alike(x, y),
    ensures
        formal::end_of(x, ties, found, latest) == formal::end_of(y, ties, found, latest),
    decreases found.len(),
{
    lemma_alike_stands(x, y);
    if found.len() > 1 {
        lemma_alike_ends(x, y, ties, found.drop_last(), latest);
    }
}

/// The same slot is the last wanted one before another.
pub(crate) proof fn lemma_alike_wanted(x: Search, y: Search, slot: int, n: nat)
    requires
        x.wanted == y.wanted,
    ensures
        formal::wanted_before(x, slot, n) == formal::wanted_before(y, slot, n),
    decreases n,
{
    if n > 0 {
        lemma_alike_wanted(x, y, slot, (n - 1) as nat);
    }
}

/// The same is the first and the last of some rows, however ties are read.
proof fn lemma_alike_every_end(x: Search, y: Search, found: Found)
    requires
        alike(x, y),
    ensures
        forall|ties: StepTies, latest: bool| #[trigger]
            formal::end_of(x, ties, found, latest) == formal::end_of(y, ties, found, latest),
{
    assert forall|ties: StepTies, latest: bool| #[trigger]
        formal::end_of(x, ties, found, latest) == formal::end_of(y, ties, found, latest) by {
        lemma_alike_ends(x, y, ties, found, latest);
    }
}

/// The same is ruled out by `until`, or by the end of the window.
#[verifier::spinoff_prover]
proof fn lemma_alike_cut(x: Search, y: Search, found: Found)
    requires
        alike(x, y),
    ensures
        formal::cut_off(x, found) == formal::cut_off(y, found),
        formal::has_settled(x, found) == formal::has_settled(y, found),
{
    hide(formal::end_of);
    hide(formal::stands);
    lemma_alike_stands(x, y);
    lemma_alike_every_end(x, y, found);
}

/// The same rows are in the way of a slot.
#[verifier::spinoff_prover]
proof fn lemma_alike_way(x: Search, y: Search, found: Found, slot: int, row: Entry)
    requires
        alike(x, y),
        0 <= slot < x.slots.len(),
        0 <= x.slots[slot].step < x.seq.steps.len(),
    ensures
        formal::in_the_way(x, slot, found, row) == formal::in_the_way(y, slot, found, row),
{
    hide(formal::end_of);
    hide(formal::stands);
    hide(formal::wanted_before);
    lemma_alike_stands(x, y);
    lemma_alike_every_end(x, y, found);
    lemma_alike_wanted(x, y, slot, x.wanted.len());
    assert(x.seq.steps[x.slots[slot].step].ties == y.seq.steps[x.slots[slot].step].ties);
}

/// The same is ruled out by `until`, or by the end of the window, and the
/// same rows are in the way.
pub(crate) proof fn lemma_alike_rules(x: Search, y: Search, found: Found)
    requires
        alike(x, y),
        forall|i: int|
            0 <= i < x.slots.len() ==> 0 <= (#[trigger] x.slots[i]).step < x.seq.steps.len(),
    ensures
        formal::cut_off(x, found) == formal::cut_off(y, found),
        formal::has_settled(x, found) == formal::has_settled(y, found),
        forall|slot: int, row: Entry|
            0 <= slot < x.slots.len() ==> #[trigger] formal::in_the_way(x, slot, found, row)
                == formal::in_the_way(y, slot, found, row),
{
    lemma_alike_cut(x, y, found);
    assert forall|slot: int, row: Entry|
        0 <= slot < x.slots.len() implies #[trigger] formal::in_the_way(x, slot, found, row)
        == formal::in_the_way(y, slot, found, row) by {
        lemma_alike_way(x, y, found, slot, row);
    }
}

} // verus!

/// How two rows stand.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_met(*h, a),
        is_met(*h, b),
    ensures
        r == ordering(formal::stands(plain(*h), ties, met_of(a), met_of(b))),
)]
pub(crate) fn stands(h: &Hunt<'_>, ties: StepTies, a: Met<'_>, b: Met<'_>) -> Ordering {
    proof! {
        let order = plain(*h).seq.order;
        assert(runs(order, h.ways@));
        lemma_stands(order, h.ways@, met_of(a).place, met_of(b).place, order.len());
    }
    match stand_places(h.ways, &a.of.place, &b.of.place) {
        Ordering::Equal if matches!(ties, StepTies::Pick) => lengths(a.turn, b.turn),
        found => found,
    }
}

/// Whether a row comes before another.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_met(*h, a),
        is_met(*h, b),
    ensures
        r == formal::before(plain(*h), ties, met_of(a), met_of(b)),
)]
fn before(h: &Hunt<'_>, ties: StepTies, a: Met<'_>, b: Met<'_>) -> bool {
    match stands(h, ties, a, b) {
        Ordering::Less => true,
        Ordering::Equal if matches!(ties, StepTies::Together) => true,
        _ => h.reuse && a.turn == b.turn,
    }
}

/// Whether a row may follow another in steps alike.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_met(*h, a),
        is_met(*h, b),
    ensures
        r == formal::next_alike(plain(*h), met_of(a), met_of(b)),
)]
fn next_alike(h: &Hunt<'_>, a: Met<'_>, b: Met<'_>) -> bool {
    match stands(h, h.ties, a, b) {
        Ordering::Less => true,
        Ordering::Equal => matches!(h.ties, StepTies::Together) && a.turn < b.turn,
        Ordering::Greater => false,
    }
}

/// Whether two rows have one key.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_met(*h, a),
        is_met(*h, b),
    ensures
        r == (met_of(a).key == met_of(b).key),
)]
pub(crate) fn one_key(
    #[expect(unused_variables, reason = "the contract speaks of it")] h: &Hunt<'_>,
    a: Met<'_>,
    b: Met<'_>,
) -> bool {
    match (&a.of.key, &b.of.key) {
        (Some(one), Some(other)) => same_keys(one, other),
        (None, None) => a.turn == b.turn,
        _ => false,
    }
}

/// Whether two rows are near enough.
#[verus_spec(r =>
    ensures
        r == formal::near(met_of(a), met_of(b), limit_of(*limit), edge),
)]
fn near(a: Met<'_>, b: Met<'_>, limit: &Option<Value>, edge: Option<Edge>) -> bool {
    !far(&a.of.at, &b.of.at, limit, edge)
}

verus! {

/// Whether a row goes with the one found for the slot with this number.
spec fn goes_with(x: Search, found: Found, row: Entry, i: int) -> bool {
    let slot = x.slots[x.wanted[found.len() as int]];
    let step = x.seq.steps[slot.step];
    let same_step = x.slots[x.wanted[i]].step == slot.step;
    let other = found[i];
    &&& other.key == row.key
    &&& formal::near(other, row, x.seq.within, x.seq.edge)
    &&& other.who == row.who ==> x.seq.reuse && !same_step
    &&& same_step ==> formal::near(other, row, step.within, step.edge)
}

/// Whether a row stands where the next one may.
spec fn stands_next(x: Search, found: Found, row: Entry) -> bool {
    let n = found.len() as int;
    let same_step = x.slots[x.wanted[n - 1]].step == x.slots[x.wanted[n]].step;
    &&& n > 0 && x.seq.in_order ==> formal::before(x, x.seq.ties, found[n - 1], row)
    &&& n > 0 && same_step ==> formal::next_alike(x, found[n - 1], row)
}

/// Both together say whether it can fill the next slot.
#[verifier::spinoff_prover]
proof fn lemma_extends(x: Search, found: Found, row: Entry)
    ensures
        formal::extends(x, found, row) == ((forall|i: int|
            0 <= i < found.len() ==> goes_with(x, found, row, i)) && stands_next(x, found, row)),
{
    let all = forall|i: int| 0 <= i < found.len() ==> goes_with(x, found, row, i);
    if formal::extends(x, found, row) {
        assert forall|i: int| 0 <= i < found.len() implies goes_with(x, found, row, i) by {
            let other = found[i];
        }
    }
    if all {
        assert forall|i: int| 0 <= i < found.len() implies {
            let other = #[trigger] found[i];
            goes_with(x, found, row, i)
        } by {}
    }
}

} // verus!

/// Whether a row has the first one's key and is near enough to it. When it has
/// not, it cannot fill the next slot: this takes less than [`extends`], so a
/// loop over all rows of a step asks it first.
#[verus_spec(r =>
    requires
        found@.len() > 0,
        all_met(*h, found@),
        is_met(*h, row),
    ensures
        !r ==> !formal::extends(plain(*h), found_of(found@), met_of(row)),
)]
pub(crate) fn may_follow(h: &Hunt<'_>, found: &Vec<Met<'_>>, row: Met<'_>) -> bool {
    let first = found[0];
    proof! {
        lemma_extends(plain(*h), found_of(found@), met_of(row));
        assert(found_of(found@)[0] == met_of(first));
    }
    let r = one_key(h, first, row) && near(first, row, &h.within, h.edge);
    proof! {
        if !r {
            assert(!goes_with(plain(*h), found_of(found@), met_of(row), 0));
        }
    }
    r
}

/// Whether a row can fill the next slot, but for its step's `where`.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_sound(*h),
        found@.len() < h.wanted@.len(),
        all_met(*h, found@),
        is_met(*h, row),
    ensures
        r == formal::extends(plain(*h), found_of(found@), met_of(row)),
)]
pub(crate) fn extends(h: &Hunt<'_>, found: &Vec<Met<'_>>, row: Met<'_>) -> bool {
    let n = found.len();
    let step = h.slots[h.wanted[n]].step;
    let limits = &h.limits[step];
    let mut i: usize = 0;
    proof_decl! {
        let ghost x = plain(*h);
        let ghost all = found_of(found@);
        let ghost own = met_of(row);
    }
    proof! {
        lemma_extends(x, all, own);
        assert(x.wanted[n as int] == h.wanted@[n as int]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == found@.len(),
            n < h.wanted@.len(),
            is_sound(*h),
            all_met(*h, found@),
            is_met(*h, row),
            step == h.slots@[h.wanted@[n as int] as int].step,
            *limits == h.limits@[step as int],
            x == plain(*h),
            all == found_of(found@),
            own == met_of(row),
            x.wanted[n as int] == h.wanted@[n as int],
            formal::extends(x, all, own) == ((forall|i: int|
                0 <= i < all.len() ==> goes_with(x, all, own, i)) && stands_next(x, all, own)),
            forall|k: int| 0 <= k < i ==> goes_with(x, all, own, k),
        decreases n - i,
    ))]
    while i < n {
        let other = found[i];
        let same_step = h.slots[h.wanted[i]].step == step;
        proof! {
            assert(all[i as int] == met_of(other));
            assert(x.wanted[i as int] == h.wanted@[i as int]);
        }
        if !one_key(h, other, row)
            || !near(other, row, &h.within, h.edge)
            || (other.turn == row.turn && (same_step || !h.reuse))
            || (same_step && !near(other, row, &limits.within, limits.edge))
        {
            proof! { assert(!goes_with(x, all, own, i as int)); }
            return false;
        }
        i += 1;
    }
    if n == 0 {
        return true;
    }
    let last = found[n - 1];
    proof! {
        assert(all[n - 1] == met_of(last));
        assert(x.wanted[n - 1] == h.wanted@[n - 1]);
    }
    if h.slots[h.wanted[n - 1]].step == step && !next_alike(h, last, row) {
        return false;
    }
    !h.in_order || before(h, h.ties, last, row)
}

/// The earliest of some rows, or the latest.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        found@.len() > 0,
        all_met(*h, found@),
    ensures
        met_of(r) == formal::end_of(plain(*h), ties, found_of(found@), latest),
        is_met(*h, r),
)]
pub(crate) fn end_of<'a>(
    h: &Hunt<'a>,
    ties: StepTies,
    found: &Vec<Met<'a>>,
    latest: bool,
) -> Met<'a> {
    let mut best = found[0];
    let mut i: usize = 1;
    proof_decl! { let ghost all = found_of(found@); }
    proof! { assert(all.take(1)[0] == met_of(best)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < i <= found@.len(),
            all_met(*h, found@),
            is_met(*h, best),
            all == found_of(found@),
            met_of(best) == formal::end_of(plain(*h), ties, all.take(i as int), latest),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        let one = found[i];
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == met_of(one));
        }
        match stands(h, ties, one, best) {
            Ordering::Greater if latest => best = one,
            Ordering::Less if !latest => best = one,
            _ => {}
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    best
}

verus! {

/// Whether a row of `until` lies between two.
spec fn cuts(x: Search, edges: Edges, first: Entry, last: Entry, u: Entry) -> bool {
    &&& u.key == first.key
    &&& match formal::stands(x, x.seq.ties, first, u) {
        Order::Before => true,
        Order::Tied => first_in(edges),
        Order::After => false,
    }
    &&& match formal::stands(x, x.seq.ties, u, last) {
        Order::Before => true,
        Order::Tied => last_in(edges),
        Order::After => false,
    }
}

} // verus!

/// Whether a row of `until` lies between the first of some and the last.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_sound(*h),
        found@.len() > 0,
        all_met(*h, found@),
    ensures
        r == formal::cut_off(plain(*h), found_of(found@)),
)]
pub(crate) fn cut_off(h: &Hunt<'_>, found: &Vec<Met<'_>>) -> bool {
    let Some(edges) = h.edges else {
        return false;
    };
    let (first, last) = (
        end_of(h, h.ties, found, false),
        end_of(h, h.ties, found, true),
    );
    let (at_first, at_last) = (
        matches!(edges, Edges::Closed | Edges::RightOpen),
        matches!(edges, Edges::Closed | Edges::LeftOpen),
    );
    let mut i: usize = 0;
    proof_decl! { let ghost x = plain(*h); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= h.until@.len(),
            is_sound(*h),
            is_met(*h, first),
            is_met(*h, last),
            x == plain(*h),
            h.edges == Some(edges),
            at_first == first_in(edges),
            at_last == last_in(edges),
            met_of(first) == formal::end_of(x, x.seq.ties, found_of(found@), false),
            met_of(last) == formal::end_of(x, x.seq.ties, found_of(found@), true),
            forall|k: int| 0 <= k < i ==> !cuts(
                x,
                edges,
                met_of(first),
                met_of(last),
                #[trigger] x.until[k],
            ),
        decreases h.until@.len() - i,
    ))]
    while i < h.until.len() {
        let one = h.until[i];
        proof! { assert(x.until[i as int] == met_of(one)); }
        if one_key(h, one, first)
            && match stands(h, h.ties, first, one) {
                Ordering::Less => true,
                Ordering::Equal => at_first,
                Ordering::Greater => false,
            }
            && match stands(h, h.ties, one, last) {
                Ordering::Less => true,
                Ordering::Equal => at_last,
                Ordering::Greater => false,
            }
        {
            proof! { assert(cuts(x, edges, met_of(first), met_of(last), x.until[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// The place, among the wanted, of the last wanted slot before a slot, plus
/// one; 0 for none.
#[verus_spec(r =>
    ensures
        r == formal::wanted_before(plain(*h), slot as int, h.wanted@.len()) + 1,
        r <= h.wanted@.len(),
)]
pub(crate) fn wanted_to(h: &Hunt<'_>, slot: usize) -> usize {
    let mut n = h.wanted.len();
    proof_decl! { let ghost x = plain(*h); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= h.wanted@.len(),
            x == plain(*h),
            formal::wanted_before(x, slot as int, n as nat) == formal::wanted_before(
                x,
                slot as int,
                h.wanted@.len(),
            ),
        decreases n,
    ))]
    while n > 0 {
        proof! { assert(x.wanted[n - 1] == h.wanted@[n - 1]); }
        if h.wanted[n - 1] < slot {
            return n;
        }
        n -= 1;
    }
    0
}

/// Whether one of some rows is this one.
#[verus_spec(r =>
    requires
        all_met(*h, found@),
        is_met(*h, row),
    ensures
        r == exists|i: int| 0 <= i < found@.len() && (#[trigger] found_of(found@)[i]).who == met_of(row).who,
)]
fn is_among(
    #[expect(unused_variables, reason = "the contract speaks of it")] h: &Hunt<'_>,
    found: &Vec<Met<'_>>,
    row: Met<'_>,
) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            all_met(*h, found@),
            is_met(*h, row),
            forall|k: int| 0 <= k < i ==> (#[trigger] found_of(found@)[k]).who != met_of(row).who,
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof! { assert(found_of(found@)[i as int] == met_of(found@[i as int])); }
        if found[i].turn == row.turn {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a row of a forbidden slot lies where none may, but for its step's
/// `where`.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_sound(*h),
        slot < h.slots@.len(),
        0 < found@.len() <= h.wanted@.len(),
        all_met(*h, found@),
        is_met(*h, row),
        formal::wanted_before(plain(*h), slot as int, h.wanted@.len()) + 1 < found@.len()
            || found@.len() == h.wanted@.len(),
    ensures
        r == formal::in_the_way(plain(*h), slot as int, found_of(found@), met_of(row)),
)]
pub(crate) fn in_the_way(h: &Hunt<'_>, slot: usize, found: &Vec<Met<'_>>, row: Met<'_>) -> bool {
    let right = wanted_to(h, slot);
    let ties = match h.limits[h.slots[slot].step].ties {
        Some(ties) => ties,
        None => h.ties,
    };
    proof! {
        let all = found_of(found@);
        assert(all[0] == met_of(found@[0]));
        if right > 0 {
            assert(all[right - 1] == met_of(found@[right - 1]));
        }
        if right < found@.len() {
            assert(all[right as int] == met_of(found@[right as int]));
        }
    }
    if !one_key(h, row, found[0]) || is_among(h, found, row) {
        return false;
    }
    if right == 0 || right >= h.wanted.len() {
        let (first, last) = (end_of(h, ties, found, false), end_of(h, ties, found, true));
        return if right == 0 {
            before(h, ties, row, first) && near(last, row, &h.within, h.edge)
        } else {
            before(h, ties, last, row) && near(first, row, &h.within, h.edge)
        };
    }
    before(h, ties, found[right - 1], row) && before(h, ties, row, found[right])
}

/// "And `within` has passed since the first row at the end of the run's
/// window", where that is asked.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        found@.len() > 0,
        all_met(*h, found@),
    ensures
        r == formal::has_settled(plain(*h), found_of(found@)),
)]
pub(crate) fn has_settled(h: &Hunt<'_>, found: &Vec<Met<'_>>) -> bool {
    if !h.settled || h.slots.is_empty() || !h.slots[h.slots.len() - 1].forbid {
        return true;
    }
    let end = Value::Time(h.end);
    let first = end_of(h, h.ties, found, false);
    let Some(limit) = &h.within else {
        return false;
    };
    match measured(&first.of.at, &end, limit) {
        Some(away) => !matches!(against(&away, limit), Ordering::Less),
        None => false,
    }
}

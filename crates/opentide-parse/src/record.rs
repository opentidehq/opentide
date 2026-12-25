//! [`Recorder`]: the events a [`Parser`](crate::Parser) records and the
//! nodes it has open, such that the tree [`build`](crate::build) makes of
//! them never nests past [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH), whatever
//! the grammar does with its markers.
//!
//! Each open node is a `Frame`, found by the position of its start event: a
//! marker that is completed or abandoned closes every frame opened after its
//! own (a marker dropped open, a grammar's bug), and one whose frame is
//! already gone changes nothing. A frame knows `peak`, a bound on how many
//! nodes the replay will have open at any event from its start on: a new
//! node may open only below `START_CAP`, and a `precede` only when the frame
//! it wraps into stays below `TREE_BUDGET`.
//!
//! The proof counts, at each event `i`, the nodes the replay has open there
//! (`cover`): the starts it has opened by then (a forwarded start opens at
//! the head of its chain, `eff`), less the finishes, plus the frames still
//! open. Every event's count stays at most `START_CAP`, and `finish` hands
//! out events with a certificate (`certified`) of it, which `replay` reads.

use crate::{ErrorKind, Event, TokenSet};
use rowan::SyntaxKind;
use vstd::prelude::*;

/// The most nodes a grammar can have open at once, the root included: a
/// start past it is refused. Room is left for the error node a repair wraps
/// around the tree.
#[verus_verify]
pub(crate) const START_CAP: usize = 4_094;

/// No position: a refused or a dead marker, or a frame around no node.
#[verus_verify]
pub(crate) const NONE: u32 = u32::MAX;

/// An open node.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Frame {
    /// Where its start event is (a tombstone until it completes).
    pub(crate) pos: u32,
    /// The node a `precede` opened this one around, or [`NONE`].
    pub(crate) child: u32,
    /// At most how many nodes the replay has open at any event from this
    /// frame's start on (frames opened above it aside).
    pub(crate) peak: u32,
    /// Its last completed node, or [`NONE`].
    pub(crate) last: u32,
    /// At most how many nodes the replay has open at any event from where
    /// `last` opens on (frames opened above this one aside).
    pub(crate) last_peak: u32,
}

/// What [`Recorder::precede`] did.
#[verus_verify]
pub(crate) enum Precede {
    /// A node opened around the completed one, at this position.
    Opened(u32),
    /// The wrap would nest past `TREE_BUDGET`, or open past `START_CAP`.
    Full,
    /// The completed node cannot be wrapped: it is not open to it (a
    /// grammar's bug: preceded twice, or not a node of the open one).
    Refused,
}

/// The events and the open nodes of a parse.
#[verus_verify]
pub(crate) struct Recorder {
    events: Vec<Event>,
    /// The open nodes, outermost first, above one that stands for none.
    frames: Vec<Frame>,
    /// Where each event's node opens, for the starts and the open frames.
    #[cfg(verus_keep_ghost_body)]
    eff: Ghost<Seq<int>>,
}

#[verus_verify]
impl Recorder {
    /// No events, no node open, and room for `events` of them.
    #[verus_spec(r => ensures r.inv(), r.errors() == Seq::<ErrorKind>::empty())]
    pub(crate) fn with_room(events: usize) -> Self {
        proof_with! { eff: Ghost(Seq::empty()) }
        let r = Recorder {
            events: Vec::with_capacity(events),
            frames: vec![Frame {
                pos: 0,
                child: NONE,
                peak: 0,
                last: NONE,
                last_peak: 0,
            }],
        };
        proof! {
            lemma_maxpeak_zero(r.frames@, 1);
            reveal(frames_ok);
            reveal(chains_ok);
            reveal(counts_ok);
            reveal(peaks_ok);
        }
        r
    }

    /// How many nodes are open.
    #[verus_spec(r => requires self.inv())]
    pub(crate) fn open_nodes(&self) -> usize {
        self.frames.len() - 1
    }

    /// Records a token or an error: no node opens or closes.
    #[verus_spec(
        requires
            old(self).inv(),
            e is Token || e is Error,
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors() + error_of(e),
    )]
    fn push_plain(&mut self, e: Event) {
        proof! {
            lemma_plain(self.events@, self.eff@, self.frames@, e);
        }
        proof_decl! { let ghost n = self.events@.len() as int; }
        self.events.push(e);
        proof! {
            self.eff = Ghost(self.eff@.push(n));
            assert(self.events@.drop_last() =~= old(self).events@);
        }
    }

    /// Opens a node: its start event, a tombstone until it completes, at the
    /// position returned. [`NONE`] past `START_CAP` open nodes (or past
    /// `u32` events): nothing opens.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions and peaks are checked below `NONE` and `START_CAP` first"
    )]
    #[verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    pub(crate) fn start(&mut self) -> u32 {
        if self.frames.len() > START_CAP || self.events.len() >= NONE as usize {
            return NONE;
        }
        let n = self.events.len();
        let m = self.frames.len();
        proof! {
            lemma_start_frames(self.events@, self.eff@, self.frames@);
            lemma_start_chains(self.events@, self.eff@, self.frames@);
            lemma_start_peaks(self.events@, self.eff@, self.frames@);
        }
        self.events.push(Event::Tombstone);
        proof! {
            self.eff = Ghost(self.eff@.push(n as int));
            assert(self.events@.drop_last() =~= old(self).events@);
        }
        self.frames.push(Frame {
            pos: n as u32,
            child: NONE,
            peak: m as u32,
            last: NONE,
            last_peak: 0,
        });
        n as u32
    }

    /// Drops the top node: its tokens belong to the one below, and the node
    /// a `precede` opened it around is no longer forwarded to it.
    #[verus_spec(
        requires
            old(self).inv(),
            old(self).frames@.len() >= 2,
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
            final(self).frames@.len() + 1 == old(self).frames@.len(),
    )]
    fn abandon_top(&mut self) {
        proof_decl! { let ghost ev = self.events@; }
        proof_decl! { let ghost eff = self.eff@; }
        proof_decl! { let ghost fr = self.frames@; }
        proof! {
            lemma_abandon_keeps(ev, eff, fr);
            lemma_abandon_frames(ev, eff, fr);
            lemma_abandon_chains(ev, eff, fr);
            lemma_abandon_peaks(ev, eff, fr);
        }
        let Some(f) = self.frames.pop() else {
            return;
        };
        if f.child != NONE {
            let c = f.child as usize;
            let kind = match &self.events[c] {
                Event::Start { kind, .. } => Some(*kind),
                _ => None,
            };
            if let Some(kind) = kind {
                self.events.set(
                    c,
                    Event::Start {
                        kind,
                        forward_parent: None,
                    },
                );
            }
        }
        if !self.events.is_empty() && f.pos as usize == self.events.len() - 1 {
            self.events.pop();
            proof! { self.eff = Ghost(self.eff@.drop_last()); }
        }
        let t = self.frames.len() - 1;
        let g = self.frames[t];
        self.frames.set(
            t,
            Frame {
                pos: g.pos,
                child: g.child,
                peak: if g.peak >= f.peak { g.peak } else { f.peak },
                last: g.last,
                last_peak: if g.last_peak >= f.peak {
                    g.last_peak
                } else {
                    f.peak
                },
            },
        );
        proof! {
            assert(self.events@ =~= abandon_ev(ev, fr));
            lemma_abandon_errors(ev, eff, fr);
            assert(self.eff@ =~= abandon_eff(ev, eff, fr));
            assert(self.frames@ =~= popped(fr, abandoned(fr[fr.len() - 2], fr[fr.len() - 1].peak)));
        };
    }

    /// Completes the top node as `kind`, after its last event.
    #[verus_spec(
        requires
            old(self).inv(),
            old(self).frames@.len() >= 2,
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    fn complete_top(&mut self, kind: SyntaxKind) {
        proof_decl! { let ghost ev = self.events@; }
        proof_decl! { let ghost eff = self.eff@; }
        proof_decl! { let ghost fr = self.frames@; }
        proof! {
            lemma_complete_frames(ev, eff, fr, kind);
            lemma_complete_chains(ev, eff, fr, kind);
            lemma_complete_peaks(ev, eff, fr, kind);
            lemma_heads(ev, eff, fr);
            let k = fr.len() - 1;
            assert(1 <= k < fr.len());
            assert(eff_of(fr, eff, k) <= fr[k].pos < ev.len());
        }
        let Some(f) = self.frames.pop() else {
            return;
        };
        proof_decl! { let ghost n = self.events@.len() as int; }
        self.events.set(
            f.pos as usize,
            Event::Start {
                kind,
                forward_parent: None,
            },
        );
        proof_decl! { let ghost completed_ev = self.events@; }
        self.events.push(Event::Finish);
        proof! {
            self.eff = Ghost(self.eff@.push(n));
            assert(ev[f.pos as int] is Tombstone) by { reveal(frames_ok); }
            lemma_errors_ext(ev, completed_ev);
            assert(self.events@.drop_last() =~= completed_ev);
        }
        let t = self.frames.len() - 1;
        let g = self.frames[t];
        self.frames.set(
            t,
            Frame {
                pos: g.pos,
                child: g.child,
                peak: if g.peak >= f.peak { g.peak } else { f.peak },
                last: f.pos,
                last_peak: f.peak,
            },
        );
        proof! {
            assert(self.frames@ =~= popped(fr, completed(fr[fr.len() - 2], f.pos, f.peak)));
        };
    }

    /// Closes the nodes opened after the one at `pos`, a grammar's bug (a
    /// marker dropped open, or closed out of order): whether there were any.
    #[verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    fn close_above(&mut self, pos: u32) -> bool {
        let mut misused = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                self.errors() == old(self).errors(),
            decreases self.frames@.len(),
        ))]
        while self.frames.len() > 1 && self.frames[self.frames.len() - 1].pos > pos {
            self.abandon_top();
            misused = true;
        }
        misused
    }

    /// Whether the top node is the one at `pos`.
    #[verus_spec(r => requires self.inv(), ensures r ==> self.frames@.len() >= 2)]
    fn at_top(&self, pos: u32) -> bool {
        self.frames.len() > 1 && self.frames[self.frames.len() - 1].pos == pos
    }

    /// Completes the node opened at `pos` as `kind`: its position, or
    /// [`NONE`] when it is not open (a refused start, or a grammar's bug);
    /// and whether the grammar misused its markers (nodes opened after it
    /// left open, or it was not open).
    #[verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    pub(crate) fn complete(&mut self, pos: u32, kind: SyntaxKind) -> (u32, bool) {
        if pos == NONE {
            return (NONE, false);
        }
        let misused = self.close_above(pos);
        if self.at_top(pos) {
            self.complete_top(kind);
            (pos, misused)
        } else {
            (NONE, true)
        }
    }

    /// Abandons the node opened at `pos`: whether the grammar misused its
    /// markers, as [`Recorder::complete`] says.
    #[verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    pub(crate) fn abandon(&mut self, pos: u32) -> bool {
        if pos == NONE {
            return false;
        }
        let misused = self.close_above(pos);
        if self.at_top(pos) {
            self.abandon_top();
            misused
        } else {
            true
        }
    }

    /// Opens a node around the completed one at `c`, at the end: the
    /// replay opens it where `c` opens. `Full` when the nodes open from `c`
    /// on would then go past `budget` (or past `START_CAP`); `Refused` when
    /// `c` is not a completed node of the top frame that nothing wraps yet.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "positions and peaks are checked below `NONE` and `START_CAP` first"
    )]
    #[verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    pub(crate) fn precede(&mut self, c: u32, budget: usize) -> Precede {
        if c == NONE || c as usize >= self.events.len() {
            return Precede::Refused;
        }
        let m = self.frames.len();
        let top = self.frames[m - 1];
        if m > 1 && top.pos >= c {
            return Precede::Refused;
        }
        let kind = match &self.events[c as usize] {
            Event::Start {
                kind,
                forward_parent: None,
            } => *kind,
            _ => return Precede::Refused,
        };
        let b = if top.last == c {
            top.last_peak
        } else {
            top.peak
        };
        if b as usize >= budget || b as usize >= START_CAP || self.events.len() >= NONE as usize {
            return Precede::Full;
        }
        proof! {
            // No frame past `START_CAP` to check for: the top frame's peak, and its last node's,
            // is at least its depth, and `b` is one of them.
            reveal(peaks_ok);
            assert(m - 1 <= self.frames@[m - 1].peak);
            assert(self.frames@[m - 1].last != NONE ==> m <= self.frames@[m - 1].last_peak);
        }
        let n = self.events.len();
        proof_decl! { let ghost a = self.eff@[c as int]; }
        proof! {
            lemma_precede_frames(self.events@, self.eff@, self.frames@, c as int, b as int);
            lemma_precede_chains(self.events@, self.eff@, self.frames@, c as int, b as int);
            lemma_precede_peaks(self.events@, self.eff@, self.frames@, c as int, b as int);
        }
        self.events.set(
            c as usize,
            Event::Start {
                kind,
                forward_parent: Some((n - c as usize) as u32),
            },
        );
        proof_decl! { let ghost forwarded_ev = self.events@; }
        self.events.push(Event::Tombstone);
        proof! {
            self.eff = Ghost(self.eff@.push(a));
            lemma_errors_ext(old(self).events@, forwarded_ev);
            assert(self.events@.drop_last() =~= forwarded_ev);
        }
        self.frames.push(Frame {
            pos: n as u32,
            child: c,
            peak: b + 1,
            last: NONE,
            last_peak: 0,
        });
        Precede::Opened(n as u32)
    }

    /// The events, with what [`build`](crate::build)'s replay needs of them:
    /// at most `START_CAP` nodes open at any event (frames still open are
    /// left as tombstones).
    #[verus_spec(r =>
        requires
            self.inv(),
        ensures
            replayable(r@),
            errors_in(r@) == self.errors(),
    )]
    pub(crate) fn finish(self) -> Vec<Event> {
        proof_decl! { let ghost ev = self.events@; }
        proof_decl! { let ghost eff = self.eff@; }
        proof_decl! { let ghost fr = self.frames@; }
        proof! {
            reveal(chains_ok);
            reveal(counts_ok);
            reveal(peaks_ok);
            assert(bounded(ev, eff, fr, eff_of(fr, eff, 0), maxpeak(fr, 0)));
            assert forall|j: int| 0 <= j < fr.len() implies (#[trigger] fr[j]).peak <= START_CAP by {}
            lemma_maxpeak_le(fr, 0, START_CAP as int);
            assert forall|i: int| 0 <= i < ev.len() implies 0 <= #[trigger] starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i) <= START_CAP by {
                lemma_frames_bounds(fr, eff, fr.len(), i);
                assert(cover(ev, eff, fr, i) <= maxpeak(fr, 0));
            }
            reveal(certified);
            assert(certified(ev, eff, START_CAP as int));
            lemma_replayable(ev);
        }
        self.events
    }

    /// Records the next token, as `kind`.
    #[verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors(),
    )]
    pub(crate) fn token(&mut self, kind: SyntaxKind) {
        self.push_plain(Event::Token { kind });
    }

    /// Records an error.
    #[verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).errors() == old(self).errors().push(kind),
    )]
    pub(crate) fn error(
        &mut self,
        kind: ErrorKind,
        message: String,
        expected: TokenSet,
        says_expected: bool,
    ) {
        self.push_plain(Event::Error {
            kind,
            message,
            expected,
            says_expected,
        });
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The forwarded parent of a start event.
pub(crate) open spec fn fp(e: Event) -> Option<u32> {
    match e {
        Event::Start { forward_parent, .. } => forward_parent,
        _ => None,
    }
}

/// Where the start at `s` forwards to.
pub(crate) open spec fn target(ev: Seq<Event>, s: int) -> int {
    s + fp(ev[s])->Some_0 as int
}

/// The starts among the first `n` events that open at or before `i` (at
/// `eff`, the head of their chain).
pub(crate) open spec fn starts_le(ev: Seq<Event>, eff: Seq<int>, n: nat, i: int) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        starts_le(ev, eff, (n - 1) as nat, i) + if ev[n - 1] is Start && eff[n - 1] <= i {
            1int
        } else {
            0
        }
    }
}

/// The finishes among the first `n` events, at or before `i`.
pub(crate) open spec fn finishes_le(ev: Seq<Event>, n: nat, i: int) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        finishes_le(ev, (n - 1) as nat, i) + if ev[n - 1] is Finish && n - 1 <= i {
            1int
        } else {
            0
        }
    }
}

/// Where frame `k` opens: the head of its chain (0 for the bottom one, which
/// stands for no node).
pub(crate) open spec fn eff_of(fr: Seq<Frame>, eff: Seq<int>, k: int) -> int {
    if k == 0 {
        0
    } else {
        eff[fr[k].pos as int]
    }
}

/// The frames among the first `k` (the bottom one aside) that open at or
/// before `i`.
pub(crate) open spec fn frames_le(fr: Seq<Frame>, eff: Seq<int>, k: nat, i: int) -> int
    decreases k,
{
    if k <= 1 {
        0
    } else {
        frames_le(fr, eff, (k - 1) as nat, i) + if eff_of(fr, eff, k - 1) <= i {
            1int
        } else {
            0
        }
    }
}

/// The nodes open at event `i` of the replay: opened, less closed, and the
/// frames that will close later.
pub(crate) open spec fn cover(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>, i: int) -> int {
    starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i) + frames_le(fr, eff, fr.len(), i)
}

/// The larger of two.
pub(crate) open spec fn max(a: int, b: int) -> int {
    if a >= b {
        a
    } else {
        b
    }
}

/// The largest peak of the frames from `k` on.
pub(crate) open spec fn maxpeak(fr: Seq<Frame>, k: int) -> int
    decreases fr.len() - k,
{
    if k < 0 || k >= fr.len() {
        0
    } else {
        let rest = maxpeak(fr, k + 1);
        if fr[k].peak as int >= rest {
            fr[k].peak as int
        } else {
            rest
        }
    }
}

/// The events' chains as `replay` follows them: each start opens at the head
/// of its chain (`eff`, a start that opens where it is); a forwarded parent
/// is a later start of the same chain, or a tombstone; every start that
/// opens before its own event is forwarded to by exactly one start; and at
/// every event at most `cap` nodes are open, and never fewer than none.
#[verifier::opaque]
pub(crate) open spec fn certified(ev: Seq<Event>, eff: Seq<int>, cap: int) -> bool {
    &&& eff.len() == ev.len()
    &&& forall|s: int|
        0 <= s < ev.len() && (#[trigger] ev[s]) is Start ==> {
            &&& 0 <= eff[s] <= s
            &&& ev[eff[s]] is Start
            &&& eff[eff[s]] == eff[s]
        }
    &&& forall|s: int|
        0 <= s < ev.len() && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some ==> {
            let t = target(ev, s);
            &&& s < t < ev.len()
            &&& ev[t] is Start ==> eff[t] == eff[s] && eff[t] < t
            &&& ev[t] is Start || ev[t] is Tombstone
        }
    &&& forall|t: int|
        0 <= t < ev.len() && (#[trigger] ev[t]) is Start && eff[t] < t ==> exists|s: int|
            0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s) == t
    &&& forall|s1: int, s2: int|
        0 <= s1 < ev.len() && 0 <= s2 < ev.len() && (#[trigger] ev[s1]) is Start && (
        #[trigger] ev[s2]) is Start && fp(ev[s1]) is Some && fp(ev[s2]) is Some && target(ev, s1)
            == target(ev, s2) ==> s1 == s2
    &&& forall|i: int|
        0 <= i < ev.len() ==> 0 <= #[trigger] starts_le(ev, eff, ev.len(), i) - finishes_le(
            ev,
            ev.len(),
            i,
        ) <= cap
}

/// The counts read only the first `n` events.
pub(crate) proof fn lemma_starts_ext(
    ev1: Seq<Event>,
    eff1: Seq<int>,
    ev2: Seq<Event>,
    eff2: Seq<int>,
    n: nat,
    i: int,
)
    requires
        n <= ev1.len(),
        n <= ev2.len(),
        n <= eff1.len(),
        n <= eff2.len(),
        forall|j: int|
            0 <= j < n ==> ((#[trigger] ev1[j]) is Start) == (ev2[j] is Start) && (ev1[j] is Start
                ==> eff1[j] == eff2[j]),
    ensures
        starts_le(ev1, eff1, n, i) == starts_le(ev2, eff2, n, i),
    decreases n,
{
    if n > 0 {
        lemma_starts_ext(ev1, eff1, ev2, eff2, (n - 1) as nat, i);
    }
}

/// The counts read only the first `n` events.
pub(crate) proof fn lemma_finishes_ext(ev1: Seq<Event>, ev2: Seq<Event>, n: nat, i: int)
    requires
        n <= ev1.len(),
        n <= ev2.len(),
        forall|j: int| 0 <= j < n ==> ((#[trigger] ev1[j]) is Finish) == (ev2[j] is Finish),
    ensures
        finishes_le(ev1, n, i) == finishes_le(ev2, n, i),
    decreases n,
{
    if n > 0 {
        lemma_finishes_ext(ev1, ev2, (n - 1) as nat, i);
    }
}

/// A tombstone made a start: one more start, where it opens.
pub(crate) proof fn lemma_starts_set(
    ev: Seq<Event>,
    eff: Seq<int>,
    p: int,
    e: Event,
    n: nat,
    i: int,
)
    requires
        0 <= p < n <= ev.len(),
        n <= eff.len(),
        !(ev[p] is Start),
        e is Start,
    ensures
        starts_le(ev.update(p, e), eff, n, i) == starts_le(ev, eff, n, i) + if eff[p] <= i {
            1int
        } else {
            0
        },
    decreases n,
{
    if n - 1 == p {
        lemma_starts_ext(ev.update(p, e), eff, ev, eff, (n - 1) as nat, i);
    } else {
        lemma_starts_set(ev, eff, p, e, (n - 1) as nat, i);
    }
}

/// Finishes stay as they are when a non-finish becomes another non-finish.
pub(crate) proof fn lemma_finishes_set(ev: Seq<Event>, p: int, e: Event, n: nat, i: int)
    requires
        0 <= p < ev.len(),
        n <= ev.len(),
        !(ev[p] is Finish),
        !(e is Finish),
    ensures
        finishes_le(ev.update(p, e), n, i) == finishes_le(ev, n, i),
{
    lemma_finishes_ext(ev.update(p, e), ev, n, i);
}

/// The frame counts read only the frames' positions.
pub(crate) proof fn lemma_frames_ext(
    fr1: Seq<Frame>,
    eff1: Seq<int>,
    fr2: Seq<Frame>,
    eff2: Seq<int>,
    k: nat,
    i: int,
)
    requires
        k <= fr1.len(),
        k <= fr2.len(),
        forall|j: int| 1 <= j < k ==> #[trigger] eff_of(fr1, eff1, j) == eff_of(fr2, eff2, j),
    ensures
        frames_le(fr1, eff1, k, i) == frames_le(fr2, eff2, k, i),
    decreases k,
{
    if k > 1 {
        lemma_frames_ext(fr1, eff1, fr2, eff2, (k - 1) as nat, i);
    }
}

/// A frame count is between 0 and the frames counted.
pub(crate) proof fn lemma_frames_bounds(fr: Seq<Frame>, eff: Seq<int>, k: nat, i: int)
    ensures
        0 <= frames_le(fr, eff, k, i),
        k >= 1 ==> frames_le(fr, eff, k, i) <= k - 1,
    decreases k,
{
    if k > 1 {
        lemma_frames_bounds(fr, eff, (k - 1) as nat, i);
    }
}

/// Every frame from `k` on opens at or before `i`: all of them count.
pub(crate) proof fn lemma_frames_all(fr: Seq<Frame>, eff: Seq<int>, k: nat, i: int)
    requires
        k <= fr.len(),
        forall|j: int| 1 <= j < k ==> #[trigger] eff_of(fr, eff, j) <= i,
    ensures
        k >= 1 ==> frames_le(fr, eff, k, i) == k - 1,
    decreases k,
{
    if k > 1 {
        lemma_frames_all(fr, eff, (k - 1) as nat, i);
    }
}

/// The largest peak from `k` on is at least frame `j`'s, for `j` from `k` on.
pub(crate) proof fn lemma_maxpeak_ge(fr: Seq<Frame>, k: int, j: int)
    requires
        0 <= k <= j < fr.len(),
    ensures
        fr[j].peak <= maxpeak(fr, k),
    decreases j - k,
{
    if k < j {
        lemma_maxpeak_ge(fr, k + 1, j);
    }
}

/// The largest peak from `k` on falls as `k` grows, and is not negative.
pub(crate) proof fn lemma_maxpeak_mono(fr: Seq<Frame>, k: int, j: int)
    requires
        0 <= k <= j,
    ensures
        maxpeak(fr, j) <= maxpeak(fr, k),
        maxpeak(fr, j) >= 0,
    decreases j - k,
{
    if k < j {
        lemma_maxpeak_mono(fr, k + 1, j);
    }
}

/// Past the frames, no peak.
pub(crate) proof fn lemma_maxpeak_zero(fr: Seq<Frame>, k: int)
    requires
        k >= fr.len(),
    ensures
        maxpeak(fr, k) == 0,
{
}

/// Peaks at most `cap` give a largest one at most `cap`.
pub(crate) proof fn lemma_maxpeak_le(fr: Seq<Frame>, k: int, cap: int)
    requires
        cap >= 0,
        forall|j: int| 0 <= j < fr.len() ==> (#[trigger] fr[j]).peak <= cap,
    ensures
        maxpeak(fr, k) <= cap,
    decreases fr.len() - k,
{
    if 0 <= k < fr.len() {
        lemma_maxpeak_le(fr, k + 1, cap);
    }
}

/// The same peaks from `k` on, the same largest.
pub(crate) proof fn lemma_maxpeak_ext(fr1: Seq<Frame>, fr2: Seq<Frame>, k: int)
    requires
        0 <= k,
        fr1.len() == fr2.len(),
        forall|j: int| k <= j < fr1.len() ==> (#[trigger] fr1[j]).peak == fr2[j].peak,
    ensures
        maxpeak(fr1, k) == maxpeak(fr2, k),
    decreases fr1.len() - k,
{
    if k < fr1.len() {
        lemma_maxpeak_ext(fr1, fr2, k + 1);
    }
}

/// One more frame on top: the largest peak below takes it in.
pub(crate) proof fn lemma_maxpeak_push(fr: Seq<Frame>, f: Frame, k: int)
    requires
        0 <= k <= fr.len(),
    ensures
        maxpeak(fr.push(f), k) == max(maxpeak(fr, k), f.peak as int),
    decreases fr.len() - k,
{
    if k == fr.len() {
        lemma_maxpeak_zero(fr.push(f), k + 1);
        lemma_maxpeak_zero(fr, k);
    } else {
        lemma_maxpeak_push(fr, f, k + 1);
        lemma_maxpeak_mono(fr, k + 1, k + 1);
    }
}

/// The top frame dropped and the one below raised to its peak: no largest
/// peak below falls.
pub(crate) proof fn lemma_maxpeak_pop(fr: Seq<Frame>, g: Frame, k: int)
    requires
        fr.len() >= 2,
        0 <= k < fr.len() - 1,
        g.peak as int >= fr[fr.len() - 2].peak as int,
        g.peak as int >= fr[fr.len() - 1].peak as int,
    ensures
        maxpeak(fr.drop_last().update(fr.len() - 2, g), k) >= maxpeak(fr, k),
    decreases fr.len() - k,
{
    let fr2 = fr.drop_last().update(fr.len() - 2, g);
    if k == fr.len() - 2 {
        lemma_maxpeak_zero(fr2, k + 1);
        lemma_maxpeak_zero(fr, k + 2);
        assert(fr2[k] == g);
        assert(maxpeak(fr2, k) == g.peak as int);
        assert(maxpeak(fr, k + 1) == fr[k + 1].peak as int);
    } else {
        assert(fr2[k] == fr[k]);
        lemma_maxpeak_pop(fr, g, k + 1);
    }
}

/// The starts among the first `n` events.
pub(crate) open spec fn count_starts(ev: Seq<Event>, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        count_starts(ev, (n - 1) as nat) + if ev[n - 1] is Start {
            1int
        } else {
            0
        }
    }
}

/// The finishes among the first `n` events.
pub(crate) open spec fn count_finishes(ev: Seq<Event>, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        count_finishes(ev, (n - 1) as nat) + if ev[n - 1] is Finish {
            1int
        } else {
            0
        }
    }
}

/// At or past the last of `n` events, every start and finish among them
/// counts (a start opens at or before its event).
pub(crate) proof fn lemma_le_all(ev: Seq<Event>, eff: Seq<int>, n: nat, i: int)
    requires
        n <= ev.len(),
        n <= eff.len(),
        i >= n - 1,
        forall|s: int| 0 <= s < n && (#[trigger] ev[s]) is Start ==> eff[s] <= s,
    ensures
        starts_le(ev, eff, n, i) == count_starts(ev, n),
        finishes_le(ev, n, i) == count_finishes(ev, n),
    decreases n,
{
    if n > 0 {
        lemma_le_all(ev, eff, (n - 1) as nat, i);
    }
}

/// One more event: counted where it opens or is.
pub(crate) proof fn lemma_counts_push(ev: Seq<Event>, eff: Seq<int>, e: Event, x: int, i: int)
    requires
        eff.len() == ev.len(),
    ensures
        starts_le(ev.push(e), eff.push(x), ev.len() + 1, i) == starts_le(ev, eff, ev.len(), i)
            + if e is Start && x <= i {
            1int
        } else {
            0
        },
        finishes_le(ev.push(e), ev.len() + 1, i) == finishes_le(ev, ev.len(), i) + if e is Finish
            && ev.len() <= i {
            1int
        } else {
            0
        },
        count_starts(ev.push(e), ev.len() + 1) == count_starts(ev, ev.len()) + if e is Start {
            1int
        } else {
            0
        },
        count_finishes(ev.push(e), ev.len() + 1) == count_finishes(ev, ev.len()) + if e is Finish {
            1int
        } else {
            0
        },
{
    lemma_starts_ext(ev.push(e), eff.push(x), ev, eff, ev.len(), i);
    lemma_finishes_ext(ev.push(e), ev, ev.len(), i);
    lemma_count_ext(ev.push(e), ev, ev.len());
}

/// The totals read only the first `n` events.
pub(crate) proof fn lemma_count_ext(ev1: Seq<Event>, ev2: Seq<Event>, n: nat)
    requires
        n <= ev1.len(),
        n <= ev2.len(),
        forall|j: int|
            0 <= j < n ==> ((#[trigger] ev1[j]) is Start) == (ev2[j] is Start) && (ev1[j] is Finish)
                == (ev2[j] is Finish),
    ensures
        count_starts(ev1, n) == count_starts(ev2, n),
        count_finishes(ev1, n) == count_finishes(ev2, n),
    decreases n,
{
    if n > 0 {
        lemma_count_ext(ev1, ev2, (n - 1) as nat);
    }
}

/// A non-start made a start: one more start in the totals.
pub(crate) proof fn lemma_count_set(ev: Seq<Event>, p: int, e: Event, n: nat)
    requires
        0 <= p < n <= ev.len(),
        !(ev[p] is Start),
        !(ev[p] is Finish),
        e is Start,
    ensures
        count_starts(ev.update(p, e), n) == count_starts(ev, n) + 1,
        count_finishes(ev.update(p, e), n) == count_finishes(ev, n),
    decreases n,
{
    if n - 1 == p {
        lemma_count_ext(ev.update(p, e), ev, (n - 1) as nat);
    } else {
        lemma_count_set(ev, p, e, (n - 1) as nat);
    }
}

/// One more frame: counted where it opens.
pub(crate) proof fn lemma_frames_push(fr: Seq<Frame>, eff: Seq<int>, f: Frame, i: int)
    requires
        fr.len() >= 1,
    ensures
        frames_le(fr.push(f), eff, fr.len() + 1, i) == frames_le(fr, eff, fr.len(), i)
            + if eff[f.pos as int] <= i {
            1int
        } else {
            0
        },
{
    assert(eff_of(fr.push(f), eff, fr.len() as int) == eff[f.pos as int]);
    assert forall|j: int| 1 <= j < fr.len() implies #[trigger] eff_of(fr.push(f), eff, j) == eff_of(
        fr,
        eff,
        j,
    ) by {
        assert(fr.push(f)[j] == fr[j]);
    }
    lemma_frames_ext(fr.push(f), eff, fr, eff, fr.len(), i);
}

/// At every event from `from` on, at most `b` nodes open.
pub(crate) open spec fn bounded(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    from: int,
    b: int,
) -> bool {
    forall|i: int| from <= i < ev.len() ==> #[trigger] cover(ev, eff, fr, i) <= b
}

/// A bound carried over to new events and frames: below `a` the count did
/// not grow, from `a` on (and on the new events) it is at most `top`.
pub(crate) proof fn lemma_bounded(
    ev1: Seq<Event>,
    eff1: Seq<int>,
    fr1: Seq<Frame>,
    ev2: Seq<Event>,
    eff2: Seq<int>,
    fr2: Seq<Frame>,
    from: int,
    b1: int,
    b2: int,
    a: int,
    top: int,
)
    requires
        bounded(ev1, eff1, fr1, from, b1),
        b1 <= b2,
        top <= b2,
        forall|i: int|
            from <= i < ev2.len() ==> if i < a && i < ev1.len() {
                cover(ev2, eff2, fr2, i) <= cover(ev1, eff1, fr1, i)
            } else {
                cover(ev2, eff2, fr2, i) <= top
            },
    ensures
        bounded(ev2, eff2, fr2, from, b2),
{
    assert forall|i: int| from <= i < ev2.len() implies #[trigger] cover(ev2, eff2, fr2, i)
        <= b2 by {
        if i < a && i < ev1.len() {
            assert(cover(ev1, eff1, fr1, i) <= b1);
        }
    }
}

/// At or past the last event, with as many finishes as starts, only the
/// frames are open.
pub(crate) proof fn lemma_cover_end(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>, i: int)
    requires
        eff.len() == ev.len(),
        fr.len() >= 1,
        i >= ev.len() - 1,
        count_starts(ev, ev.len()) == count_finishes(ev, ev.len()),
        forall|s: int| 0 <= s < ev.len() && (#[trigger] ev[s]) is Start ==> eff[s] <= s,
        forall|k: int| 1 <= k < fr.len() ==> #[trigger] eff_of(fr, eff, k) <= i,
    ensures
        cover(ev, eff, fr, i) == fr.len() - 1,
        starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i) == 0,
{
    lemma_le_all(ev, eff, ev.len(), i);
    lemma_frames_all(fr, eff, fr.len(), i);
}

/// The open frames: each a tombstone whose node opens at the head of its
/// chain, in order, and no later start opens before a frame does.
#[verifier::opaque]
pub(crate) open spec fn frames_ok(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>) -> bool {
    &&& forall|k: int|
        1 <= k < fr.len() ==> {
            let p = (#[trigger] fr[k]).pos as int;
            &&& p < ev.len()
            &&& ev[p] is Tombstone
            &&& 0 <= eff[p] <= p
            &&& eff[p] < p ==> ev[eff[p]] is Start && eff[eff[p]] == eff[p]
            &&& fr[k].child == NONE ==> eff[p] == p
            &&& fr[k].child != NONE ==> {
                let c = fr[k].child as int;
                &&& c < p
                &&& ev[c] is Start
                &&& fp(ev[c]) == Some((p - c) as u32)
                &&& eff[c] == eff[p]
                &&& eff[p] < p
            }
        }
    &&& forall|j: int, k: int|
        1 <= j < k < fr.len() ==> (#[trigger] fr[j]).pos < (#[trigger] fr[k]).pos
    &&& forall|j: int, k: int|
        0 <= j < k < fr.len() ==> #[trigger] eff_of(fr, eff, j) <= #[trigger] eff_of(fr, eff, k)
    &&& forall|k: int, s: int|
        1 <= k < fr.len() && 0 <= s < ev.len() && (#[trigger] fr[k]).pos < s && (
        #[trigger] ev[s]) is Start ==> eff[s] >= eff_of(fr, eff, k)
}

/// The chains: each start opens at a head; a forwarded parent is a later
/// start of the chain, or an open frame's tombstone; a start that opens
/// before its event is forwarded to, by exactly one start.
#[verifier::opaque]
pub(crate) open spec fn chains_ok(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>) -> bool {
    &&& forall|s: int|
        0 <= s < ev.len() && (#[trigger] ev[s]) is Start ==> {
            &&& 0 <= eff[s] <= s
            &&& ev[eff[s]] is Start
            &&& eff[eff[s]] == eff[s]
        }
    &&& forall|s: int|
        0 <= s < ev.len() && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some ==> {
            let t = target(ev, s);
            &&& s < t < ev.len()
            &&& ev[t] is Start ==> eff[t] == eff[s] && eff[t] < t
            &&& ev[t] is Start || ev[t] is Tombstone
            &&& ev[t] is Tombstone ==> exists|k: int|
                1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s
        }
    &&& forall|t: int|
        0 <= t < ev.len() && (#[trigger] ev[t]) is Start && eff[t] < t ==> exists|s: int|
            0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s) == t
    &&& forall|s1: int, s2: int|
        0 <= s1 < ev.len() && 0 <= s2 < ev.len() && (#[trigger] ev[s1]) is Start && (
        #[trigger] ev[s2]) is Start && fp(ev[s1]) is Some && fp(ev[s2]) is Some && target(ev, s1)
            == target(ev, s2) ==> s1 == s2
}

/// As many finishes as starts, and never more up to any event.
#[verifier::opaque]
pub(crate) open spec fn counts_ok(ev: Seq<Event>, eff: Seq<int>) -> bool {
    &&& count_starts(ev, ev.len()) == count_finishes(ev, ev.len())
    &&& forall|i: int|
        0 <= i < ev.len() ==> 0 <= #[trigger] starts_le(ev, eff, ev.len(), i) - finishes_le(
            ev,
            ev.len(),
            i,
        )
}

/// The peaks: each frame's bounds the nodes open from where it opens on,
/// and its last node's from where that one opens on.
#[verifier::opaque]
pub(crate) open spec fn peaks_ok(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>) -> bool {
    forall|k: int|
        0 <= k < fr.len() ==> {
            &&& k <= (#[trigger] fr[k]).peak <= START_CAP
            &&& fr[k].last_peak <= fr[k].peak
            &&& fr[k].last != NONE ==> {
                let l = fr[k].last as int;
                &&& l < ev.len()
                &&& k + 1 <= fr[k].last_peak
                &&& ev[l] is Start
                &&& k > 0 ==> fr[k].pos < l
                &&& bounded(ev, eff, fr, eff[l], max(fr[k].last_peak as int, maxpeak(fr, k + 1)))
            }
            &&& bounded(ev, eff, fr, eff_of(fr, eff, k), maxpeak(fr, k))
        }
}

/// The recorder's invariant, on its events, their heads and its frames.
pub(crate) open spec fn wf(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>) -> bool {
    &&& 1 <= fr.len() <= START_CAP + 1
    &&& eff.len() == ev.len()
    &&& frames_ok(ev, eff, fr)
    &&& chains_ok(ev, eff, fr)
    &&& counts_ok(ev, eff)
    &&& peaks_ok(ev, eff, fr)
}

/// A token or an error recorded: the frames and chains stay as they are.
pub(crate) proof fn lemma_plain_shape(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>, e: Event)
    requires
        eff.len() == ev.len(),
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
        e is Token || e is Error,
    ensures
        frames_ok(ev.push(e), eff.push(ev.len() as int), fr),
        chains_ok(ev.push(e), eff.push(ev.len() as int), fr),
{
    let n = ev.len() as int;
    let ev2 = ev.push(e);
    let eff2 = eff.push(n);
    reveal(frames_ok);
    reveal(chains_ok);
    assert forall|k: int| 0 <= k < fr.len() implies #[trigger] eff_of(fr, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) by {}
    assert(frames_ok(ev2, eff2, fr)) by {
        assert forall|k: int, s: int|
            1 <= k < fr.len() && 0 <= s < ev2.len() && (#[trigger] fr[k]).pos < s && (
            #[trigger] ev2[s]) is Start implies eff2[s] >= eff_of(fr, eff2, k) by {
            assert(ev2[s] == ev[s]);
        }
    }
    assert(chains_ok(ev2, eff2, fr)) by {
        assert forall|s: int|
            0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some implies {
            let t = target(ev2, s);
            &&& s < t < ev2.len()
            &&& ev2[t] is Start ==> eff2[t] == eff2[s] && eff2[t] < t
            &&& ev2[t] is Start || ev2[t] is Tombstone
            &&& ev2[t] is Tombstone ==> exists|k: int|
                1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s
        } by {
            assert(ev2[s] == ev[s]);
            assert(target(ev2, s) == target(ev, s));
        }
        assert forall|t: int|
            0 <= t < ev2.len() && (#[trigger] ev2[t]) is Start && eff2[t] < t implies exists|s: int|

            0 <= s < t && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some && target(ev2, s)
                == t by {
            assert(ev2[t] == ev[t]);
            let s = choose|s: int|
                0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s)
                    == t;
            assert(ev2[s] == ev[s]);
        }
    }
}

/// The starts open at or before their event, and frames at or before theirs.
pub(crate) proof fn lemma_heads(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        forall|s: int| 0 <= s < ev.len() && (#[trigger] ev[s]) is Start ==> 0 <= eff[s] <= s,
        forall|k: int| 1 <= k < fr.len() ==> #[trigger] eff_of(fr, eff, k) <= fr[k].pos < ev.len(),
        forall|k: int| 1 <= k < fr.len() ==> 0 <= #[trigger] eff_of(fr, eff, k),
{
    reveal(frames_ok);
    reveal(chains_ok);
}

/// A token or an error recorded: the counts and the peaks hold, the new
/// event under every frame.
pub(crate) proof fn lemma_plain_peaks(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>, e: Event)
    requires
        wf(ev, eff, fr),
        e is Token || e is Error,
    ensures
        counts_ok(ev.push(e), eff.push(ev.len() as int)),
        peaks_ok(ev.push(e), eff.push(ev.len() as int), fr),
{
    let n = ev.len() as int;
    let ev2 = ev.push(e);
    let eff2 = eff.push(n);
    let m = fr.len() as int;
    lemma_heads(ev, eff, fr);
    assert forall|k: int| 0 <= k < m implies #[trigger] eff_of(fr, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) by {}
    reveal(counts_ok);
    lemma_counts_push(ev, eff, e, n, n);
    assert forall|i: int| 0 <= i <= n implies (i < n ==> #[trigger] cover(ev2, eff2, fr, i)
        == cover(ev, eff, fr, i)) && (i == n ==> cover(ev2, eff2, fr, i) == m - 1) by {
        lemma_counts_push(ev, eff, e, n, i);
        lemma_frames_ext(fr, eff2, fr, eff, fr.len(), i);
        if i == n {
            lemma_cover_end(ev2, eff2, fr, i);
        }
    }
    assert(counts_ok(ev2, eff2)) by {
        assert forall|i: int| 0 <= i < ev2.len() implies 0 <= #[trigger] starts_le(
            ev2,
            eff2,
            ev2.len(),
            i,
        ) - finishes_le(ev2, ev2.len(), i) by {
            lemma_counts_push(ev, eff, e, n, i);
            if i == n {
                lemma_cover_end(ev2, eff2, fr, i);
            } else {
                assert(0 <= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i));
            }
        }
    }
    reveal(peaks_ok);
    assert forall|k: int| 0 <= k < m implies {
        &&& k <= (#[trigger] fr[k]).peak <= START_CAP
        &&& fr[k].last_peak <= fr[k].peak
        &&& fr[k].last != NONE ==> {
            let l = fr[k].last as int;
            &&& l < ev2.len()
            &&& k + 1 <= fr[k].last_peak
            &&& ev2[l] is Start
            &&& k > 0 ==> fr[k].pos < l
            &&& bounded(ev2, eff2, fr, eff2[l], max(fr[k].last_peak as int, maxpeak(fr, k + 1)))
        }
        &&& bounded(ev2, eff2, fr, eff_of(fr, eff2, k), maxpeak(fr, k))
    } by {
        lemma_maxpeak_ge(fr, k, m - 1);
        lemma_bounded(
            ev,
            eff,
            fr,
            ev2,
            eff2,
            fr,
            eff_of(fr, eff, k),
            maxpeak(fr, k),
            maxpeak(fr, k),
            n,
            m - 1,
        );
        if fr[k].last != NONE {
            let l = fr[k].last as int;
            assert(ev2[l] == ev[l]);
            if k + 1 < m {
                lemma_maxpeak_ge(fr, k + 1, m - 1);
            }
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr,
                eff[l],
                max(fr[k].last_peak as int, maxpeak(fr, k + 1)),
                max(fr[k].last_peak as int, maxpeak(fr, k + 1)),
                n,
                m - 1,
            );
        }
    }
}

/// A token or an error recorded.
pub(crate) proof fn lemma_plain(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>, e: Event)
    requires
        wf(ev, eff, fr),
        e is Token || e is Error,
    ensures
        wf(ev.push(e), eff.push(ev.len() as int), fr),
{
    lemma_plain_shape(ev, eff, fr, e);
    lemma_plain_peaks(ev, eff, fr, e);
}

/// The frame a start opens: a tombstone at the end, under `peak` the frames.
pub(crate) open spec fn opened(n: int, m: int) -> Frame {
    Frame { pos: n as u32, child: NONE, peak: m as u32, last: NONE, last_peak: 0 }
}

/// A start recorded: the frames and chains hold with its frame on top.
pub(crate) proof fn lemma_start_frames(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        eff.len() == ev.len(),
        fr.len() >= 1,
        ev.len() < NONE,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        frames_ok(
            ev.push(Event::Tombstone),
            eff.push(ev.len() as int),
            fr.push(opened(ev.len() as int, fr.len() as int)),
        ),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let ev2 = ev.push(Event::Tombstone);
    let eff2 = eff.push(n);
    let f = opened(n, m);
    let fr2 = fr.push(f);
    lemma_heads(ev, eff, fr);
    reveal(frames_ok);
    reveal(chains_ok);
    assert forall|k: int| 0 <= k < m implies #[trigger] eff_of(fr2, eff2, k) == eff_of(fr, eff, k)
        && fr2[k] == fr[k] by {}
    assert(eff_of(fr2, eff2, m) == n);
    assert(frames_ok(ev2, eff2, fr2)) by {
        assert forall|k: int| 1 <= k < fr2.len() implies {
            let p = (#[trigger] fr2[k]).pos as int;
            &&& p < ev2.len()
            &&& ev2[p] is Tombstone
            &&& 0 <= eff2[p] <= p
            &&& eff2[p] < p ==> ev2[eff2[p]] is Start && eff2[eff2[p]] == eff2[p]
            &&& fr2[k].child == NONE ==> eff2[p] == p
            &&& fr2[k].child != NONE ==> {
                let c = fr2[k].child as int;
                &&& c < p
                &&& ev2[c] is Start
                &&& fp(ev2[c]) == Some((p - c) as u32)
                &&& eff2[c] == eff2[p]
                &&& eff2[p] < p
            }
        } by {
            if k < m {
                let p = fr[k].pos as int;
                assert(ev2[p] == ev[p]);
                if eff[p] < p {
                    assert(ev2[eff[p]] == ev[eff[p]]);
                }
                if fr[k].child != NONE {
                    assert(ev2[fr[k].child as int] == ev[fr[k].child as int]);
                }
            }
        }
        assert forall|j: int, k: int| 1 <= j < k < fr2.len() implies (#[trigger] fr2[j]).pos < (
        #[trigger] fr2[k]).pos by {
            if k == m {
                assert(fr[j].pos < n);
            }
        }
        assert forall|j: int, k: int| 0 <= j < k < fr2.len() implies #[trigger] eff_of(fr2, eff2, j)
            <= #[trigger] eff_of(fr2, eff2, k) by {
            if k == m && j > 0 {
                assert(eff_of(fr, eff, j) <= fr[j].pos);
            }
        }
        assert forall|k: int, s: int|
            1 <= k < fr2.len() && 0 <= s < ev2.len() && (#[trigger] fr2[k]).pos < s && (
            #[trigger] ev2[s]) is Start implies eff2[s] >= eff_of(fr2, eff2, k) by {
            assert(ev2[s] == ev[s]);
        }
    }
}

/// A start recorded: the frames and chains hold with its frame on top.
pub(crate) proof fn lemma_start_chains(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        eff.len() == ev.len(),
        fr.len() >= 1,
        ev.len() < NONE,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        chains_ok(
            ev.push(Event::Tombstone),
            eff.push(ev.len() as int),
            fr.push(opened(ev.len() as int, fr.len() as int)),
        ),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let ev2 = ev.push(Event::Tombstone);
    let eff2 = eff.push(n);
    let f = opened(n, m);
    let fr2 = fr.push(f);
    lemma_heads(ev, eff, fr);
    reveal(frames_ok);
    reveal(chains_ok);
    assert forall|k: int| 0 <= k < m implies #[trigger] eff_of(fr2, eff2, k) == eff_of(fr, eff, k)
        && fr2[k] == fr[k] by {}
    assert(eff_of(fr2, eff2, m) == n);
    assert(chains_ok(ev2, eff2, fr2)) by {
        assert forall|s: int| 0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start implies {
            &&& 0 <= eff2[s] <= s
            &&& ev2[eff2[s]] is Start
            &&& eff2[eff2[s]] == eff2[s]
        } by {
            assert(ev2[s] == ev[s]);
            assert(ev2[eff[s]] == ev[eff[s]]);
        }
        assert forall|s: int|
            0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some implies {
            let t = target(ev2, s);
            &&& s < t < ev2.len()
            &&& ev2[t] is Start ==> eff2[t] == eff2[s] && eff2[t] < t
            &&& ev2[t] is Start || ev2[t] is Tombstone
            &&& ev2[t] is Tombstone ==> exists|k: int|
                1 <= k < fr2.len() && (#[trigger] fr2[k]).pos == t && fr2[k].child == s
        } by {
            assert(ev2[s] == ev[s]);
            let t = target(ev, s);
            assert(target(ev2, s) == t);
            assert(ev2[t] == ev[t]);
            if ev[t] is Tombstone {
                let k = choose|k: int|
                    1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s;
                assert(fr2[k] == fr[k]);
            }
        }
        assert forall|t: int|
            0 <= t < ev2.len() && (#[trigger] ev2[t]) is Start && eff2[t] < t implies exists|s: int|

            0 <= s < t && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some && target(ev2, s)
                == t by {
            assert(ev2[t] == ev[t]);
            let s = choose|s: int|
                0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s)
                    == t;
            assert(ev2[s] == ev[s]);
        }
        assert forall|s1: int, s2: int|
            0 <= s1 < ev2.len() && 0 <= s2 < ev2.len() && (#[trigger] ev2[s1]) is Start && (
            #[trigger] ev2[s2]) is Start && fp(ev2[s1]) is Some && fp(ev2[s2]) is Some && target(
                ev2,
                s1,
            ) == target(ev2, s2) implies s1 == s2 by {
            assert(ev2[s1] == ev[s1]);
            assert(ev2[s2] == ev[s2]);
        }
    }
}

/// A start recorded: the counts and the peaks hold, its frame's peak the
/// frames below it.
pub(crate) proof fn lemma_start_peaks(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        wf(ev, eff, fr),
        fr.len() <= START_CAP,
        ev.len() < NONE,
    ensures
        counts_ok(ev.push(Event::Tombstone), eff.push(ev.len() as int)),
        peaks_ok(
            ev.push(Event::Tombstone),
            eff.push(ev.len() as int),
            fr.push(opened(ev.len() as int, fr.len() as int)),
        ),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let e = Event::Tombstone;
    let ev2 = ev.push(e);
    let eff2 = eff.push(n);
    let f = opened(n, m);
    let fr2 = fr.push(f);
    lemma_heads(ev, eff, fr);
    assert forall|k: int| 0 <= k < m implies #[trigger] eff_of(fr2, eff2, k) == eff_of(fr, eff, k)
        && fr2[k] == fr[k] by {}
    assert(eff_of(fr2, eff2, m) == n);
    reveal(counts_ok);
    lemma_counts_push(ev, eff, e, n, n);
    assert forall|i: int| 0 <= i <= n implies (i < n ==> #[trigger] cover(ev2, eff2, fr2, i)
        == cover(ev, eff, fr, i)) && (i == n ==> cover(ev2, eff2, fr2, i) == m) by {
        lemma_counts_push(ev, eff, e, n, i);
        lemma_frames_push(fr, eff2, f, i);
        lemma_frames_ext(fr, eff2, fr, eff, fr.len(), i);
        if i == n {
            lemma_cover_end(ev2, eff2, fr2, i);
        }
    }
    assert(counts_ok(ev2, eff2)) by {
        assert forall|i: int| 0 <= i < ev2.len() implies 0 <= #[trigger] starts_le(
            ev2,
            eff2,
            ev2.len(),
            i,
        ) - finishes_le(ev2, ev2.len(), i) by {
            lemma_counts_push(ev, eff, e, n, i);
            if i == n {
                lemma_cover_end(ev2, eff2, fr2, i);
            } else {
                assert(0 <= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i));
            }
        }
    }
    reveal(peaks_ok);
    lemma_maxpeak_push(fr, f, m);
    lemma_maxpeak_zero(fr, m);
    assert forall|k: int| 0 <= k < fr2.len() implies {
        &&& k <= (#[trigger] fr2[k]).peak <= START_CAP
        &&& fr2[k].last_peak <= fr2[k].peak
        &&& fr2[k].last != NONE ==> {
            let l = fr2[k].last as int;
            &&& l < ev2.len()
            &&& k + 1 <= fr2[k].last_peak
            &&& ev2[l] is Start
            &&& k > 0 ==> fr2[k].pos < l
            &&& bounded(ev2, eff2, fr2, eff2[l], max(fr2[k].last_peak as int, maxpeak(fr2, k + 1)))
        }
        &&& bounded(ev2, eff2, fr2, eff_of(fr2, eff2, k), maxpeak(fr2, k))
    } by {
        if k == m {
            lemma_bounded(ev, eff, fr, ev2, eff2, fr2, n, m, m, n, m);
        } else {
            lemma_maxpeak_push(fr, f, k);
            lemma_maxpeak_push(fr, f, k + 1);
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff_of(fr, eff, k),
                maxpeak(fr, k),
                maxpeak(fr2, k),
                n,
                m,
            );
            if fr[k].last != NONE {
                let l = fr[k].last as int;
                assert(ev2[l] == ev[l]);
                lemma_bounded(
                    ev,
                    eff,
                    fr,
                    ev2,
                    eff2,
                    fr2,
                    eff[l],
                    max(fr[k].last_peak as int, maxpeak(fr, k + 1)),
                    max(fr[k].last_peak as int, maxpeak(fr2, k + 1)),
                    n,
                    m,
                );
            }
        }
    }
}

/// A start event without its forwarded parent.
pub(crate) open spec fn unforward(e: Event) -> Event {
    match e {
        Event::Start { kind, .. } => Event::Start { kind, forward_parent: None },
        _ => e,
    }
}

/// The frame below the top one once the top one completes at `pos` with
/// `peak`: its last node, raised to it.
pub(crate) open spec fn completed(g: Frame, pos: u32, peak: u32) -> Frame {
    Frame {
        pos: g.pos,
        child: g.child,
        peak: if g.peak >= peak {
            g.peak
        } else {
            peak
        },
        last: pos,
        last_peak: peak,
    }
}

/// The frame below the top one once the top one, of `peak`, is abandoned:
/// raised to it.
pub(crate) open spec fn abandoned(g: Frame, peak: u32) -> Frame {
    Frame {
        pos: g.pos,
        child: g.child,
        peak: if g.peak >= peak {
            g.peak
        } else {
            peak
        },
        last: g.last,
        last_peak: if g.last_peak >= peak {
            g.last_peak
        } else {
            peak
        },
    }
}

/// The frames once the top one closes and the one below becomes `g`.
pub(crate) open spec fn popped(fr: Seq<Frame>, g: Frame) -> Seq<Frame> {
    fr.drop_last().update(fr.len() - 2, g)
}

/// Dropping the top frame uncounts it where it opens.
pub(crate) proof fn lemma_frames_pop(
    fr: Seq<Frame>,
    eff1: Seq<int>,
    eff2: Seq<int>,
    g: Frame,
    i: int,
)
    requires
        fr.len() >= 2,
        g.pos == fr[fr.len() - 2].pos,
        forall|j: int|
            1 <= j < fr.len() - 1 ==> eff1[(#[trigger] fr[j]).pos as int] == eff2[fr[j].pos as int],
    ensures
        frames_le(popped(fr, g), eff2, (fr.len() - 1) as nat, i) == frames_le(fr, eff1, fr.len(), i)
            - if eff_of(fr, eff1, fr.len() - 1) <= i {
            1int
        } else {
            0
        },
{
    let fr2 = popped(fr, g);
    assert forall|j: int| 1 <= j < fr.len() - 1 implies #[trigger] eff_of(fr2, eff2, j) == eff_of(
        fr,
        eff1,
        j,
    ) by {
        if j == fr.len() - 2 {
            assert(fr2[j].pos == fr[j].pos);
        } else {
            assert(fr2[j] == fr[j]);
        }
    }
    lemma_frames_ext(fr2, eff2, fr, eff1, (fr.len() - 1) as nat, i);
}

/// The top frame completes at the end of the events: the frames and chains
/// hold.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_complete_frames(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    kind: SyntaxKind,
)
    requires
        eff.len() == ev.len(),
        fr.len() >= 2,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        ({
            let f = fr[fr.len() - 1];
            let ev2 = ev.update(f.pos as int, Event::Start { kind, forward_parent: None }).push(
                Event::Finish,
            );
            let eff2 = eff.push(ev.len() as int);
            let fr2 = popped(fr, completed(fr[fr.len() - 2], f.pos, f.peak));
            frames_ok(ev2, eff2, fr2)
        }),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let f = fr[m - 1];
    let P = f.pos as int;
    let st = Event::Start { kind, forward_parent: None };
    let ev1 = ev.update(P, st);
    let ev2 = ev1.push(Event::Finish);
    let eff2 = eff.push(n);
    let g = completed(fr[m - 2], f.pos, f.peak);
    let fr2 = popped(fr, g);
    reveal(frames_ok);
    reveal(chains_ok);
    assert(0 <= P < n);
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] eff_of(fr2, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) && fr2[k].pos == fr[k].pos && fr2[k].child == fr[k].child by {
        if k < m - 2 {
            assert(fr2[k] == fr[k]);
        }
    }
    assert forall|j: int| 0 <= j < n && j != P implies #[trigger] ev2[j] == ev[j] by {}
    assert(ev2[P] == st);
    assert(frames_ok(ev2, eff2, fr2)) by {
        assert forall|k: int| 1 <= k < fr2.len() implies {
            let p = (#[trigger] fr2[k]).pos as int;
            &&& p < ev2.len()
            &&& ev2[p] is Tombstone
            &&& 0 <= eff2[p] <= p
            &&& eff2[p] < p ==> ev2[eff2[p]] is Start && eff2[eff2[p]] == eff2[p]
            &&& fr2[k].child == NONE ==> eff2[p] == p
            &&& fr2[k].child != NONE ==> {
                let c = fr2[k].child as int;
                &&& c < p
                &&& ev2[c] is Start
                &&& fp(ev2[c]) == Some((p - c) as u32)
                &&& eff2[c] == eff2[p]
                &&& eff2[p] < p
            }
        } by {
            let p = fr[k].pos as int;
            assert(fr[k].pos < fr[m - 1].pos);
            assert(ev2[p] == ev[p]);
            if eff[p] < p {
                assert(ev2[eff[p]] == ev[eff[p]]);
            }
            if fr[k].child != NONE {
                assert(ev2[fr[k].child as int] == ev[fr[k].child as int]);
            }
        }
        assert forall|j: int, k: int| 1 <= j < k < fr2.len() implies (#[trigger] fr2[j]).pos < (
        #[trigger] fr2[k]).pos by {
            assert(fr[j].pos < fr[k].pos);
        }
        assert forall|j: int, k: int| 0 <= j < k < fr2.len() implies #[trigger] eff_of(fr2, eff2, j)
            <= #[trigger] eff_of(fr2, eff2, k) by {
            assert(eff_of(fr, eff, j) <= eff_of(fr, eff, k));
        }
        assert forall|k: int, s: int|
            1 <= k < fr2.len() && 0 <= s < ev2.len() && (#[trigger] fr2[k]).pos < s && (
            #[trigger] ev2[s]) is Start implies eff2[s] >= eff_of(fr2, eff2, k) by {
            if s == P {
                assert(eff_of(fr, eff, k) <= eff_of(fr, eff, m - 1));
            } else {
                assert(ev2[s] == ev[s]);
            }
        }
    }
}

/// The top frame completes at the end of the events: the frames and chains
/// hold.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_complete_chains(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    kind: SyntaxKind,
)
    requires
        eff.len() == ev.len(),
        fr.len() >= 2,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        ({
            let f = fr[fr.len() - 1];
            let ev2 = ev.update(f.pos as int, Event::Start { kind, forward_parent: None }).push(
                Event::Finish,
            );
            let eff2 = eff.push(ev.len() as int);
            let fr2 = popped(fr, completed(fr[fr.len() - 2], f.pos, f.peak));
            chains_ok(ev2, eff2, fr2)
        }),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let f = fr[m - 1];
    let P = f.pos as int;
    let st = Event::Start { kind, forward_parent: None };
    let ev1 = ev.update(P, st);
    let ev2 = ev1.push(Event::Finish);
    let eff2 = eff.push(n);
    let g = completed(fr[m - 2], f.pos, f.peak);
    let fr2 = popped(fr, g);
    reveal(frames_ok);
    reveal(chains_ok);
    assert(0 <= P < n);
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] eff_of(fr2, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) && fr2[k].pos == fr[k].pos && fr2[k].child == fr[k].child by {
        if k < m - 2 {
            assert(fr2[k] == fr[k]);
        }
    }
    assert forall|j: int| 0 <= j < n && j != P implies #[trigger] ev2[j] == ev[j] by {}
    assert(ev2[P] == st);
    assert(chains_ok(ev2, eff2, fr2)) by {
        assert forall|s: int| 0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start implies {
            &&& 0 <= eff2[s] <= s
            &&& ev2[eff2[s]] is Start
            &&& eff2[eff2[s]] == eff2[s]
        } by {
            if s == P {
                if eff[P] < P {
                    assert(ev2[eff[P]] == ev[eff[P]]);
                }
            } else {
                assert(ev2[s] == ev[s]);
                assert(ev2[eff[s]] == ev[eff[s]]);
            }
        }
        assert forall|s: int|
            0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some implies {
            let t = target(ev2, s);
            &&& s < t < ev2.len()
            &&& ev2[t] is Start ==> eff2[t] == eff2[s] && eff2[t] < t
            &&& ev2[t] is Start || ev2[t] is Tombstone
            &&& ev2[t] is Tombstone ==> exists|k: int|
                1 <= k < fr2.len() && (#[trigger] fr2[k]).pos == t && fr2[k].child == s
        } by {
            assert(s != P);
            assert(ev2[s] == ev[s]);
            let t = target(ev, s);
            assert(target(ev2, s) == t);
            if t == P {
                let k = choose|k: int|
                    1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s;
                if k < m - 1 {
                    assert(fr[k].pos < fr[m - 1].pos);
                }
            } else {
                assert(ev2[t] == ev[t]);
                if ev[t] is Tombstone {
                    let k = choose|k: int|
                        1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s;
                    assert(k != m - 1);
                    assert(fr2[k].pos == fr[k].pos && fr2[k].child == fr[k].child);
                }
            }
        }
        assert forall|t: int|
            0 <= t < ev2.len() && (#[trigger] ev2[t]) is Start && eff2[t] < t implies exists|s: int|

            0 <= s < t && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some && target(ev2, s)
                == t by {
            if t == P {
                let c = f.child as int;
                assert(ev2[c] == ev[c]);
                assert(target(ev2, c) == t);
            } else {
                assert(ev2[t] == ev[t]);
                let s = choose|s: int|
                    0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s)
                        == t;
                assert(ev2[s] == ev[s]);
            }
        }
        assert forall|s1: int, s2: int|
            0 <= s1 < ev2.len() && 0 <= s2 < ev2.len() && (#[trigger] ev2[s1]) is Start && (
            #[trigger] ev2[s2]) is Start && fp(ev2[s1]) is Some && fp(ev2[s2]) is Some && target(
                ev2,
                s1,
            ) == target(ev2, s2) implies s1 == s2 by {
            assert(ev2[s1] == ev[s1]);
            assert(ev2[s2] == ev[s2]);
        }
    }
}

/// The top frame completes at the end of the events: the counts and the
/// peaks hold, its peak now the last node's of the frame below.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_complete_peaks(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    kind: SyntaxKind,
)
    requires
        wf(ev, eff, fr),
        fr.len() >= 2,
    ensures
        ({
            let f = fr[fr.len() - 1];
            let ev2 = ev.update(f.pos as int, Event::Start { kind, forward_parent: None }).push(
                Event::Finish,
            );
            let eff2 = eff.push(ev.len() as int);
            let fr2 = popped(fr, completed(fr[fr.len() - 2], f.pos, f.peak));
            counts_ok(ev2, eff2) && peaks_ok(ev2, eff2, fr2)
        }),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let f = fr[m - 1];
    let P = f.pos as int;
    let st = Event::Start { kind, forward_parent: None };
    lemma_heads(ev, eff, fr);
    assert(eff_of(fr, eff, m - 1) <= fr[m - 1].pos < ev.len());
    let ev1 = ev.update(P, st);
    let ev2 = ev1.push(Event::Finish);
    let eff2 = eff.push(n);
    let g = completed(fr[m - 2], f.pos, f.peak);
    let fr2 = popped(fr, g);
    lemma_heads(ev, eff, fr);
    assert(ev[P] is Tombstone) by {
        reveal(frames_ok);
    }
    assert(m - 2 >= 1 ==> fr[m - 2].pos < P) by {
        reveal(frames_ok);
    }
    assert(eff_of(fr, eff, m - 1) == eff[P]);
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] eff_of(fr2, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) by {
        if k < m - 2 {
            assert(fr2[k] == fr[k]);
        }
    }
    assert forall|s: int| 0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start implies eff2[s]
        <= s by {
        if s != P {
            assert(ev2[s] == ev[s]);
        }
    }
    assert forall|k: int| 1 <= k < fr2.len() implies #[trigger] eff_of(fr2, eff2, k) <= n by {
        assert(eff_of(fr, eff, k) <= fr[k].pos);
    }
    reveal(counts_ok);
    // The totals: one start more, one finish more.
    lemma_count_set(ev, P, st, n as nat);
    lemma_counts_push(ev1, eff, Event::Finish, n, n);
    assert forall|j: int| 1 <= j < fr.len() - 1 implies eff[(#[trigger] fr[j]).pos as int]
        == eff2[fr[j].pos as int] by {
        assert(eff_of(fr, eff, j) <= fr[j].pos < ev.len());
    }
    assert forall|i: int| 0 <= i <= n implies (i < n ==> #[trigger] cover(ev2, eff2, fr2, i)
        == cover(ev, eff, fr, i) && starts_le(ev2, eff2, ev2.len(), i) - finishes_le(
        ev2,
        ev2.len(),
        i,
    ) >= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i)) && (i == n ==> cover(
        ev2,
        eff2,
        fr2,
        i,
    ) == m - 2 && starts_le(ev2, eff2, ev2.len(), i) - finishes_le(ev2, ev2.len(), i) == 0) by {
        lemma_counts_push(ev1, eff, Event::Finish, n, i);
        lemma_starts_set(ev, eff, P, st, n as nat, i);
        lemma_finishes_set(ev, P, st, n as nat, i);
        lemma_frames_pop(fr, eff, eff2, g, i);
        if i == n {
            lemma_cover_end(ev2, eff2, fr2, i);
        }
    }
    assert(counts_ok(ev2, eff2)) by {
        assert forall|i: int| 0 <= i < ev2.len() implies 0 <= #[trigger] starts_le(
            ev2,
            eff2,
            ev2.len(),
            i,
        ) - finishes_le(ev2, ev2.len(), i) by {
            lemma_counts_push(ev1, eff, Event::Finish, n, i);
            lemma_starts_set(ev, eff, P, st, n as nat, i);
            lemma_finishes_set(ev, P, st, n as nat, i);
            if i < n {
                assert(0 <= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i));
            } else {
                lemma_cover_end(ev2, eff2, fr2, i);
            }
        }
    }
    reveal(peaks_ok);
    lemma_maxpeak_zero(fr, m);
    lemma_maxpeak_zero(fr2, m - 1);
    assert(maxpeak(fr, m - 1) == f.peak as int);
    assert(fr2[m - 2] == g);
    assert(maxpeak(fr2, m - 2) == g.peak as int);
    assert(maxpeak(fr, m - 2) == g.peak as int);
    assert forall|k: int| 0 <= k < fr2.len() implies {
        &&& k <= (#[trigger] fr2[k]).peak <= START_CAP
        &&& fr2[k].last_peak <= fr2[k].peak
        &&& fr2[k].last != NONE ==> {
            let l = fr2[k].last as int;
            &&& l < ev2.len()
            &&& k + 1 <= fr2[k].last_peak
            &&& ev2[l] is Start
            &&& k > 0 ==> fr2[k].pos < l
            &&& bounded(ev2, eff2, fr2, eff2[l], max(fr2[k].last_peak as int, maxpeak(fr2, k + 1)))
        }
        &&& bounded(ev2, eff2, fr2, eff_of(fr2, eff2, k), maxpeak(fr2, k))
    } by {
        assert(fr[m - 1].peak >= m - 1);
        if k == m - 2 {
            assert(bounded(ev, eff, fr, eff_of(fr, eff, m - 1), maxpeak(fr, m - 1)));
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff[P],
                f.peak as int,
                f.peak as int,
                n,
                m - 2,
            );
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff_of(fr, eff, k),
                maxpeak(fr, k),
                maxpeak(fr2, k),
                n,
                m - 2,
            );
        } else {
            assert(fr2[k] == fr[k]);
            lemma_maxpeak_pop(fr, g, k);
            lemma_maxpeak_ge(fr2, k, m - 2);
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff_of(fr, eff, k),
                maxpeak(fr, k),
                maxpeak(fr2, k),
                n,
                m - 2,
            );
            if fr[k].last != NONE {
                let l = fr[k].last as int;
                assert(l != P);
                assert(ev2[l] == ev[l]);
                lemma_maxpeak_pop(fr, g, k + 1);
                lemma_maxpeak_ge(fr2, k + 1, m - 2);
                lemma_bounded(
                    ev,
                    eff,
                    fr,
                    ev2,
                    eff2,
                    fr2,
                    eff[l],
                    max(fr[k].last_peak as int, maxpeak(fr, k + 1)),
                    max(fr[k].last_peak as int, maxpeak(fr2, k + 1)),
                    n,
                    m - 2,
                );
            }
        }
    }
}

/// The events once the top frame is abandoned: the node it wrapped no
/// longer forwarded to it, its tombstone dropped when it is the last event.
pub(crate) open spec fn abandon_ev(ev: Seq<Event>, fr: Seq<Frame>) -> Seq<Event> {
    let f = fr[fr.len() - 1];
    let ev1 = if f.child != NONE {
        ev.update(f.child as int, unforward(ev[f.child as int]))
    } else {
        ev
    };
    if f.pos as int == ev.len() - 1 {
        ev1.drop_last()
    } else {
        ev1
    }
}

/// The heads once the top frame is abandoned.
pub(crate) open spec fn abandon_eff(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>) -> Seq<int> {
    if fr[fr.len() - 1].pos as int == ev.len() - 1 {
        eff.drop_last()
    } else {
        eff
    }
}

/// What abandoning the top frame keeps: the events below its tombstone, all
/// but the wrapped node's forwarded parent.
pub(crate) proof fn lemma_abandon_keeps(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        eff.len() == ev.len(),
        fr.len() >= 2,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        ({
            let f = fr[fr.len() - 1];
            let ev2 = abandon_ev(ev, fr);
            let eff2 = abandon_eff(ev, eff, fr);
            &&& ev2.len() == eff2.len()
            &&& f.pos < ev.len()
            &&& ev[f.pos as int] is Tombstone
            &&& ev2.len() == ev.len() || (ev2.len() == ev.len() - 1 && f.pos == ev.len() - 1)
            &&& forall|j: int| 0 <= j < ev2.len() ==> eff2[j] == eff[j]
            &&& forall|j: int|
                0 <= j < ev2.len() && (f.child == NONE || j != f.child) ==> #[trigger] ev2[j]
                    == ev[j]
            &&& f.child != NONE ==> {
                let c = f.child as int;
                &&& c < ev2.len()
                &&& ev[c] is Start
                &&& ev2[c] == unforward(ev[c])
                &&& ev2[c] is Start
                &&& fp(ev2[c]) is None
                &&& fp(ev[c]) == Some((f.pos - c) as u32)
            }
        }),
{
    reveal(frames_ok);
    let f = fr[fr.len() - 1];
    let ev2 = abandon_ev(ev, fr);
    if f.child != NONE {
        assert(ev2[f.child as int] == unforward(ev[f.child as int]));
    }
}

/// The top frame abandoned: the frames hold.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_abandon_frames(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        eff.len() == ev.len(),
        fr.len() >= 2,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        frames_ok(
            abandon_ev(ev, fr),
            abandon_eff(ev, eff, fr),
            popped(fr, abandoned(fr[fr.len() - 2], fr[fr.len() - 1].peak)),
        ),
{
    let m = fr.len() as int;
    let f = fr[m - 1];
    let ev2 = abandon_ev(ev, fr);
    let eff2 = abandon_eff(ev, eff, fr);
    let fr2 = popped(fr, abandoned(fr[m - 2], f.peak));
    lemma_abandon_keeps(ev, eff, fr);
    reveal(frames_ok);
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] eff_of(fr2, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) && fr2[k].pos == fr[k].pos && fr2[k].child == fr[k].child && (k >= 1 ==> fr[k].pos
        < f.pos) by {
        if k < m - 2 {
            assert(fr2[k] == fr[k]);
        }
        if k >= 1 {
            assert(fr[k].pos < fr[m - 1].pos);
        }
    }
    assert forall|k: int| 1 <= k < fr2.len() implies {
        let p = (#[trigger] fr2[k]).pos as int;
        &&& p < ev2.len()
        &&& ev2[p] is Tombstone
        &&& 0 <= eff2[p] <= p
        &&& eff2[p] < p ==> ev2[eff2[p]] is Start && eff2[eff2[p]] == eff2[p]
        &&& fr2[k].child == NONE ==> eff2[p] == p
        &&& fr2[k].child != NONE ==> {
            let c = fr2[k].child as int;
            &&& c < p
            &&& ev2[c] is Start
            &&& fp(ev2[c]) == Some((p - c) as u32)
            &&& eff2[c] == eff2[p]
            &&& eff2[p] < p
        }
    } by {
        let p = fr[k].pos as int;
        assert(ev2[p] == ev[p]);
        if eff[p] < p {
            if f.child != NONE && eff[p] == f.child {
            } else {
                assert(ev2[eff[p]] == ev[eff[p]]);
            }
        }
        if fr[k].child != NONE {
            let c = fr[k].child as int;
            if f.child != NONE && c == f.child {
                assert(false);
            }
            assert(ev2[c] == ev[c]);
        }
    }
    assert forall|j: int, k: int| 1 <= j < k < fr2.len() implies (#[trigger] fr2[j]).pos < (
    #[trigger] fr2[k]).pos by {
        assert(fr[j].pos < fr[k].pos);
    }
    assert forall|j: int, k: int| 0 <= j < k < fr2.len() implies #[trigger] eff_of(fr2, eff2, j)
        <= #[trigger] eff_of(fr2, eff2, k) by {
        assert(eff_of(fr, eff, j) <= eff_of(fr, eff, k));
    }
    assert forall|k: int, s: int|
        1 <= k < fr2.len() && 0 <= s < ev2.len() && (#[trigger] fr2[k]).pos < s && (
        #[trigger] ev2[s]) is Start implies eff2[s] >= eff_of(fr2, eff2, k) by {
        assert(ev[s] is Start);
    }
}

/// The top frame abandoned: the chains hold.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_abandon_chains(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        eff.len() == ev.len(),
        fr.len() >= 2,
        frames_ok(ev, eff, fr),
        chains_ok(ev, eff, fr),
    ensures
        chains_ok(
            abandon_ev(ev, fr),
            abandon_eff(ev, eff, fr),
            popped(fr, abandoned(fr[fr.len() - 2], fr[fr.len() - 1].peak)),
        ),
{
    let m = fr.len() as int;
    let f = fr[m - 1];
    let ev2 = abandon_ev(ev, fr);
    let eff2 = abandon_eff(ev, eff, fr);
    let fr2 = popped(fr, abandoned(fr[m - 2], f.peak));
    lemma_abandon_keeps(ev, eff, fr);
    reveal(frames_ok);
    reveal(chains_ok);
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] fr2[k].pos == fr[k].pos && fr2[k].child
        == fr[k].child by {
        if k < m - 2 {
            assert(fr2[k] == fr[k]);
        }
    }
    let c = f.child as int;
    assert forall|s: int| 0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start implies {
        &&& 0 <= eff2[s] <= s
        &&& ev2[eff2[s]] is Start
        &&& eff2[eff2[s]] == eff2[s]
    } by {
        assert(ev[s] is Start);
        if f.child == NONE || eff[s] != c {
            assert(ev2[eff[s]] == ev[eff[s]]);
        }
    }
    assert forall|s: int|
        0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some implies {
        let t = target(ev2, s);
        &&& s < t < ev2.len()
        &&& ev2[t] is Start ==> eff2[t] == eff2[s] && eff2[t] < t
        &&& ev2[t] is Start || ev2[t] is Tombstone
        &&& ev2[t] is Tombstone ==> exists|k: int|
            1 <= k < fr2.len() && (#[trigger] fr2[k]).pos == t && fr2[k].child == s
    } by {
        assert(f.child == NONE || s != c);
        assert(ev2[s] == ev[s]);
        let t = target(ev, s);
        assert(target(ev2, s) == t);
        if ev[t] is Tombstone {
            let k = choose|k: int|
                1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s;
            assert(k != m - 1);
            assert(fr[k].pos < fr[m - 1].pos);
            assert(fr2[k].pos == fr[k].pos && fr2[k].child == fr[k].child);
        }
        assert(t != f.pos);
        if f.child != NONE && t == c {
        } else {
            assert(ev2[t] == ev[t]);
        }
    }
    assert forall|t: int|
        0 <= t < ev2.len() && (#[trigger] ev2[t]) is Start && eff2[t] < t implies exists|s: int|
        0 <= s < t && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some && target(ev2, s) == t by {
        assert(ev[t] is Start);
        let s = choose|s: int|
            0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s) == t;
        assert(f.child == NONE || s != c);
        assert(ev2[s] == ev[s]);
    }
    assert forall|s1: int, s2: int|
        0 <= s1 < ev2.len() && 0 <= s2 < ev2.len() && (#[trigger] ev2[s1]) is Start && (
        #[trigger] ev2[s2]) is Start && fp(ev2[s1]) is Some && fp(ev2[s2]) is Some && target(
            ev2,
            s1,
        ) == target(ev2, s2) implies s1 == s2 by {
        assert(f.child == NONE || s1 != c);
        assert(f.child == NONE || s2 != c);
        assert(ev2[s1] == ev[s1]);
        assert(ev2[s2] == ev[s2]);
    }
}

/// The top frame abandoned: the counts and the peaks hold, the frame below
/// raised to its peak.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_abandon_peaks(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        wf(ev, eff, fr),
        fr.len() >= 2,
    ensures
        counts_ok(abandon_ev(ev, fr), abandon_eff(ev, eff, fr)),
        peaks_ok(
            abandon_ev(ev, fr),
            abandon_eff(ev, eff, fr),
            popped(fr, abandoned(fr[fr.len() - 2], fr[fr.len() - 1].peak)),
        ),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let f = fr[m - 1];
    let ev2 = abandon_ev(ev, fr);
    let eff2 = abandon_eff(ev, eff, fr);
    let g = abandoned(fr[m - 2], f.peak);
    let fr2 = popped(fr, g);
    let n2 = ev2.len() as int;
    lemma_abandon_keeps(ev, eff, fr);
    lemma_heads(ev, eff, fr);
    assert forall|j: int| 1 <= j < m - 1 implies #[trigger] fr[j].pos < f.pos by {
        reveal(frames_ok);
    }
    assert forall|j: int| 1 <= j < fr.len() - 1 implies eff[(#[trigger] fr[j]).pos as int]
        == eff2[fr[j].pos as int] by {
        assert(fr[j].pos < f.pos);
    }
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] eff_of(fr2, eff2, k) == eff_of(
        fr,
        eff,
        k,
    ) by {
        if k < m - 2 {
            assert(fr2[k] == fr[k]);
        }
        if k >= 1 {
            assert(fr[k].pos < f.pos);
        }
    }
    // The same starts and finishes, the dropped event a tombstone.
    assert forall|j: int| 0 <= j < n2 implies ((#[trigger] ev2[j]) is Start) == (ev[j] is Start)
        && (ev2[j] is Finish) == (ev[j] is Finish) && (ev2[j] is Start ==> eff2[j] == eff[j]) by {
        if f.child != NONE && j == f.child {
        } else {
            assert(ev2[j] == ev[j]);
        }
    }
    lemma_count_ext(ev2, ev, n2 as nat);
    if n2 < n {
        assert(!(ev[n - 1] is Start) && !(ev[n - 1] is Finish));
    }
    reveal(counts_ok);
    assert forall|i: int| 0 <= i < n2 implies #[trigger] cover(ev2, eff2, fr2, i) <= cover(
        ev,
        eff,
        fr,
        i,
    ) && starts_le(ev2, eff2, ev2.len(), i) - finishes_le(ev2, ev2.len(), i) == starts_le(
        ev,
        eff,
        ev.len(),
        i,
    ) - finishes_le(ev, ev.len(), i) by {
        lemma_starts_ext(ev2, eff2, ev, eff, n2 as nat, i);
        lemma_finishes_ext(ev2, ev, n2 as nat, i);
        lemma_frames_pop(fr, eff, eff2, g, i);
    }
    assert(counts_ok(ev2, eff2)) by {
        assert forall|i: int| 0 <= i < ev2.len() implies 0 <= #[trigger] starts_le(
            ev2,
            eff2,
            ev2.len(),
            i,
        ) - finishes_le(ev2, ev2.len(), i) by {
            lemma_starts_ext(ev2, eff2, ev, eff, n2 as nat, i);
            lemma_finishes_ext(ev2, ev, n2 as nat, i);
            assert(0 <= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i));
        }
    }
    reveal(peaks_ok);
    lemma_maxpeak_zero(fr, m);
    lemma_maxpeak_zero(fr2, m - 1);
    assert(maxpeak(fr, m - 1) == f.peak as int);
    assert(fr2[m - 2] == g);
    assert(maxpeak(fr2, m - 2) == g.peak as int);
    assert(maxpeak(fr, m - 2) == g.peak as int);
    assert forall|k: int| 0 <= k < fr2.len() implies {
        &&& k <= (#[trigger] fr2[k]).peak <= START_CAP
        &&& fr2[k].last_peak <= fr2[k].peak
        &&& fr2[k].last != NONE ==> {
            let l = fr2[k].last as int;
            &&& l < ev2.len()
            &&& k + 1 <= fr2[k].last_peak
            &&& ev2[l] is Start
            &&& k > 0 ==> fr2[k].pos < l
            &&& bounded(ev2, eff2, fr2, eff2[l], max(fr2[k].last_peak as int, maxpeak(fr2, k + 1)))
        }
        &&& bounded(ev2, eff2, fr2, eff_of(fr2, eff2, k), maxpeak(fr2, k))
    } by {
        let fk = fr[k];
        if fk.last != NONE {
            let l = fk.last as int;
            assert(l != f.pos);
            assert(ev2[l] is Start) by {
                if f.child != NONE && l == f.child {
                } else {
                    assert(ev2[l] == ev[l]);
                }
            }
        }
        if k == m - 2 {
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff_of(fr, eff, k),
                maxpeak(fr, k),
                maxpeak(fr2, k),
                n2,
                0,
            );
            if fk.last != NONE {
                let l = fk.last as int;
                lemma_bounded(
                    ev,
                    eff,
                    fr,
                    ev2,
                    eff2,
                    fr2,
                    eff[l],
                    max(fk.last_peak as int, maxpeak(fr, k + 1)),
                    max(g.last_peak as int, maxpeak(fr2, k + 1)),
                    n2,
                    0,
                );
            }
        } else {
            assert(fr2[k] == fk);
            lemma_maxpeak_pop(fr, g, k);
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff_of(fr, eff, k),
                maxpeak(fr, k),
                maxpeak(fr2, k),
                n2,
                0,
            );
            if fk.last != NONE {
                let l = fk.last as int;
                lemma_maxpeak_pop(fr, g, k + 1);
                lemma_maxpeak_mono(fr2, k + 1, k + 1);
                lemma_bounded(
                    ev,
                    eff,
                    fr,
                    ev2,
                    eff2,
                    fr2,
                    eff[l],
                    max(fk.last_peak as int, maxpeak(fr, k + 1)),
                    max(fk.last_peak as int, maxpeak(fr2, k + 1)),
                    n2,
                    0,
                );
            }
        }
    }
}

/// A start event forwarded to the node `d` events on.
pub(crate) open spec fn forwarded(e: Event, d: u32) -> Event {
    match e {
        Event::Start { kind, .. } => Event::Start { kind, forward_parent: Some(d) },
        _ => e,
    }
}

/// The frame a `precede` of the node at `c` opens, at the end, with `peak`.
pub(crate) open spec fn wrapping(n: int, c: int, peak: int) -> Frame {
    Frame { pos: n as u32, child: c as u32, peak: peak as u32, last: NONE, last_peak: 0 }
}

/// What `precede` may wrap: a completed node of the top frame (or of none),
/// not forwarded yet, under the bound `b` of the nodes open from it on.
pub(crate) open spec fn can_wrap(ev: Seq<Event>, fr: Seq<Frame>, c: int, b: int) -> bool {
    let top = fr[fr.len() - 1];
    &&& 0 <= c < ev.len()
    &&& ev[c] is Start
    &&& fp(ev[c]) is None
    &&& fr.len() == 1 || top.pos < c
    &&& b == if top.last == c {
        top.last_peak as int
    } else {
        top.peak as int
    }
    &&& b + 1 <= START_CAP
    &&& fr.len() <= START_CAP
    &&& ev.len() < NONE
}

/// The events once the node at `c` is wrapped by a new one at the end.
pub(crate) open spec fn wrap_ev(ev: Seq<Event>, c: int) -> Seq<Event> {
    ev.update(c, forwarded(ev[c], (ev.len() - c) as u32)).push(Event::Tombstone)
}

/// A `precede` recorded: the frames hold, the new one on top.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_precede_frames(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    c: int,
    b: int,
)
    requires
        wf(ev, eff, fr),
        can_wrap(ev, fr, c, b),
    ensures
        frames_ok(wrap_ev(ev, c), eff.push(eff[c]), fr.push(wrapping(ev.len() as int, c, b + 1))),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let ev2 = wrap_ev(ev, c);
    let eff2 = eff.push(eff[c]);
    let fr2 = fr.push(wrapping(n, c, b + 1));
    lemma_heads(ev, eff, fr);
    reveal(frames_ok);
    reveal(chains_ok);
    assert forall|k: int| 0 <= k < m implies #[trigger] eff_of(fr2, eff2, k) == eff_of(fr, eff, k)
        && fr2[k] == fr[k] by {}
    assert(eff_of(fr2, eff2, m) == eff[c]);
    assert(eff_of(fr, eff, m - 1) <= eff[c]) by {
        if m > 1 {
            assert(fr[m - 1].pos < c && ev[c] is Start);
        }
    }
    assert forall|j: int| 0 <= j < n && j != c implies #[trigger] ev2[j] == ev[j] by {}
    assert(ev2[c] is Start && fp(ev2[c]) == Some((n - c) as u32));
    assert(ev2[n] is Tombstone);
    assert forall|k: int| 1 <= k < fr2.len() implies {
        let p = (#[trigger] fr2[k]).pos as int;
        &&& p < ev2.len()
        &&& ev2[p] is Tombstone
        &&& 0 <= eff2[p] <= p
        &&& eff2[p] < p ==> ev2[eff2[p]] is Start && eff2[eff2[p]] == eff2[p]
        &&& fr2[k].child == NONE ==> eff2[p] == p
        &&& fr2[k].child != NONE ==> {
            let c2 = fr2[k].child as int;
            &&& c2 < p
            &&& ev2[c2] is Start
            &&& fp(ev2[c2]) == Some((p - c2) as u32)
            &&& eff2[c2] == eff2[p]
            &&& eff2[p] < p
        }
    } by {
        if k == m {
            if eff[c] != c {
                assert(ev2[eff[c]] == ev[eff[c]]);
            }
        } else {
            let p = fr[k].pos as int;
            assert(ev2[p] == ev[p]);
            if eff[p] < p && eff[p] != c {
                assert(ev2[eff[p]] == ev[eff[p]]);
            }
            if fr[k].child != NONE {
                assert(fr[k].child != c);
                assert(ev2[fr[k].child as int] == ev[fr[k].child as int]);
            }
        }
    }
    assert forall|j: int, k: int| 1 <= j < k < fr2.len() implies (#[trigger] fr2[j]).pos < (
    #[trigger] fr2[k]).pos by {
        if k < m {
            assert(fr[j].pos < fr[k].pos);
        }
    }
    assert forall|j: int, k: int| 0 <= j < k < fr2.len() implies #[trigger] eff_of(fr2, eff2, j)
        <= #[trigger] eff_of(fr2, eff2, k) by {
        if k < m {
            assert(eff_of(fr, eff, j) <= eff_of(fr, eff, k));
        } else if j < m - 1 {
            assert(eff_of(fr, eff, j) <= eff_of(fr, eff, m - 1));
        }
    }
    assert forall|k: int, s: int|
        1 <= k < fr2.len() && 0 <= s < ev2.len() && (#[trigger] fr2[k]).pos < s && (
        #[trigger] ev2[s]) is Start implies eff2[s] >= eff_of(fr2, eff2, k) by {
        assert(ev[s] is Start);
    }
}

/// A `precede` recorded: the chains hold, the wrapped node forwarded to the
/// new one.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_precede_chains(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    c: int,
    b: int,
)
    requires
        wf(ev, eff, fr),
        can_wrap(ev, fr, c, b),
    ensures
        chains_ok(wrap_ev(ev, c), eff.push(eff[c]), fr.push(wrapping(ev.len() as int, c, b + 1))),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let ev2 = wrap_ev(ev, c);
    let eff2 = eff.push(eff[c]);
    let fr2 = fr.push(wrapping(n, c, b + 1));
    reveal(frames_ok);
    reveal(chains_ok);
    assert forall|k: int| 0 <= k < m implies #[trigger] fr2[k] == fr[k] by {}
    assert forall|j: int| 0 <= j < n && j != c implies #[trigger] ev2[j] == ev[j] by {}
    assert(ev2[c] is Start && fp(ev2[c]) == Some((n - c) as u32));
    assert(target(ev2, c) == n);
    assert(ev2[n] is Tombstone);
    assert forall|s: int| 0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start implies {
        &&& 0 <= eff2[s] <= s
        &&& ev2[eff2[s]] is Start
        &&& eff2[eff2[s]] == eff2[s]
    } by {
        assert(ev[s] is Start);
        if eff[s] != c {
            assert(ev2[eff[s]] == ev[eff[s]]);
        }
    }
    assert forall|s: int|
        0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some implies {
        let t = target(ev2, s);
        &&& s < t < ev2.len()
        &&& ev2[t] is Start ==> eff2[t] == eff2[s] && eff2[t] < t
        &&& ev2[t] is Start || ev2[t] is Tombstone
        &&& ev2[t] is Tombstone ==> exists|k: int|
            1 <= k < fr2.len() && (#[trigger] fr2[k]).pos == t && fr2[k].child == s
    } by {
        if s == c {
            assert(fr2[m].pos == n && fr2[m].child == c);
        } else {
            assert(ev2[s] == ev[s]);
            let t = target(ev, s);
            assert(target(ev2, s) == t);
            if t != c {
                assert(ev2[t] == ev[t]);
            }
            if ev[t] is Tombstone {
                let k = choose|k: int|
                    1 <= k < fr.len() && (#[trigger] fr[k]).pos == t && fr[k].child == s;
                assert(fr2[k] == fr[k]);
            }
        }
    }
    assert forall|t: int|
        0 <= t < ev2.len() && (#[trigger] ev2[t]) is Start && eff2[t] < t implies exists|s: int|
        0 <= s < t && (#[trigger] ev2[s]) is Start && fp(ev2[s]) is Some && target(ev2, s) == t by {
        assert(ev[t] is Start);
        let s = choose|s: int|
            0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s) == t;
        assert(s != c);
        assert(ev2[s] == ev[s]);
    }
    assert forall|s1: int, s2: int|
        0 <= s1 < ev2.len() && 0 <= s2 < ev2.len() && (#[trigger] ev2[s1]) is Start && (
        #[trigger] ev2[s2]) is Start && fp(ev2[s1]) is Some && fp(ev2[s2]) is Some && target(
            ev2,
            s1,
        ) == target(ev2, s2) implies s1 == s2 by {
        if s1 != c {
            assert(ev2[s1] == ev[s1]);
        }
        if s2 != c {
            assert(ev2[s2] == ev[s2]);
        }
    }
}

/// A `precede` recorded: the counts and the peaks hold, the new frame one
/// above the bound of what it wraps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_precede_peaks(
    ev: Seq<Event>,
    eff: Seq<int>,
    fr: Seq<Frame>,
    c: int,
    b: int,
)
    requires
        wf(ev, eff, fr),
        can_wrap(ev, fr, c, b),
    ensures
        counts_ok(wrap_ev(ev, c), eff.push(eff[c])),
        peaks_ok(wrap_ev(ev, c), eff.push(eff[c]), fr.push(wrapping(ev.len() as int, c, b + 1))),
{
    let n = ev.len() as int;
    let m = fr.len() as int;
    let e1 = forwarded(ev[c], (n - c) as u32);
    let ev1 = ev.update(c, e1);
    let ev2 = wrap_ev(ev, c);
    let eff2 = eff.push(eff[c]);
    let f = wrapping(n, c, b + 1);
    let fr2 = fr.push(f);
    let a = eff[c];
    lemma_heads(ev, eff, fr);
    assert(0 <= a <= c);
    assert(eff_of(fr, eff, m - 1) <= a) by {
        reveal(frames_ok);
        if m > 1 {
            assert(fr[m - 1].pos < c && ev[c] is Start);
        }
    }
    assert forall|k: int| 0 <= k < m implies #[trigger] eff_of(fr2, eff2, k) == eff_of(fr, eff, k)
        && fr2[k] == fr[k] by {}
    assert(eff_of(fr2, eff2, m) == a);
    assert(ev2 == ev1.push(Event::Tombstone));
    assert forall|j: int| 0 <= j < n implies ((#[trigger] ev1[j]) is Start) == (ev[j] is Start) && (
    ev1[j] is Finish) == (ev[j] is Finish) by {
        if j != c {
            assert(ev1[j] == ev[j]);
        }
    }
    lemma_count_ext(ev1, ev, n as nat);
    lemma_counts_push(ev1, eff, Event::Tombstone, a, n);
    reveal(counts_ok);
    assert forall|s: int| 0 <= s < ev2.len() && (#[trigger] ev2[s]) is Start implies eff2[s]
        <= s by {
        assert(ev[s] is Start);
    }
    assert forall|i: int| 0 <= i <= n implies (i < n ==> #[trigger] cover(ev2, eff2, fr2, i)
        == cover(ev, eff, fr, i) + if a <= i {
        1int
    } else {
        0
    } && starts_le(ev2, eff2, ev2.len(), i) - finishes_le(ev2, ev2.len(), i) == starts_le(
        ev,
        eff,
        ev.len(),
        i,
    ) - finishes_le(ev, ev.len(), i)) && (i == n ==> cover(ev2, eff2, fr2, i) == m) by {
        lemma_counts_push(ev1, eff, Event::Tombstone, a, i);
        lemma_starts_ext(ev1, eff, ev, eff, n as nat, i);
        lemma_finishes_ext(ev1, ev, n as nat, i);
        lemma_frames_push(fr, eff2, f, i);
        lemma_frames_ext(fr, eff2, fr, eff, fr.len(), i);
        if i == n {
            lemma_cover_end(ev2, eff2, fr2, i);
        }
    }
    assert(counts_ok(ev2, eff2)) by {
        assert forall|i: int| 0 <= i < ev2.len() implies 0 <= #[trigger] starts_le(
            ev2,
            eff2,
            ev2.len(),
            i,
        ) - finishes_le(ev2, ev2.len(), i) by {
            lemma_counts_push(ev1, eff, Event::Tombstone, a, i);
            lemma_starts_ext(ev1, eff, ev, eff, n as nat, i);
            lemma_finishes_ext(ev1, ev, n as nat, i);
            if i < n {
                assert(0 <= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i));
            } else {
                lemma_cover_end(ev2, eff2, fr2, i);
            }
        }
    }
    reveal(peaks_ok);
    let top = fr[m - 1];
    lemma_maxpeak_zero(fr, m);
    assert(maxpeak(fr, m - 1) == top.peak as int);
    // From where the wrapped node opens, at most `b` nodes were open.
    assert(bounded(ev, eff, fr, a, b)) by {
        if top.last == c {
            assert(bounded(
                ev,
                eff,
                fr,
                eff[top.last as int],
                max(top.last_peak as int, maxpeak(fr, m)),
            ));
        } else {
            assert(bounded(ev, eff, fr, eff_of(fr, eff, m - 1), maxpeak(fr, m - 1)));
        }
    }
    assert(b >= m - 1) by {
        assert(top.peak >= m - 1);
        if top.last == c {
            assert(top.last_peak >= m);
        }
    }
    lemma_maxpeak_push(fr, f, m);
    assert forall|k: int| 0 <= k < fr2.len() implies {
        &&& k <= (#[trigger] fr2[k]).peak <= START_CAP
        &&& fr2[k].last_peak <= fr2[k].peak
        &&& fr2[k].last != NONE ==> {
            let l = fr2[k].last as int;
            &&& l < ev2.len()
            &&& k + 1 <= fr2[k].last_peak
            &&& ev2[l] is Start
            &&& k > 0 ==> fr2[k].pos < l
            &&& bounded(ev2, eff2, fr2, eff2[l], max(fr2[k].last_peak as int, maxpeak(fr2, k + 1)))
        }
        &&& bounded(ev2, eff2, fr2, eff_of(fr2, eff2, k), maxpeak(fr2, k))
    } by {
        if k == m {
            lemma_bounded(ev, eff, fr, ev2, eff2, fr2, a, b, b + 1, a, b + 1);
        } else {
            lemma_maxpeak_push(fr, f, k);
            lemma_maxpeak_push(fr, f, k + 1);
            lemma_bounded(
                ev,
                eff,
                fr,
                ev2,
                eff2,
                fr2,
                eff_of(fr, eff, k),
                maxpeak(fr, k),
                maxpeak(fr2, k),
                a,
                b + 1,
            );
            if fr[k].last != NONE {
                let l = fr[k].last as int;
                if l != c {
                    assert(ev2[l] == ev[l]);
                }
                lemma_bounded(
                    ev,
                    eff,
                    fr,
                    ev2,
                    eff2,
                    fr2,
                    eff[l],
                    max(fr[k].last_peak as int, maxpeak(fr, k + 1)),
                    max(fr[k].last_peak as int, maxpeak(fr2, k + 1)),
                    a,
                    b + 1,
                );
            }
        }
    }
}

/// The starts among the first `k` events that open at `i` (whose chain's
/// head is `i`).
pub(crate) open spec fn heads_le(ev: Seq<Event>, eff: Seq<int>, k: nat, i: int) -> int
    decreases k,
{
    if k == 0 {
        0
    } else {
        heads_le(ev, eff, (k - 1) as nat, i) + if ev[k - 1] is Start && eff[k - 1] == i {
            1int
        } else {
            0
        }
    }
}

/// The nodes open after event `i` of the replay, by the counts.
pub(crate) open spec fn diff(ev: Seq<Event>, eff: Seq<int>, i: int) -> int {
    starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i)
}

/// From one event to the next, the starts that open there.
pub(crate) proof fn lemma_starts_step(ev: Seq<Event>, eff: Seq<int>, n: nat, i: int)
    requires
        n <= ev.len(),
        n <= eff.len(),
    ensures
        starts_le(ev, eff, n, i) == starts_le(ev, eff, n, i - 1) + heads_le(ev, eff, n, i),
    decreases n,
{
    if n > 0 {
        lemma_starts_step(ev, eff, (n - 1) as nat, i);
    }
}

/// From one event to the next, the finish there.
pub(crate) proof fn lemma_finishes_step(ev: Seq<Event>, n: nat, i: int)
    requires
        n <= ev.len(),
    ensures
        finishes_le(ev, n, i) == finishes_le(ev, n, i - 1) + if 0 <= i < n && ev[i] is Finish {
            1int
        } else {
            0
        },
    decreases n,
{
    if n > 0 {
        lemma_finishes_step(ev, (n - 1) as nat, i);
    }
}

/// No start among `k1..k2` opens at `i`: the same count.
pub(crate) proof fn lemma_heads_gap(ev: Seq<Event>, eff: Seq<int>, k1: nat, k2: nat, i: int)
    requires
        k1 <= k2 <= ev.len(),
        k2 <= eff.len(),
        forall|t: int| k1 <= t < k2 ==> !((#[trigger] ev[t]) is Start && eff[t] == i),
    ensures
        heads_le(ev, eff, k2, i) == heads_le(ev, eff, k1, i),
    decreases k2,
{
    if k2 > k1 {
        lemma_heads_gap(ev, eff, k1, (k2 - 1) as nat, i);
    }
}

/// A start opens at or before its event: none before `i` opens at `i`.
pub(crate) proof fn lemma_heads_before(ev: Seq<Event>, eff: Seq<int>, cap: int, i: int)
    requires
        certified(ev, eff, cap),
        0 <= i <= ev.len(),
    ensures
        heads_le(ev, eff, i as nat, i) == 0,
{
    reveal(certified);
    lemma_heads_gap(ev, eff, 0, i as nat, i);
}

/// No start opens at an event that is not a head (a start that opens
/// where it is).
pub(crate) proof fn lemma_no_heads(ev: Seq<Event>, eff: Seq<int>, cap: int, i: int)
    requires
        certified(ev, eff, cap),
        0 <= i < ev.len(),
        !(ev[i] is Start && eff[i] == i),
    ensures
        heads_le(ev, eff, ev.len(), i) == 0,
        forall|t: int| 0 <= t < ev.len() ==> !((#[trigger] ev[t]) is Start && eff[t] == i),
{
    reveal(certified);
    assert forall|t: int| 0 <= t < ev.len() implies !((#[trigger] ev[t]) is Start && eff[t]
        == i) by {
        if ev[t] is Start && eff[t] == i {
            assert(ev[eff[t]] is Start && eff[eff[t]] == eff[t]);
        }
    }
    lemma_heads_gap(ev, eff, 0, ev.len(), i);
}

/// The walk of the chain at head `i`, at `at`: every start of the chain
/// before `at` forwards to one at or before it, and `at` forwards to none
/// before `bound`. No start of the chain lies between `at` and `bound`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chain_gap(
    ev: Seq<Event>,
    eff: Seq<int>,
    cap: int,
    i: int,
    at: int,
    bound: int,
    t: int,
)
    requires
        certified(ev, eff, cap),
        0 <= i <= at < t < bound <= ev.len(),
        forall|s: int|
            0 <= s < at && (#[trigger] ev[s]) is Start && eff[s] == i ==> fp(ev[s]) is Some
                && target(ev, s) <= at,
        fp(ev[at]) is Some && ev[target(ev, at)] is Start ==> target(ev, at) >= bound,
    ensures
        !(ev[t] is Start && eff[t] == i),
    decreases t,
{
    reveal(certified);
    if ev[t] is Start && eff[t] == i {
        let s = choose|s: int|
            0 <= s < t && (#[trigger] ev[s]) is Start && fp(ev[s]) is Some && target(ev, s) == t;
        assert(eff[s] == i);
        if s > at {
            lemma_chain_gap(ev, eff, cap, i, at, bound, s);
        } else if s < at {
            assert(target(ev, s) <= at);
        } else {
            assert(target(ev, at) == t);
        }
    }
}

/// The events as the replay holds them before event `i`: each before it
/// taken, and each start whose chain opened before it.
pub(crate) open spec fn taken(ev: Seq<Event>, eff: Seq<int>, i: int) -> Seq<Event> {
    Seq::new(
        ev.len(),
        |s: int|
            if s < i || (ev[s] is Start && eff[s] < i) {
                Event::Tombstone
            } else {
                ev[s]
            },
    )
}

/// The events as the walk of the chain at head `i` holds them once it is at
/// `h`: also taken, the chain's starts up to `h`.
pub(crate) open spec fn walked(ev: Seq<Event>, eff: Seq<int>, i: int, h: int) -> Seq<Event> {
    Seq::new(
        ev.len(),
        |s: int|
            if s < i || (ev[s] is Start && (eff[s] < i || (eff[s] == i && s <= h))) {
                Event::Tombstone
            } else {
                ev[s]
            },
    )
}

/// Before the first event, no node is open.
pub(crate) proof fn lemma_diff_before(ev: Seq<Event>, eff: Seq<int>, n: nat)
    requires
        n <= ev.len(),
        n <= eff.len(),
        forall|s: int| 0 <= s < n && (#[trigger] ev[s]) is Start ==> 0 <= eff[s],
    ensures
        starts_le(ev, eff, n, -1) == 0,
        finishes_le(ev, n, -1) == 0,
    decreases n,
{
    if n > 0 {
        lemma_diff_before(ev, eff, (n - 1) as nat);
    }
}

/// One event of the replay, on certified events: what it holds there, how
/// many nodes open there, and the events after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_replay_step(ev: Seq<Event>, eff: Seq<int>, cap: int, i: int)
    requires
        certified(ev, eff, cap),
        0 <= i < ev.len(),
    ensures
        0 <= diff(ev, eff, i - 1),
        0 <= diff(ev, eff, i) <= cap,
        diff(ev, eff, i) == diff(ev, eff, i - 1) + heads_le(ev, eff, ev.len(), i)
            - if ev[i] is Finish {
            1int
        } else {
            0
        },
        taken(ev, eff, i)[i] is Finish == ev[i] is Finish,
        !(taken(ev, eff, i)[i] is Start) ==> heads_le(ev, eff, ev.len(), i) == 0 && taken(
            ev,
            eff,
            i,
        ).update(i, Event::Tombstone) == taken(ev, eff, i + 1),
        taken(ev, eff, i)[i] is Start ==> {
            &&& taken(ev, eff, i)[i] == ev[i]
            &&& eff[i] == i
            &&& fp(ev[i]) is None ==> heads_le(ev, eff, ev.len(), i) == 1 && taken(
                ev,
                eff,
                i,
            ).update(i, Event::Tombstone) == taken(ev, eff, i + 1)
            &&& fp(ev[i]) is Some ==> taken(ev, eff, i).update(i, Event::Tombstone) == walked(
                ev,
                eff,
                i,
                i,
            ) && walked(ev, eff, i, ev.len() as int) == taken(ev, eff, i + 1)
        },
{
    let n = ev.len() as int;
    let cur = taken(ev, eff, i);
    lemma_cert_basics(ev, eff, cap);
    lemma_starts_step(ev, eff, ev.len(), i);
    lemma_finishes_step(ev, ev.len(), i);
    if i == 0 {
        lemma_diff_before(ev, eff, ev.len());
    } else {
        lemma_cert_diff(ev, eff, cap, i - 1);
    }
    lemma_cert_diff(ev, eff, cap, i);
    if !(ev[i] is Start && eff[i] == i) {
        lemma_no_heads(ev, eff, cap, i);
        assert(cur.update(i, Event::Tombstone) =~= taken(ev, eff, i + 1));
        assert(!(cur[i] is Start));
    } else {
        assert(cur[i] == ev[i]);
        lemma_heads_before(ev, eff, cap, i);
        assert(heads_le(ev, eff, (i + 1) as nat, i) == 1);
        if fp(ev[i]) is None {
            assert forall|t: int| i + 1 <= t < n implies !((#[trigger] ev[t]) is Start && eff[t]
                == i) by {
                lemma_chain_gap(ev, eff, cap, i, i, n, t);
            }
            lemma_heads_gap(ev, eff, (i + 1) as nat, ev.len(), i);
            assert(cur.update(i, Event::Tombstone) =~= taken(ev, eff, i + 1));
        } else {
            assert(cur.update(i, Event::Tombstone) =~= walked(ev, eff, i, i));
            assert(walked(ev, eff, i, n) =~= taken(ev, eff, i + 1));
        }
    }
}

/// What certified events say of a forwarded start: its parent is a later
/// start of its chain, or a tombstone.
pub(crate) proof fn lemma_cert_ptr(ev: Seq<Event>, eff: Seq<int>, cap: int, s: int)
    requires
        certified(ev, eff, cap),
        0 <= s < ev.len(),
        ev[s] is Start,
        fp(ev[s]) is Some,
    ensures
        s < target(ev, s) < ev.len(),
        ev[target(ev, s)] is Start ==> eff[target(ev, s)] == eff[s],
        ev[target(ev, s)] is Start || ev[target(ev, s)] is Tombstone,
{
    reveal(certified);
}

/// Certified events have a head for each event, and each start opens at or
/// before its event.
pub(crate) proof fn lemma_cert_basics(ev: Seq<Event>, eff: Seq<int>, cap: int)
    requires
        certified(ev, eff, cap),
    ensures
        eff.len() == ev.len(),
        forall|s: int| 0 <= s < ev.len() && (#[trigger] ev[s]) is Start ==> 0 <= eff[s] <= s,
{
    reveal(certified);
}

/// Certified events never close more nodes than they opened, nor have more
/// than `cap` open.
pub(crate) proof fn lemma_cert_diff(ev: Seq<Event>, eff: Seq<int>, cap: int, i: int)
    requires
        certified(ev, eff, cap),
        0 <= i < ev.len(),
    ensures
        0 <= diff(ev, eff, i) <= cap,
{
    reveal(certified);
    assert(0 <= starts_le(ev, eff, ev.len(), i) - finishes_le(ev, ev.len(), i) <= cap);
}

/// Whether [`build`](crate::build) replays `ev` with no node past its
/// limit: what [`Recorder::finish`] hands out.
pub closed spec fn replayable(ev: Seq<Event>) -> bool {
    exists|eff: Seq<int>| certified(ev, eff, START_CAP as int)
}

/// What [`replayable`] says, for the replay's proof.
pub(crate) proof fn lemma_replayable(ev: Seq<Event>)
    ensures
        replayable(ev) == (exists|eff: Seq<int>| certified(ev, eff, START_CAP as int)),
{
}

/// The error an event records, if it does.
pub open spec fn error_of(e: Event) -> Seq<ErrorKind> {
    match e {
        Event::Error { kind, .. } => seq![kind],
        _ => Seq::empty(),
    }
}

/// The errors `ev` records, in order.
pub open spec fn errors_in(ev: Seq<Event>) -> Seq<ErrorKind>
    decreases ev.len(),
{
    if ev.len() == 0 {
        Seq::empty()
    } else {
        errors_in(ev.drop_last()) + error_of(ev.last())
    }
}

/// Events that record the same errors place by place record the same.
pub(crate) proof fn lemma_errors_ext(a: Seq<Event>, b: Seq<Event>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> error_of(#[trigger] a[i]) == error_of(b[i]),
    ensures
        errors_in(a) == errors_in(b),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_errors_ext(a.drop_last(), b.drop_last());
        assert(error_of(a[a.len() - 1]) == error_of(b[b.len() - 1]));
    }
}

/// Abandoning the top node drops no error, and adds none.
pub(crate) proof fn lemma_abandon_errors(ev: Seq<Event>, eff: Seq<int>, fr: Seq<Frame>)
    requires
        wf(ev, eff, fr),
        fr.len() >= 2,
    ensures
        errors_in(abandon_ev(ev, fr)) == errors_in(ev),
{
    reveal(frames_ok);
    let f = fr[fr.len() - 1];
    let r = abandon_ev(ev, fr);
    if r.len() == ev.len() {
        lemma_errors_ext(ev, r);
    } else {
        lemma_errors_ext(ev.drop_last(), r);
        assert(ev.last() == ev[f.pos as int]);
    }
}

impl Recorder {
    /// The errors recorded so far, in order.
    pub(crate) closed spec fn errors(&self) -> Seq<ErrorKind> {
        errors_in(self.events@)
    }

    /// The invariant.
    pub(crate) closed spec fn inv(&self) -> bool {
        wf(self.events@, self.eff@, self.frames@)
    }
}

} // verus!

impl std::fmt::Debug for Recorder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Recorder")
            .field("events", &self.events)
            .field("frames", &self.frames)
            .finish_non_exhaustive()
    }
}

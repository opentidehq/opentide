//! The order in which a tenant's rules are prepared, sent and settled (#4597):
//! the loop behind [`drive_tenant_at_once`](super::driver::drive_tenant_at_once),
//! over [`Steps`], which does the work (the host, the requests, the
//! state's files). What the loop decides is which step comes next, and that
//! is what is proved: whatever the host answers, raises or stops, every
//! request sent is settled exactly once, in the order sent, with its own
//! answer, no rule that was not sent is settled, every rule of a window has
//! its turn, and nothing is prepared or sent once the host stopped or raised.

use vstd::prelude::*;

/// What came of the next rule when the window was filled.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Fill {
    /// No rule is left.
    End,
    /// The rule waits for the window before it to end; it opens the next.
    Waits,
    /// The host dealt with the rule: the next one.
    Next,
    /// The host dealt with the rule, and the tenant's others are left out.
    Stop,
    /// The rule is in the window, to be reported in its turn.
    Report,
    /// The rule is in the window, its request to be sent.
    Send,
    /// The host raised: the run stops, and the window is not sent.
    Raised,
}

/// A rule of a window.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Slot {
    /// Reported in its turn; nothing is sent for it.
    Report,
    /// Its request is sent with the window's.
    Sent,
}

/// Whether a rule is left to prepare once the window is filled.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Next {
    /// The rules are not known to be finished.
    More,
    /// No rule is left ([`Fill::End`]).
    Finished,
    /// The host left the tenant's others out ([`Fill::Stop`]).
    Stopped,
}

/// Whether the run goes on.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Going {
    /// The next rule.
    On,
    /// The tenant failed: its other rules are not attempted.
    Stop,
    /// The host raised: the run stops.
    Raised,
}

/// How a rule of a window that was sent is shown in its turn.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Render {
    /// The host renders it, and says whether the tenant goes on.
    Always,
    /// The tenant failed on a rule before it: rendered when the tenant took
    /// it, left out otherwise.
    WhenTaken,
    /// The host raised on a rule before it: left out.
    Never,
}

/// How a rule is shown once the run is *going*: a stop or a raise stops the
/// rendering, never the state.
#[verus_spec(r =>
    ensures
        r == shown_as(going),
)]
const fn render(going: Going) -> Render {
    match going {
        Going::On => Render::Always,
        Going::Stop => Render::WhenTaken,
        Going::Raised => Render::Never,
    }
}

/// Whether the run goes on once the host has answered *said* for a rule, in
/// a run that was *going*.
///
/// Proved: a run that stopped or raised never goes on again, and a raise is
/// never lost.
#[verus_spec(r =>
    ensures
        r == after_of(going, said),
        r == Going::On <==> going == Going::On && said == Going::On,
        r == Going::Raised <==> going == Going::Raised || said == Going::Raised,
)]
const fn after(going: Going, said: Going) -> Going {
    match (going, said) {
        (Going::Raised, _) | (_, Going::Raised) => Going::Raised,
        (Going::Stop, _) | (_, Going::Stop) => Going::Stop,
        (Going::On, Going::On) => Going::On,
    }
}

/// The requests of *window*, its rules each with a request or none.
///
/// Proved: each rule's own request is at its place among the window's requests
/// (`nth_sent`), where [`Steps::settle`] reads its answer, and there is no
/// other.
#[verus_spec(r =>
    ensures
        r@.len() == nth_sent(slots_of(window@), window@.len() as int),
        forall|at: int|
            0 <= at < window@.len() && slots_of(window@)[at] == Slot::Sent ==> *r@[nth_sent(
                slots_of(window@),
                at,
            ) as int] == request_of(#[trigger] window@[at])->Some_0,
)]
pub(super) fn requests<R, P>(window: &[Option<(R, Option<P>)>]) -> Vec<&P> {
    let mut out: Vec<&P> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= window@.len(),
            out@.len() == nth_sent(slots_of(window@), i as int),
            forall|at: int|
                0 <= at < i && slots_of(window@)[at] == Slot::Sent ==> nth_sent(
                    slots_of(window@),
                    at,
                ) < out@.len() && *out@[nth_sent(slots_of(window@), at) as int] == request_of(
                    #[trigger] window@[at],
                )->Some_0,
        decreases window@.len() - i,
    ))]
    while i < window.len() {
        if let Some((_, Some(request))) = &window[i] {
            out.push(request);
        }
        i += 1;
    }
    out
}

/// The work of the steps, as the driver writes it: [`Steps`] without the
/// contract.
pub(super) trait Work {
    /// [`Steps::fill`].
    fn fill(&mut self, first: bool) -> Fill;
    /// [`Steps::send`].
    fn send(&mut self);
    /// [`Steps::settle`].
    fn settle(&mut self, at: usize, nth: usize, render: Render) -> Going;
    /// [`Steps::report`].
    fn report(&mut self, at: usize, render: Render) -> Going;
}

/// A tenant's rules, as the loop drives them.
#[verus_verify(external_body)]
pub(super) struct Tenant<'a>(pub(super) &'a mut dyn Work);

/// Drives the rules of *steps* in windows of up to *width* requests (0 is
/// 1), until none is left, the tenant fails or the host raises
/// ([`Going::Raised`]).
///
/// Proved, for every host and every answer, over the rules' `Log`, when the
/// rules are finite (`Steps::finite`: an endless iterator is driven for as
/// long as the host lets it):
/// - the requests settled are the requests sent, each exactly once and in the
///   order they were sent, when the run stops early or the host raises too,
///   each with its own answer (`nth_sent`);
/// - the rules to report have their turn, each exactly once and in order;
/// - each is shown as the run was going (`shown_as`): rendered or reported
///   while the host goes on, and after a stop only when the tenant took it;
/// - nothing is sent after the host stopped or raised in a rule's turn, or
///   raised as it prepared one (`Log::stop`), and no rule is prepared
///   (`Steps::fill`'s `requires`);
/// - the run ends, and answers [`Going::On`] only when the rules are
///   finished, [`Going::Stop`] only when the host stopped, and
///   [`Going::Raised`] exactly when it raised.
#[verus_spec(r =>
    requires
        old(steps).log() == Log::start(),
        old(steps).finite(),
    ensures
        final(steps).log().settled == final(steps).log().sent,
        final(steps).log().sent.no_duplicates(),
        final(steps).log().reported == final(steps).log().due,
        final(steps).log().due.no_duplicates(),
        final(steps).log().shown_as_asked(),
        final(steps).log().stop matches Some(n) ==> final(steps).log().sent.len() == n,
        final(steps).log().stop is None <==> final(steps).log().said == Going::On,
        r == Going::On <==> final(steps).log().said == Going::On && final(steps).log().next
            == Next::Finished,
        r == Going::Stop <==> final(steps).log().said == Going::Stop || (final(steps).log().said
            == Going::On && final(steps).log().next == Next::Stopped),
        r == Going::Raised <==> final(steps).log().said == Going::Raised,
)]
pub(super) fn drive_windows<S: Steps>(steps: &mut S, width: usize) -> Going {
    let width = if width == 0 { 1 } else { width };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            width > 0,
            steps.finite(),
            steps.log().ended(),
            steps.log().open.len() == 0,
            steps.log().said == Going::On,
            steps.log().next == Next::More,
        decreases steps.left(),
    ))]
    loop {
        let mut slots: Vec<Slot> = Vec::new();
        let mut sends = 0;
        let mut next = Next::More;
        proof_decl! { let ghost left = steps.left(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                steps.log().next == Next::More,
                next == Next::More,
                width > 0,
                steps.finite(),
                steps.log().ended(),
                steps.log().open == slots@,
                steps.log().said == Going::On,
                sends <= width,
                sends > 0 ==> slots@.len() > 0,
                steps.left() <= left,
                slots@.len() > 0 ==> steps.left() < left,
            ensures
                steps.finite(),
                steps.log().ended(),
                steps.log().open == slots@,
                steps.log().said == Going::On,
                steps.log().next == next,
                next == Next::More ==> steps.left() < left,
            decreases steps.left(),
        ))]
        while sends < width {
            match steps.fill(slots.is_empty()) {
                Fill::End => {
                    next = Next::Finished;
                    break;
                }
                Fill::Stop => {
                    next = Next::Stopped;
                    break;
                }
                Fill::Waits => break,
                Fill::Next => {}
                Fill::Report => slots.push(Slot::Report),
                Fill::Send => {
                    slots.push(Slot::Sent);
                    sends += 1;
                }
                Fill::Raised => return Going::Raised,
            }
        }
        match (drive_window(steps, &slots), next) {
            (Going::On, Next::More) => {}
            (Going::On, Next::Stopped) => return Going::Stop,
            (going, _) => return going,
        }
    }
}

/// Sends the requests of the window *slots*, then ends its rules in order,
/// each in its turn, whatever the host said of those before it.
///
/// Proved: the window's requests are sent once, and settled once each, in
/// order, with their own answers; its other rules have their turn once each.
#[verus_spec(r =>
    requires
        old(steps).log().ended(),
        old(steps).log().open == slots@,
        old(steps).log().said == Going::On,
    ensures
        final(steps).log().ended(),
        final(steps).log().open.len() == 0,
        final(steps).log().next == old(steps).log().next,
        final(steps).log().said == r,
        final(steps).log().sent == old(steps).log().sent + turns_of(
            old(steps).log().window,
            slots@,
            Slot::Sent,
            slots@.len() as int,
        ),
        final(steps).log().due == old(steps).log().due + turns_of(
            old(steps).log().window,
            slots@,
            Slot::Report,
            slots@.len() as int,
        ),
        final(steps).left() == old(steps).left(),
        final(steps).finite() == old(steps).finite(),
)]
fn drive_window<S: Steps>(steps: &mut S, slots: &[Slot]) -> Going {
    steps.send();
    let mut going = Going::On;
    let mut at = 0;
    let mut nth = 0;
    proof_decl! {
        let ghost window = old(steps).log().window;
        let ghost log = steps.log();
    }
    proof! {
        lemma_before(old(steps).log().sent, window, slots@, Slot::Sent);
        lemma_before(old(steps).log().due, window, slots@, Slot::Report);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= slots@.len(),
            nth == nth_sent(slots@, at as int),
            nth <= at,
            log.window == window + 1,
            log.now == slots@,
            steps.log().window == log.window,
            steps.log().open == log.open,
            steps.log().now == log.now,
            steps.log().next == log.next,
            steps.log().sent == log.sent,
            steps.log().due == log.due,
            steps.log().settled == old(steps).log().sent + turns_of(
                window,
                slots@,
                Slot::Sent,
                at as int,
            ),
            steps.log().reported == old(steps).log().due + turns_of(
                window,
                slots@,
                Slot::Report,
                at as int,
            ),
            steps.log().shown_as_asked(),
            steps.log().said == going,
            steps.log().stopped_there(),
            steps.left() == old(steps).left(),
            steps.finite() == old(steps).finite(),
        decreases slots@.len() - at,
    ))]
    while at < slots.len() {
        let said = match slots[at] {
            Slot::Sent => {
                let said = steps.settle(at, nth, render(going));
                nth += 1;
                said
            }
            Slot::Report => steps.report(at, render(going)),
        };
        going = after(going, said);
        at += 1;
        proof! {
            assert(steps.log().settled =~= old(steps).log().sent + turns_of(
                window,
                slots@,
                Slot::Sent,
                at as int,
            ));
            assert(steps.log().reported =~= old(steps).log().due + turns_of(
                window,
                slots@,
                Slot::Report,
                at as int,
            ));
        }
    }
    going
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// How a rule is to be shown in a run that is `going`.
pub(super) open spec fn shown_as(going: Going) -> Render {
    match going {
        Going::On => Render::Always,
        Going::Stop => Render::WhenTaken,
        Going::Raised => Render::Never,
    }
}

/// Whether a run that was `going` goes on after `said`: the first stop or
/// raise stays, and a raise outweighs a stop.
pub(super) open spec fn after_of(going: Going, said: Going) -> Going {
    if going == Going::Raised || said == Going::Raised {
        Going::Raised
    } else if going == Going::Stop || said == Going::Stop {
        Going::Stop
    } else {
        Going::On
    }
}

/// What a run did, by the steps it took: each rule as its window and its place
/// there, so no two are the same. A normal build erases all that reads it.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Log {
    /// How many windows were sent.
    pub(super) window: nat,
    /// The rules prepared for the next window, not sent yet.
    pub(super) open: Seq<Slot>,
    /// The rules of the window sent last.
    pub(super) now: Seq<Slot>,
    /// The requests sent, in order.
    pub(super) sent: Seq<(nat, int)>,
    /// The requests settled, their state written, in order.
    pub(super) settled: Seq<(nat, int)>,
    /// The rules to report of the windows sent, in order.
    pub(super) due: Seq<(nat, int)>,
    /// The rules to report that had their turn, in order.
    pub(super) reported: Seq<(nat, int)>,
    /// For each rule that had its turn, how the run was going before it and
    /// how it was shown.
    pub(super) shown: Seq<(Going, Render)>,
    /// What the host said so far, but for [`Fill::Stop`] ([`Self::next`]).
    pub(super) said: Going,
    /// What filling the window said of the rules left.
    pub(super) next: Next,
    /// How many requests were sent when the host first stopped or raised.
    pub(super) stop: Option<nat>,
}

#[cfg(verus_keep_ghost)]
impl Log {
    /// Nothing done yet.
    pub(super) open spec fn start() -> Self {
        Log {
            window: 0,
            open: Seq::empty(),
            now: Seq::empty(),
            sent: Seq::empty(),
            settled: Seq::empty(),
            due: Seq::empty(),
            reported: Seq::empty(),
            shown: Seq::empty(),
            said: Going::On,
            next: Next::More,
            stop: None,
        }
    }

    /// After the host said `said`.
    pub(super) open spec fn heard(self, said: Going) -> Self {
        Log {
            said: after_of(self.said, said),
            stop: if self.stop is None && said != Going::On {
                Some(self.sent.len())
            } else {
                self.stop
            },
            ..self
        }
    }

    /// After a rule was taken and prepared as `fill`.
    pub(super) open spec fn filled(self, fill: Fill) -> Self {
        match fill {
            Fill::End => Log { next: Next::Finished, ..self },
            Fill::Stop => Log { next: Next::Stopped, ..self },
            Fill::Waits | Fill::Next => self,
            Fill::Report => Log { open: self.open.push(Slot::Report), ..self },
            Fill::Send => Log { open: self.open.push(Slot::Sent), ..self },
            Fill::Raised => self.heard(Going::Raised),
        }
    }

    /// After the rules prepared, all of them and no other, went as a window.
    pub(super) open spec fn sent_open(self) -> Self {
        let n = self.open.len() as int;
        Log {
            window: self.window + 1,
            open: Seq::empty(),
            now: self.open,
            sent: self.sent + turns_of(self.window, self.open, Slot::Sent, n),
            due: self.due + turns_of(self.window, self.open, Slot::Report, n),
            ..self
        }
    }

    /// After the turn of the rule at `at` of the window, shown as `render`,
    /// of which the host said `said`.
    pub(super) open spec fn turned(self, at: int, render: Render, said: Going) -> Self {
        let turn = ((self.window - 1) as nat, at);
        let shown = self.shown.push((self.said, render));
        if self.now[at] == Slot::Sent {
            Log { settled: self.settled.push(turn), shown, ..self }.heard(said)
        } else {
            Log { reported: self.reported.push(turn), shown, ..self }.heard(said)
        }
    }

    /// Each rule that had its turn was shown as the run was going.
    pub(super) open spec fn shown_as_asked(self) -> bool {
        &&& self.shown.len() == self.settled.len() + self.reported.len()
        &&& forall|i: int|
            0 <= i < self.shown.len() ==> (#[trigger] self.shown[i]).1 == shown_as(self.shown[i].0)
    }

    /// Nothing was sent since the host stopped or raised.
    pub(super) open spec fn stopped_there(self) -> bool {
        &&& self.stop is None <==> self.said == Going::On
        &&& self.stop matches Some(n) ==> self.sent.len() == n
    }

    /// Every rule of the windows sent had its turn, once and in order.
    pub(super) open spec fn ended(self) -> bool {
        &&& self.settled == self.sent
        &&& self.reported == self.due
        &&& self.sent.no_duplicates()
        &&& self.due.no_duplicates()
        &&& before(self.sent, self.window)
        &&& before(self.due, self.window)
        &&& self.shown_as_asked()
        &&& self.stopped_there()
    }
}

/// The request of a window's rule, when it has one.
pub(super) open spec fn request_of<R, P>(rule: Option<(R, Option<P>)>) -> Option<P> {
    match rule {
        Some((_, request)) => request,
        None => None,
    }
}

/// The rules of a window, by whether each has a request.
pub(super) open spec fn slots_of<R, P>(window: Seq<Option<(R, Option<P>)>>) -> Seq<Slot> {
    Seq::new(
        window.len(),
        |at: int|
            if request_of(window[at]) is Some {
                Slot::Sent
            } else {
                Slot::Report
            },
    )
}

/// How many of the first `n` rules of a window are sent: the place among the
/// window's answers of the rule at `n`, when it is.
pub(super) open spec fn nth_sent(slots: Seq<Slot>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        nth_sent(slots, n - 1) + if slots[n - 1] == Slot::Sent {
            1nat
        } else {
            0nat
        }
    }
}

/// The rules that are `slot` among the first `n` of the window numbered
/// `window`.
pub(super) open spec fn turns_of(window: nat, slots: Seq<Slot>, slot: Slot, n: int) -> Seq<
    (nat, int),
>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if slots[n - 1] == slot {
        turns_of(window, slots, slot, n - 1).push((window, n - 1))
    } else {
        turns_of(window, slots, slot, n - 1)
    }
}

/// Whether every rule of `turns` went in a window before `window`.
pub(super) open spec fn before(turns: Seq<(nat, int)>, window: nat) -> bool {
    forall|i: int| 0 <= i < turns.len() ==> (#[trigger] turns[i]).0 < window
}

/// The rules of a window are its own, each once.
proof fn lemma_turns_of(window: nat, slots: Seq<Slot>, slot: Slot, n: int)
    ensures
        turns_of(window, slots, slot, n).no_duplicates(),
        forall|i: int|
            0 <= i < turns_of(window, slots, slot, n).len() ==> (#[trigger] turns_of(
                window,
                slots,
                slot,
                n,
            )[i]).0 == window && turns_of(window, slots, slot, n)[i].1 < n,
    decreases n,
{
    if n > 0 {
        lemma_turns_of(window, slots, slot, n - 1);
    }
}

/// The rules of the windows before `window`, then its own, are each there
/// once.
proof fn lemma_before(turns: Seq<(nat, int)>, window: nat, slots: Seq<Slot>, slot: Slot)
    requires
        turns.no_duplicates(),
        before(turns, window),
    ensures
        (turns + turns_of(window, slots, slot, slots.len() as int)).no_duplicates(),
        before(turns + turns_of(window, slots, slot, slots.len() as int), window + 1),
{
    lemma_turns_of(window, slots, slot, slots.len() as int);
}

/// What [`drive_windows`] drives: the work of each step. What each `ensures`
/// says of `log` is what the step does, trusted of the one implementation
/// (`driver`'s `Windows`), which keeps the window itself: no step is told what
/// is in it but by the steps before. The loop is proved over it.
pub(super) trait Steps {
    /// What the run did so far.
    spec fn log(&self) -> Log;

    /// Whether the rules end: false of an endless iterator, of which `left`
    /// says nothing.
    spec fn finite(&self) -> bool;

    /// How many rules are left to prepare, when they are finite.
    spec fn left(&self) -> nat;

    /// Takes the next rule and prepares it into the window, `first` whether
    /// the window is still empty: a rule waits only for others. Never once the
    /// host stopped or raised, or once no rule is left.
    fn fill(&mut self, first: bool) -> (r: Fill)
        requires
            old(self).log().said == Going::On,
            old(self).log().next == Next::More,
            first == (old(self).log().open.len() == 0),
        ensures
            final(self).log() == old(self).log().filled(r),
            final(self).finite() == old(self).finite(),
            r == Fill::Waits ==> !first,
            old(self).finite() ==> final(self).left() <= old(self).left(),
            old(self).finite() && (r == Fill::Next || r == Fill::Stop || r == Fill::Report || r
                == Fill::Send) ==> final(self).left() < old(self).left(),
    ;

    /// Sends the requests of the window at once (none is no call of the host),
    /// and takes their answers. Never once the host stopped or raised.
    fn send(&mut self)
        requires
            old(self).log().said == Going::On,
        ensures
            final(self).log() == old(self).log().sent_open(),
            final(self).finite() == old(self).finite(),
            final(self).left() == old(self).left(),
    ;

    /// Settles the rule at `at` of the window with the answer to its request,
    /// the `nth` of the window's, writes its state, and shows it as `render`
    /// says: whether the host goes on.
    fn settle(&mut self, at: usize, nth: usize, render: Render) -> (r: Going)
        requires
            old(self).log().window > 0,
            at < old(self).log().now.len(),
            old(self).log().now[at as int] == Slot::Sent,
            nth == nth_sent(old(self).log().now, at as int),
            render == shown_as(old(self).log().said),
        ensures
            final(self).log() == old(self).log().turned(at as int, render, r),
            final(self).finite() == old(self).finite(),
            final(self).left() == old(self).left(),
    ;

    /// Gives the rule at `at` of the window, for which nothing was sent, its
    /// turn: reported when `render` is [`Render::Always`], left out otherwise.
    /// Whether the host goes on.
    fn report(&mut self, at: usize, render: Render) -> (r: Going)
        requires
            old(self).log().window > 0,
            at < old(self).log().now.len(),
            old(self).log().now[at as int] == Slot::Report,
            render == shown_as(old(self).log().said),
        ensures
            final(self).log() == old(self).log().turned(at as int, render, r),
            final(self).finite() == old(self).finite(),
            final(self).left() == old(self).left(),
    ;
}

/// What the driver did, by the trusted steps below: not modelled.
uninterp spec fn tenant_log(tenant: &Tenant<'_>) -> Log;

/// Whether the driver's rules end: not modelled.
uninterp spec fn tenant_finite(tenant: &Tenant<'_>) -> bool;

/// The rules the driver has left: not modelled.
uninterp spec fn tenant_left(tenant: &Tenant<'_>) -> nat;

impl Steps for Tenant<'_> {
    closed spec fn log(&self) -> Log {
        tenant_log(self)
    }

    closed spec fn finite(&self) -> bool {
        tenant_finite(self)
    }

    closed spec fn left(&self) -> nat {
        tenant_left(self)
    }

    #[verifier::external_body]
    fn fill(&mut self, first: bool) -> (r: Fill) {
        self.0.fill(first)
    }

    #[verifier::external_body]
    fn send(&mut self) {
        self.0.send();
    }

    #[verifier::external_body]
    fn settle(&mut self, at: usize, nth: usize, render: Render) -> (r: Going) {
        self.0.settle(at, nth, render)
    }

    #[verifier::external_body]
    fn report(&mut self, at: usize, render: Render) -> (r: Going) {
        self.0.report(at, render)
    }
}

} // verus!

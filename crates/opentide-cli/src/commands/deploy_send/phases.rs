//! What a platform's step does, and in which order: its rules sent, the rules
//! whose file is gone retired, then the definitions and the search macros that
//! left their files taken away.
//!
//! Every phase after the first deletes, so none may begin once the platform
//! failed or the run was interrupted (#4804). One rule that failed does not end
//! the platform: what it may still use is kept by the phase itself
//! (`definitions::rule_failed_on`, `splunk_macros::search_failed_on`).
//!
//! Proved with Verus, on [`next_phase`]: a phase begins only when it has work
//! and the phase before it ended well, always later in the order, and none
//! with work is passed over. A normal build erases the specs and proofs.

use vstd::prelude::*;

/// One phase of a platform's step, in the order they run.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    /// The rules, and the definitions and macros they use.
    Send,
    /// The rules whose file is gone.
    Retire,
    /// The Falco definitions that left `sysdig.toml`: after the retired rules,
    /// so that one no rule names any more can go (#3547).
    Definitions,
    /// The search macros that left `splunk.toml`, after the saved searches
    /// (splunk-macros-1.0, "Ordering").
    Macros,
}

/// Which phases have anything to do.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per phase, each named by it"
)]
pub(crate) struct Work {
    pub(crate) send: bool,
    pub(crate) retire: bool,
    pub(crate) definitions: bool,
    pub(crate) macros: bool,
}

/// The phase that begins next. `ended`: the phase that ran last, and whether
/// it ended well (it returned no failure, and the run was not interrupted);
/// `None` before the first.
#[verus_spec(r => ensures follows(ended, work, r))]
pub(super) fn next_phase(ended: Option<(Phase, bool)>, work: Work) -> Option<Phase> {
    let after = match ended {
        Some((_, false)) => return None,
        Some((Phase::Send, true)) => 1,
        Some((Phase::Retire, true)) => 2,
        Some((Phase::Definitions, true)) => 3,
        Some((Phase::Macros, true)) => 4,
        None => 0,
    };
    if after < 1 && work.send {
        Some(Phase::Send)
    } else if after < 2 && work.retire {
        Some(Phase::Retire)
    } else if after < 3 && work.definitions {
        Some(Phase::Definitions)
    } else if after < 4 && work.macros {
        Some(Phase::Macros)
    } else {
        None
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Phase {
    /// Its place in the order.
    pub(crate) open spec fn place(self) -> int {
        match self {
            Phase::Send => 0,
            Phase::Retire => 1,
            Phase::Definitions => 2,
            Phase::Macros => 3,
        }
    }
}

impl Work {
    pub(crate) open spec fn has(self, phase: Phase) -> bool {
        match phase {
            Phase::Send => self.send,
            Phase::Retire => self.retire,
            Phase::Definitions => self.definitions,
            Phase::Macros => self.macros,
        }
    }
}

/// The last phase did not end well.
pub(crate) open spec fn stopped(ended: Option<(Phase, bool)>) -> bool {
    ended matches Some((_, well)) && !well
}

/// `phase` is later than the one that ended.
pub(crate) open spec fn is_later(ended: Option<(Phase, bool)>, phase: Phase) -> bool {
    ended matches Some((last, _)) ==> last.place() < phase.place()
}

/// `next` is the phase that may follow `ended`: nothing after a phase that did
/// not end well, else the first later one with work.
pub(crate) open spec fn follows(
    ended: Option<(Phase, bool)>,
    work: Work,
    next: Option<Phase>,
) -> bool {
    match next {
        Some(phase) => {
            &&& !stopped(ended)
            &&& work.has(phase)
            &&& is_later(ended, phase)
            &&& forall|other: Phase| #[trigger]
                work.has(other) && is_later(ended, other) ==> phase.place() <= other.place()
        },
        None => stopped(ended) || forall|other: Phase|
            is_later(ended, other) ==> !#[trigger] work.has(other),
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: Work = Work {
        send: true,
        retire: true,
        definitions: true,
        macros: true,
    };

    fn run(work: Work, fails: Option<Phase>) -> Vec<Phase> {
        let mut ran = Vec::new();
        let mut ended = None;
        while let Some(phase) = next_phase(ended, work) {
            ran.push(phase);
            ended = Some((phase, fails != Some(phase)));
        }
        ran
    }

    #[test]
    fn the_phases_run_in_order_and_one_without_work_is_passed_over() {
        use Phase::{Definitions, Macros, Retire, Send};
        assert_eq!(run(ALL, None), [Send, Retire, Definitions, Macros]);
        assert_eq!(
            run(
                Work {
                    send: false,
                    definitions: false,
                    ..ALL
                },
                None
            ),
            [Retire, Macros]
        );
        assert_eq!(
            run(
                Work {
                    retire: false,
                    macros: false,
                    ..ALL
                },
                None
            ),
            [Send, Definitions]
        );
    }

    #[test]
    fn nothing_is_retired_or_taken_away_after_a_phase_that_did_not_end_well() {
        use Phase::{Definitions, Macros, Retire, Send};
        assert_eq!(run(ALL, Some(Send)), [Send]);
        assert_eq!(run(ALL, Some(Retire)), [Send, Retire]);
        assert_eq!(run(ALL, Some(Definitions)), [Send, Retire, Definitions]);
        assert_eq!(run(ALL, Some(Macros)), [Send, Retire, Definitions, Macros]);
    }
}

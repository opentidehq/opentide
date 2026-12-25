//! The per-run cap (`specs/backtest.md`, The alert model: per-run cap).

use vstd::prelude::*;

use super::unit::Candidate;
use crate::backtest::alert_model::{Cap, Past};

/// What a run raises, and what it leaves for the next run.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Capped {
    /// The alerts raised, in order.
    pub raised: Vec<Candidate>,
    /// The candidates folded into the next run ([`Past::Fold`]).
    pub carry: Vec<Candidate>,
}

/// Applies `cap` to `candidates`.
///
/// - Within the cap (`len <= n`) nothing changes.
/// - [`Past::Summary`]: `n - 1` alerts and a summary alert, `n` in all (the
///   summary has an empty key); a cap of 0 raises nothing.
/// - [`Past::Drop`]: the first `n`.
/// - [`Past::Fold`]: the first `n`; the rest wait for the next run.
///
/// The split is [`split`]'s, which is proved.
// unproved(pending #5281)
pub(super) fn apply(cap: Option<&Cap>, candidates: Vec<Candidate>) -> Capped {
    let Some(cap) = cap else {
        return Capped {
            raised: candidates,
            carry: Vec::new(),
        };
    };
    let Split {
        mut raised,
        summed,
        carry,
    } = split(cap, candidates);
    if let Some(first) = summed.first() {
        raised.push(Candidate {
            at: first.at,
            key: Vec::new(),
            suppress_key: Vec::new(),
            consumed: summed.into_iter().flat_map(|c| c.consumed).collect(),
            summary: true,
        });
    }
    Capped { raised, carry }
}

/// The candidates of one run, split at its cap.
#[verus_verify]
struct Split<T> {
    /// Raised, each as its own alert.
    raised: Vec<T>,
    /// Raised together, as one summary alert; none when empty.
    summed: Vec<T>,
    /// Left for the next run.
    carry: Vec<T>,
}

/// Splits `candidates` at `cap`. Proved: the alerts (the summary is one) are
/// `min(len, n)`, in the order of the candidates. Under `Fold` every candidate
/// is raised or carried, and under `Summary` every one is in an alert, unless
/// the cap is 0; no summary is raised within the cap. Under `Drop` those past the cap are in none, and nothing but
/// `Fold` carries.
#[verus_spec(r =>
    ensures
        r.raised@.len() + (if r.summed@.len() > 0 { 1int } else { 0 }) == if candidates@.len()
            <= cap.n { candidates@.len() as int } else { cap.n as int },
        r.raised@ == candidates@.take(r.raised@.len() as int),
        r.summed@.len() > 0 ==> candidates@.len() > cap.n,
        cap.past is Fold ==> r.raised@ + r.carry@ == candidates@ && r.summed@.len() == 0,
        cap.past is Summary && cap.n > 0 ==> r.raised@ + r.summed@ == candidates@,
        !(cap.past is Summary) ==> r.summed@.len() == 0,
        !(cap.past is Fold) ==> r.carry@.len() == 0,
)]
fn split<T>(cap: &Cap, mut candidates: Vec<T>) -> Split<T> {
    let mut summed = Vec::new();
    let mut carry = Vec::new();
    proof_decl! { let ghost all = candidates@; }
    let n = cap.n as usize;
    if candidates.len() > n {
        match cap.past {
            Past::Drop => candidates.truncate(n),
            Past::Fold => carry = candidates.split_off(n),
            Past::Summary if n == 0 => candidates.clear(),
            Past::Summary => summed = candidates.split_off(n - 1),
        }
    }
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(candidates@ + carry@ =~= all || !(cap.past is Fold));
        assert(candidates@ + summed@ =~= all || !(cap.past is Summary && cap.n > 0));
        assert(candidates@ =~= all.take(candidates@.len() as int));
    }
    Split {
        raised: candidates,
        summed,
        carry,
    }
}

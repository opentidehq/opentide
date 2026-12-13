//! The per-run cap (`specs/backtest.md`, The alert model: per-run cap).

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
pub(super) fn apply(cap: Option<&Cap>, mut candidates: Vec<Candidate>) -> Capped {
    let Some(cap) = cap else {
        return Capped {
            raised: candidates,
            carry: Vec::new(),
        };
    };
    let n = usize::try_from(cap.n).unwrap_or(usize::MAX);
    if candidates.len() <= n {
        return Capped {
            raised: candidates,
            carry: Vec::new(),
        };
    }
    match cap.past {
        Past::Summary => {
            let keep = n.saturating_sub(1);
            if n == 0 {
                candidates.clear();
            } else {
                let rest = candidates.split_off(keep);
                let at = rest.first().map(|candidate| candidate.at);
                if let Some(at) = at {
                    candidates.push(Candidate {
                        at,
                        key: Vec::new(),
                        suppress_key: Vec::new(),
                        consumed: rest.into_iter().flat_map(|c| c.consumed).collect(),
                        summary: true,
                    });
                }
            }
            Capped {
                raised: candidates,
                carry: Vec::new(),
            }
        }
        Past::Drop => {
            candidates.truncate(n);
            Capped {
                raised: candidates,
                carry: Vec::new(),
            }
        }
        Past::Fold => {
            let carry = candidates.split_off(n);
            Capped {
                raised: candidates,
                carry,
            }
        }
    }
}

//! What turns a rule off: `guardrails` (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, History, rows_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, lacking, lemma_open_both, lemma_open_flat};
#[cfg(verus_keep_ghost)]
use crate::held::is_home;
use crate::module::Choice;
use crate::option::{limit, span_above};
use crate::past::Past;
#[cfg(verus_keep_ghost)]
use crate::past::{counts_of, is_now, raised_is};
use crate::scope::Here;
use crate::units::rows_given;
#[cfg(verus_keep_ghost)]
use crate::units::starts;
#[cfg(verus_keep_ghost)]
use crate::view::{guardrails_of, limit_of, module_of, span_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_guardrail;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::open_in;

/// How many rows each guardrail's plan gives in this run.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        is_home(*w),
        w.left == module_of(*w.module).plans.dom().len(),
        rule.guardrails == guardrails_of(*rails),
    ensures
        forall|f: World| #[trigger] starts(*w, by, f) ==> match r {
            Ok(r) => r@.map_values(|n: usize| n as nat) == formal::guarded(f, rule),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
        r matches Ok(r) ==> r@.len() == rails@.len(),
)]
pub(crate) fn guarded(
    w: &Here<'_>,
    rails: &Vec<(Choice<u64>, Choice<i64>, Option<String>)>,
    by: Option<&String>,
) -> Result<Vec<usize>, Ended> {
    let mut out: Vec<usize> = Vec::with_capacity(rails.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_home(*w),
            i <= rails@.len(),
            out@.len() == i,
            w.left == module_of(*w.module).plans.dom().len(),
            rule.guardrails == guardrails_of(*rails),
            forall|f: World, k: int| #[trigger] starts(*w, by, f) && 0 <= k < i ==> #[trigger] out@[k]
                == formal::guarded(f, rule)[k],
        decreases rails@.len() - i,
    ))]
    while i < rails.len() {
        let n = match &rails[i].2 {
            None => 0,
            Some(plan) => match rows_given(w, plan.as_str(), by) {
                Ok(rows) => {
                    proof! {
                        assert forall|f: World| #[trigger] starts(*w, by, f) implies rows_of(
                            f.module, plan@, f.env, f.run) == Ok::<_, opentide_semantics::env::Stop>(
                            crate::table::lines_of(rows@)) by {}
                        assert(crate::table::lines_of(rows@).len() == rows@.len());
                    }
                    rows.len()
                }
                Err(Ended::Lacks(what)) => return Err(Ended::Lacks(what)),
                Err(_) => 0,
            },
        };
        proof! {
            assert forall|f: World| #[trigger] starts(*w, by, f) implies n == formal::guarded(f, rule)[i as int] by {
                assert(rule.guardrails[i as int].2 == match rails@[i as int].2 {
                    Some(v) => Some(v@),
                    None => None,
                });
            }
        }
        out.push(n);
        i += 1;
    }
    proof! {
        assert forall|f: World| #[trigger] starts(*w, by, f) implies out@.map_values(|n: usize| n as nat)
            == formal::guarded(f, rule) by {
            assert(out@.map_values(|n: usize| n as nat) =~= formal::guarded(f, rule));
        }
    }
    Ok(out)
}

verus! {

/// How many alerts were raised after a time.
pub open(crate) spec fn raised_since(of: Seq<formal::Raised>, from: int) -> nat {
    of.filter(|r: formal::Raised| r.at > from).len()
}

/// One more.
proof fn lemma_raised_since(of: Seq<formal::Raised>, i: int, from: int)
    requires
        0 <= i < of.len(),
    ensures
        raised_since(of.take(i + 1), from) == raised_since(of.take(i), from) + if of[i].at > from {
            1int
        } else {
            0
        },
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
    reveal(Seq::filter);
}

/// Whether the guardrail with this number is broken.
pub open(crate) spec fn breaks(f: World, rule: means::Alert, h: History, i: int) -> bool {
    let (n, per, of) = rule.guardrails[i];
    let from = f.run.now - taken(f.env, per);
    taken(f.env, n) < match of {
        None => raised_since(h.raised, from),
        Some(_) => formal::since(h.counts, i, from),
    }
}

} // verus!

/// How many alerts were raised after a time.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(rule): Ghost<means::Alert>,
    ensures
        forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) ==> r == raised_since(
            h.raised, from as int),
)]
fn alerts_since(past: &Past, from: i128) -> u128 {
    let mut n: usize = 0;
    let mut i: usize = 0;
    proof! {
        assert forall|h: History| raised_since(#[trigger] h.raised.take(0), from as int) == 0 by {
            reveal(Seq::filter);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= past.raised@.len(),
            forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) ==> n == raised_since(
                h.raised.take(i as int), from as int),
        decreases past.raised@.len() - i,
    ))]
    while i < past.raised.len() {
        let is = i128::from(past.raised[i].at) > from;
        proof! {
            assert forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) implies raised_since(
                h.raised.take(i + 1), from as int) == n + if is { 1int } else { 0 } by {
                assert(raised_is(past.raised@[i as int], h.raised[i as int], f, rule));
                lemma_raised_since(h.raised, i as int, from as int);
            }
        }
        if is {
            n += 1;
        }
        i += 1;
    }
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) implies h.raised.take(
            i as int) == h.raised by {
            assert(h.raised.take(i as int) =~= h.raised);
        }
    }
    n as u128
}

/// How many rows a guardrail's plan gave after a time.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        forall|k: int| 0 <= k < counts@.len() ==> nth < (#[trigger] counts@[k]).1@.len(),
    ensures
        r == formal::since(counts_of(counts@), nth as int, from as int),
)]
fn rows_since(counts: &Vec<(i64, Vec<usize>)>, nth: usize, from: i128) -> u128 {
    let mut n: u128 = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost all = counts_of(counts@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= counts@.len(),
            all == counts_of(counts@),
            forall|k: int| 0 <= k < counts@.len() ==> nth < (#[trigger] counts@[k]).1@.len(),
            n <= i * 0xffff_ffff_ffff_ffff,
            n == formal::since(all.take(i as int), nth as int, from as int),
        decreases counts@.len() - i,
    ))]
    while i < counts.len() {
        let one = &counts[i];
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
        }
        if i128::from(one.0) > from {
            n += one.1[nth] as u128;
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    n
}

/// Whether a guardrail is broken.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        are_open(*w.env, each_guardrail(guardrails_of(*rails)).flatten()),
        rule.guardrails == guardrails_of(*rails),
        forall|k: int| 0 <= k < past.counts@.len() ==> (#[trigger] past.counts@[k]).1@.len()
            == rails@.len(),
    ensures
        match r {
            Ok(r) => forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule)
                ==> r == formal::broken(f, rule, h),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
pub(crate) fn broken(
    w: &Here<'_>,
    rails: &Vec<(Choice<u64>, Choice<i64>, Option<String>)>,
    past: &Past,
) -> Result<bool, Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            are_open(*w.env, each_guardrail(guardrails_of(*rails)).flatten()),
            i <= rails@.len(),
            rule.guardrails == guardrails_of(*rails),
            forall|k: int| 0 <= k < past.counts@.len() ==> (#[trigger] past.counts@[k]).1@.len()
                == rails@.len(),
            forall|f: World, h: History, k: int| #[trigger] is_now(*w, *past, f, h, rule) && 0 <= k < i
                ==> !#[trigger] breaks(f, rule, h, k),
        decreases rails@.len() - i,
    ))]
    while i < rails.len() {
        let rail = &rails[i];
        proof! {
            let all = each_guardrail(guardrails_of(*rails));
            assert(all[i as int] == open_in(limit_of(rail.0)) + open_in(span_of(rail.1)));
            lemma_open_flat(*w.env, all, i as int);
            lemma_open_both(*w.env, open_in(limit_of(rail.0)), open_in(span_of(rail.1)));
        }
        let (n, per) = (limit(w.env, &rail.0)?, span_above(w.env, &rail.1)?);
        let from = i128::from(w.times.now) - i128::from(per);
        let many = match rail.2 {
            None => {
                proof_with! { Ghost(*w), Ghost(rule) }
                let many = alerts_since(past, from);
                many
            }
            Some(_) => rows_since(&past.counts, i, from),
        };
        let is = u128::from(n) < many;
        proof! {
            assert(rule.guardrails[i as int].0 == limit_of(rail.0));
            assert(rule.guardrails[i as int].1 == span_of(rail.1));
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies is
                == breaks(f, rule, h, i as int) by {}
        }
        if is {
            proof! {
                assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies
                    formal::broken(f, rule, h) by {
                    assert(breaks(f, rule, h, i as int));
                    let rail = rule.guardrails[i as int];
                }
            }
            return Ok(true);
        }
        i += 1;
    }
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies
            !formal::broken(f, rule, h) by {
            assert forall|k: int| 0 <= k < rule.guardrails.len() implies !#[trigger] breaks(f, rule, h, k) by {}
            if formal::broken(f, rule, h) {
                let k = choose|k: int| 0 <= k < rule.guardrails.len() && {
                    let (n, per, of) = #[trigger] rule.guardrails[k];
                    let from = f.run.now - taken(f.env, per);
                    taken(f.env, n) < match of {
                        None => h.raised.filter(|r: formal::Raised| r.at > from).len(),
                        Some(_) => formal::since(h.counts, k, from),
                    }
                };
                assert(breaks(f, rule, h, k));
            }
        }
    }
    Ok(false)
}

//! What the parts of a rule make of the alerts that one run finds: "the parts
//! act in this order: […] `dedup`, `suppression`, `cap`" (specs/mir.md, "The
//! alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{is_home, lemma_alert, lemma_rule_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{
    self as formal, History, all_keyed, deduplicated, found_in, has_keys, let_through, waiting,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop, Table, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{dedup_opens, suppression_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

use crate::alike::{Keys, known_by};
#[cfg(verus_keep_ghost)]
use crate::alike::{keys_are, lacks_here};
#[cfg(verus_keep_ghost)]
use crate::cap::{_VERUS_VERIFIED_capped, capped_below, capped_of, plain, to_capped};
use crate::cap::{Capped, capped};
#[cfg(verus_keep_ghost)]
use crate::consumed::lemma_first_stop;
#[cfg(verus_keep_ghost)]
use crate::family::agrees;
#[cfg(verus_keep_ghost)]
use crate::fresh::{_VERUS_VERIFIED_fresh, limit_in, span_as};
use crate::fresh::{all_behind, fresh};
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, ends, lacking, lemma_open_both};
use crate::keyed::all_again;
#[cfg(verus_keep_ghost)]
use crate::keyed::row_keys_of;
use crate::module::{Alert, Dedup};
use crate::opening::opening;
#[cfg(verus_keep_ghost)]
use crate::opening::{_VERUS_VERIFIED_opening, joins_for};
use crate::option::{span, span_if};
use crate::past::{Found, Opened, Past};
#[cfg(verus_keep_ghost)]
use crate::past::{
    all_below, all_opened, all_rows_in, are_known, chosen_of, is_known, is_now, lemma_one_chosen,
    raised_are, raised_is, rows_in,
};
#[cfg(verus_keep_ghost)]
use crate::plans::tables_of;
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
#[cfg(verus_keep_ghost)]
use crate::shown::_VERUS_VERIFIED_payload;
use crate::suppressed::unsuppressed;
#[cfg(verus_keep_ghost)]
use crate::suppressed::{_VERUS_VERIFIED_unsuppressed, holds_back};
use crate::table::{Line, same_line};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::values_of;
#[cfg(verus_keep_ghost)]
use crate::view::{alert_of, cap_of, dedup_of, keyed_of, module_of, span_of, terms_of};
use crate::work::{compare_alerts, compare_raised};

/// Some rows again.
#[verus_spec(r =>
    ensures
        lines_of(r@) == lines_of(of@),
)]
pub(crate) fn lines_again(of: &Vec<Line>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == line_of(of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(same_line(&of[i]));
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= lines_of(of@)); }
    out
}

/// A list that may not be there, again.
#[verus_spec(r =>
    ensures
        match (r, *of) {
            (Some(r), Some(of)) => values_of(r) == values_of(of),
            (None, None) => true,
            _ => false,
        },
)]
fn key_again(of: &Option<Vec<Value>>) -> Option<Vec<Value>> {
    match of {
        Some(of) => Some(all_again(of)),
        None => None,
    }
}

/// Some keys again.
#[verus_spec(r =>
    ensures
        row_keys_of(r@) == row_keys_of(of@),
)]
fn row_keys_again(of: &Vec<Option<Vec<Value>>>) -> Vec<Option<Vec<Value>>> {
    let mut out: Vec<Option<Vec<Value>>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] row_keys_of(out@)[k] == row_keys_of(of@)[k],
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = row_keys_of(out@); }
        out.push(key_again(&of[i]));
        proof! {
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] row_keys_of(out@)[k] == row_keys_of(
                of@)[k] by {
                if k < i {
                    assert(row_keys_of(out@)[k] == was[k]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(row_keys_of(out@) =~= row_keys_of(of@)); }
    out
}

/// What an alert is known by, again.
#[verus_spec(r =>
    ensures
        forall|f: World, rule: means::Alert, rows: Table| #[trigger] keys_are(*of, f, rule, rows)
            ==> keys_are(r, f, rule, rows),
)]
fn keys_again(of: &Keys) -> Keys {
    Keys {
        dedup: key_again(&of.dedup),
        suppression: match &of.suppression {
            Some(of) => Some(row_keys_again(of)),
            None => None,
        },
        consumes: key_again(&of.consumes),
    }
}

/// An alert again.
#[verus_spec(r =>
    ensures
        rows_in(r) == rows_in(*of),
        forall|f: World, rule: means::Alert| #[trigger] is_known(*of, f, rule) ==> is_known(r, f, rule),
)]
pub(crate) fn found_again(of: &Found) -> Found {
    proof! { use_type_invariant(of); }
    Found {
        rows: lines_again(&of.rows),
        keys: keys_again(&of.keys),
        events: match &of.events {
            Some(all) => Some(all.again()),
            None => None,
        },
    }
}

verus! {

/// Whether one of some alerts has its keys.
pub open(crate) spec fn nth_keyed(f: World, rule: means::Alert, all: Seq<Table>) -> spec_fn(
    int,
) -> Fate<()> {
    |i: int| has_keys(f, rule, all[i])
}

/// The alerts that waited, and those that a run finds.
pub open(crate) spec fn together(past: Past, now: Seq<Vec<Line>>) -> Seq<Table> {
    tables_of(past.waiting@) + tables_of(now)
}

} // verus!

/// An alert with what it is known by.
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> ({
            let keyed = has_keys(f, alert_of(*rule), lines_of(rows@));
            match r {
                Ok(r) => keyed is Ok && is_known(r, f, alert_of(*rule)),
                Err(Ended::Lacks(what)) => lacking(*w.env, what),
                Err(why) => keyed is Err && ends(*w.env, why, keyed->Err_0),
            }
        }),
        r matches Ok(r) ==> rows_in(r) == lines_of(rows@),
)]
fn one_known(w: &Here<'_>, rule: &Alert, rows: &Vec<Line>) -> Result<Found, Ended> {
    let (keys, why) = known_by(w, rule, rows)?;
    match why {
        Some(why) => Err(why),
        None => {
            let looks = matches!(rule.dedup, Some(Dedup::SameEvents(_))) || rule.consumes.is_some();
            let events = if looks {
                Some(all_behind(rows, w.budget)?)
            } else {
                None
            };
            Ok(Found {
                rows: lines_again(rows),
                keys,
                events,
            })
        }
    }
}

/// The alerts that waited and those a run finds, with what each is known by.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> ({
            let keyed = all_keyed(f, alert_of(*rule), together(*past, now@));
            match r {
                Ok(_) => keyed is Ok,
                Err(Ended::Lacks(what)) => lacking(*w.env, what),
                Err(why) => keyed is Err && ends(*w.env, why, keyed->Err_0),
            }
        }),
        r matches Ok(r) ==> are_known(*w, r@, alert_of(*rule)) && all_rows_in(r@) == together(
            *past, now@),
)]
fn all_known(
    w: &Here<'_>,
    rule: &Alert,
    past: &Past,
    now: &Vec<Vec<Line>>,
) -> Result<Vec<Found>, Ended> {
    let waited = past.waiting.len();
    let mut out: Vec<Found> = Vec::new();
    let mut gone = false;
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof_decl! {
        let ghost all = together(*past, now@);
        let ghost formal_rule = alert_of(*rule);
    }
    proof! { assert(all_rows_in(out@) =~= all.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_home(*w),
            module_of(*w.module).alert == Some(alert_of(*rule)),
            waited == past.waiting@.len(),
            all == together(*past, now@),
            all.len() == waited + now@.len(),
            formal_rule == alert_of(*rule),
            i <= waited,
            j <= now@.len(),
            i < waited ==> j == 0,
            are_known(*w, out@, formal_rule),
            !gone ==> out@.len() == i + j && all_rows_in(out@) == all.take(i + j),
            forall|f: World| #[trigger] suits(*w, f) ==> ({
                let before = each((i + j) as nat, nth_keyed(f, formal_rule, all));
                if gone {
                    before is Err && before->Err_0 is Row
                } else {
                    before is Ok
                }
            }),
        decreases waited - i + now@.len() - j,
    ))]
    while i < waited || j < now.len() {
        let rows = if i < waited {
            &past.waiting[i]
        } else {
            &now[j]
        };
        proof_decl! {
            let ghost n = i + j;
            let ghost was = all_rows_in(out@);
        }
        proof! { assert(all[n] == lines_of(rows@)); }
        let found = one_known(w, rule, rows);
        proof! {
            assert forall|f: World| #[trigger] suits(*w, f) implies nth_keyed(f, formal_rule, all)(n)
                == has_keys(f, formal_rule, lines_of(rows@)) && all_keyed(f, formal_rule, all) == each(
                all.len(), nth_keyed(f, formal_rule, all)) by {}
            if let Err(ref why) = found {
                if !(*why is Lacks || *why is Row) {
                    assert forall|f: World| #[trigger] suits(*w, f) implies all_keyed(f, formal_rule, all) is Err
                        && ends(*w.env, *why, all_keyed(f, formal_rule, all)->Err_0) by {
                        lemma_first_stop(all.len(), nth_keyed(f, formal_rule, all), n as nat);
                    }
                }
            }
        }
        match found {
            Ok(found) => {
                out.push(found);
                proof! { assert(!gone ==> all_rows_in(out@) =~= all.take(n + 1)); }
            }
            // Its row goes, and a later one may still fail the run.
            Err(Ended::Row) => gone = true,
            Err(why) => return Err(why),
        }
        if i < waited {
            i += 1;
        } else {
            j += 1;
        }
    }
    proof! { assert(all.take(i + j) =~= all); }
    if gone {
        return Err(Ended::Row);
    }
    Ok(out)
}

/// The numbers from one up to another.
#[verus_spec(r =>
    requires
        from <= to,
    ensures
        r@ == Seq::new((to - from) as nat, |i: int| (from + i) as usize),
)]
fn numbers(from: usize, to: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(to - from);
    let mut i: usize = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to,
            out@.len() == i - from,
            forall|k: int| 0 <= k < i - from ==> #[trigger] out@[k] == from + k,
        decreases to - i,
    ))]
    while i < to {
        out.push(i);
        i += 1;
    }
    proof! { assert(out@ =~= Seq::new((to - from) as nat, |i: int| (from + i) as usize)); }
    out
}

/// Some numbers again.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn same_numbers(of: &Vec<usize>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ =~= of@.take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i]);
        i += 1;
    }
    out
}

/// The alerts that `dedup` leaves, by their numbers, and those that are open
/// still, where that changes.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_open(*w.env, dedup_opens(alert_of(*rule).dedup)),
        are_known(*w, all@, alert_of(*rule)),
        waited <= all@.len(),
        all_rows_in(all@).take(waited as int) == tables_of(past.waiting@),
    ensures
        match r {
            Ok((open, kept)) => {
                &&& all_below(kept@, all@.len() as int)
                &&& forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, alert_of(*rule))
                    ==> deduplicated(f, alert_of(*rule), h, all_rows_in(all@).skip(waited as int)) == Ok::<_, Stop>((
                    match open {
                        Some(open) => all_opened(open@),
                        None => h.open,
                    },
                    chosen_of(all_rows_in(all@), kept@),
                ))
            },
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn after_dedup(
    w: &Here<'_>,
    rule: &Alert,
    past: &Past,
    all: &Vec<Found>,
    waited: usize,
) -> Result<(Option<Vec<Opened>>, Vec<usize>), Ended> {
    proof_decl! { let ghost formal_rule = alert_of(*rule); }
    proof! { broadcast use lemma_open_both; }
    match &rule.dedup {
        None => {
            let kept = numbers(waited, all.len());
            proof! {
                assert(chosen_of(all_rows_in(all@), kept@) =~= all_rows_in(all@).skip(waited as int));
            }
            Ok((None, kept))
        }
        Some(dedup @ Dedup::Joins(open_for, at_most, _)) => {
            let (open_for, at_most) = (span(w.env, open_for)?, span_if(w.env, at_most)?);
            proof_decl! { let ghost d = formal_rule.dedup->0; }
            proof_with! { Ghost(d), Ghost(formal_rule) }
            let found = opening(w, dedup, past, all, waited, open_for, at_most);
            let (open, kept) = found?;
            Ok((Some(open), kept))
        }
        Some(dedup) => {
            let limit = match dedup {
                Dedup::SameEvents(limit) | Dedup::SameValues(_, limit) => span_if(w.env, limit)?,
                Dedup::Joins(..) => None,
            };
            let by_events = matches!(dedup, Dedup::SameEvents(_));
            compare_raised(w.budget, by_events, all, past, limit, w.times.now)?;
            proof_with! { Ghost(formal_rule) }
            let kept = fresh(w, dedup, past, all, waited, limit);
            Ok((None, kept))
        }
    }
}

/// The alerts that `suppression` lets through, by their numbers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_open(*w.env, suppression_opens(alert_of(*rule).suppression)),
        are_known(*w, all@, alert_of(*rule)),
        all_below(of@, all@.len() as int),
    ensures
        match r {
            Ok(r) => {
                &&& all_below(r@, all@.len() as int)
                &&& forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, alert_of(*rule))
                    ==> let_through(f, alert_of(*rule), h, chosen_of(all_rows_in(all@), of@)) == chosen_of(
                    all_rows_in(all@), r@)
            },
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn after_suppression(
    w: &Here<'_>,
    rule: &Alert,
    past: &Past,
    all: &Vec<Found>,
    of: Vec<usize>,
) -> Result<Vec<usize>, Ended> {
    proof! { broadcast use lemma_open_both; }
    match &rule.suppression {
        Some((length, by, false)) => {
            let length = span(w.env, length)?;
            compare_raised(w.budget, false, all, past, Some(length), w.times.now)?;
            proof! { assert(terms_of(by.terms).len() == by.terms@.len()); }
            proof_with! { Ghost(alert_of(*rule)), Ghost(keyed_of(*by)) }
            let r = unsuppressed(w, !by.terms.is_empty(), length, past, all, &of);
            Ok(r)
        }
        _ => Ok(of),
    }
}

/// What the parts leave of the alerts of a run.
#[verus_verify]
pub(crate) struct Sorted {
    /// All of them, those that waited first.
    pub(crate) all: Vec<Found>,
    /// Which are raised, and which wait.
    pub(crate) out: Capped,
    /// Those that are open then, where that changes.
    pub(crate) open: Option<Vec<Opened>>,
}

verus! {

/// What `dedup` and `suppression` leave of the alerts, and those open then.
#[verifier::opaque]
pub open(crate) spec fn passed(f: World, rule: means::Alert, h: History, now: Seq<Table>) -> Fate<
    (Seq<Table>, Seq<formal::Opened>),
> {
    match deduplicated(f, rule, h, now) {
        Err(stop) => Err(stop),
        Ok((open, now)) => Ok((let_through(f, rule, h, waiting(h) + now), open)),
    }
}

/// What `cap` makes of them.
#[verifier::opaque]
pub open(crate) spec fn capping(f: World, rule: means::Alert, h: History, now: Seq<Table>) -> Fate<
    (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
> {
    formal::capped(f, rule, h, now)
}

/// What the parts make of the alerts of a run, before any of it is remembered.
pub open(crate) spec fn sorted_out(
    f: World,
    rule: means::Alert,
    h: History,
    now: Seq<Table>,
) -> Fate<((Seq<(Table, bool)>, Seq<Table>, Seq<Table>), Seq<formal::Opened>)> {
    match all_keyed(f, rule, waiting(h) + now) {
        Err(stop) => Err(stop),
        Ok(_) => match passed(f, rule, h, now) {
            Err(stop) => Err(stop),
            Ok((left, open)) => match capping(f, rule, h, left) {
                Err(stop) => Err(stop),
                Ok(out) => Ok((out, open)),
            },
        },
    }
}

/// Whether this is what they make.
pub open(crate) spec fn sorts(
    w: Here,
    r: Result<Sorted, Ended>,
    f: World,
    rule: means::Alert,
    h: History,
    now: Seq<Table>,
) -> bool {
    let given = sorted_out(f, rule, h, now);
    match r {
        Ok(r) => given == Ok::<_, Stop>(
            (
                capped_of(all_rows_in(r.all@), r.out),
                match r.open {
                    Some(open) => all_opened(open@),
                    None => h.open,
                },
            ),
        ),
        Err(Ended::Lacks(what)) => lacking(*w.env, what),
        Err(why) => given is Err && ends(*w.env, why, given->Err_0),
    }
}

} // verus!

/// The alerts that `dedup` and `suppression` leave, by their numbers, and those
/// that are open then, where that changes.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_open(*w.env, dedup_opens(alert_of(*rule).dedup)),
        are_open(*w.env, suppression_opens(alert_of(*rule).suppression)),
        are_known(*w, all@, alert_of(*rule)),
        past.waiting@.len() <= all@.len(),
        all_rows_in(all@).take(past.waiting@.len() as int) == tables_of(past.waiting@),
    ensures
        match r {
            Ok((open, kept)) => {
                &&& all_below(kept@, all@.len() as int)
                &&& forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, alert_of(*rule))
                    ==> passed(f, alert_of(*rule), h, all_rows_in(all@).skip(past.waiting@.len() as int))
                    == Ok::<_, Stop>((
                    chosen_of(all_rows_in(all@), kept@),
                    match open {
                        Some(open) => all_opened(open@),
                        None => h.open,
                    },
                ))
            },
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn after_both(
    w: &Here<'_>,
    rule: &Alert,
    past: &Past,
    all: &Vec<Found>,
) -> Result<(Option<Vec<Opened>>, Vec<usize>), Ended> {
    let waited = past.waiting.len();
    let (open, mut kept) = after_dedup(w, rule, past, all, waited)?;
    let mut from = numbers(0, waited);
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost second = kept@;
    }
    from.append(&mut kept);
    proof! {
        reveal(passed);
        assert forall|k: int| 0 <= k < waited implies #[trigger] tables[k] == tables_of(past.waiting@)[k] by {
            assert(tables.take(waited as int)[k] == tables[k]);
        }
        assert(chosen_of(tables, from@) =~= tables_of(past.waiting@) + chosen_of(tables, second));
    }
    Ok((open, after_suppression(w, rule, past, all, from)?))
}

/// What `cap` makes of some alerts, by their numbers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
        all_below(of@, all@.len() as int),
    ensures
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, alert_of(*rule)) ==> agrees(
            *w,
            to_capped(all_rows_in(all@), r),
            capping(f, alert_of(*rule), h, chosen_of(all_rows_in(all@), of@)),
        ),
        r matches Ok(r) ==> capped_below(r, all@.len() as int),
)]
fn after_cap(
    w: &Here<'_>,
    rule: &Alert,
    past: &Past,
    all: &Vec<Found>,
    of: Vec<usize>,
) -> Result<Capped, Ended> {
    proof! { reveal(capping); }
    if let Some(cap) = &rule.cap {
        proof! {
            lemma_alert(module_of(*w.module), *rule);
            lemma_rule_opens(*w.env, *rule);
        }
        proof_with! { Ghost(alert_of(*rule)) }
        let out = capped(w, cap, past, all, &of);
        return out;
    }
    let out = Capped {
        known: same_numbers(&of),
        kept: of,
        more: None,
        waits: Vec::new(),
    };
    proof! { assert(chosen_of(all_rows_in(all@), out.waits@) =~= Seq::empty()); }
    Ok(out)
}

/// What the parts make of the alerts a run finds.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, alert_of(*rule)) ==> sorts(
            *w, r, f, alert_of(*rule), h, tables_of(now@)),
        r matches Ok(r) ==> are_known(*w, r.all@, alert_of(*rule)) && capped_below(
            r.out, r.all@.len() as int),
)]
pub(crate) fn sort_out(
    w: &Here<'_>,
    rule: &Alert,
    past: &Past,
    now: &Vec<Vec<Line>>,
) -> Result<Sorted, Ended> {
    proof_decl! {
        let ghost formal_rule = alert_of(*rule);
        let ghost all_now = together(*past, now@);
    }
    let known = all_known(w, rule, past, now);
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, formal_rule) implies suits(*w, f)
            && waiting(h) + tables_of(now@) == all_now by {}
    }
    let all = known?;
    compare_alerts(w.budget, rule, &all, past)?;
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost waited = past.waiting@.len();
    }
    proof! {
        assert(tables.take(waited as int) =~= tables_of(past.waiting@));
        assert(tables.skip(waited as int) =~= tables_of(now@));
        assert(tables.len() == all@.len());
    }
    proof! { lemma_rule_opens(*w.env, *rule); }
    let (open, left) = after_both(w, rule, past, &all)?;
    let out = after_cap(w, rule, past, &all, left)?;
    Ok(Sorted { all, out, open })
}

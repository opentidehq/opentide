//! What a rule raises over all of its runs (specs/mir.md, "The alert level").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{is_home, lemma_alert, lemma_rule_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{
    self as formal, History, broken as is_broken, found_in, guarded as rows_guarded, waiting, world,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Run, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{each_guardrail, extends, well_formed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use crate::alike::{alike_by, lacks_here};
use crate::budget;
use crate::cap::Capped;
#[cfg(verus_keep_ghost)]
use crate::cap::{capped_below, capped_of};
#[cfg(verus_keep_ghost)]
use crate::consumed::_VERUS_VERIFIED_unconsumed;
use crate::consumed::unconsumed;
use crate::given::{Ended, Given};
#[cfg(verus_keep_ghost)]
use crate::given::{ends, given_by, lacking};
#[cfg(verus_keep_ghost)]
use crate::guard::{_VERUS_VERIFIED_broken, _VERUS_VERIFIED_guarded};
use crate::guard::{broken, guarded};
#[cfg(verus_keep_ghost)]
use crate::hours::_VERUS_VERIFIED_is_active;
use crate::hours::is_active;
use crate::keyed::all_again;
use crate::module::{Alert, Dedup, Module};
use crate::past::{Found, Known, Opened, Past, Raised};
#[cfg(verus_keep_ghost)]
use crate::past::{
    all_below, all_known_are, all_opened, all_rows_in, are_known, chosen_of, counts_of, is_known,
    is_now, known_is, opened_of, past_is, raised_are, raised_is, rows_in,
};
#[cfg(verus_keep_ghost)]
use crate::plans::tables_of;
use crate::raising::{Sorted, found_again, lines_again, sort_out};
#[cfg(verus_keep_ghost)]
use crate::raising::{capping, passed, sorted_out, sorts};
use crate::readers::Reader;
#[cfg(verus_keep_ghost)]
use crate::readers::reads_for;
use crate::schedule::{Trace, Turn, arrived};
#[cfg(verus_keep_ghost)]
use crate::schedule::{all_started, run_of, runs_of, trace_of};
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
#[cfg(verus_keep_ghost)]
use crate::shown::_VERUS_VERIFIED_payload;
use crate::shown::payload;
use crate::size::{check_given, hold_tables, keep_run};
#[cfg(verus_keep_ghost)]
use crate::source::are_shared;
use crate::source::shared;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::lines_of;
#[cfg(verus_keep_ghost)]
use crate::units::starts;
use crate::units::{rows_given, turned, units};
#[cfg(verus_keep_ghost)]
use crate::view::{alert_of, guardrails_of, module_of};
use crate::work::look_behind;

verus! {

/// The run of a world raising an alert.
pub open(crate) spec fn raising_now(f: World, rows: Table, more: bool) -> formal::Raised {
    formal::Raised { run: f.run, at: f.run.now, rows, more }
}

/// Whether as many plans may be followed as a module has.
pub open(crate) spec fn at_start(w: Here) -> bool {
    w.left == module_of(*w.module).plans.dom().len()
}

/// Whether each run's counts are one for each guardrail.
pub open(crate) spec fn counts_fit(of: Past, rule: Alert) -> bool {
    forall|k: int|
        0 <= k < of.counts@.len() ==> (#[trigger] of.counts@[k]).1@.len() == rule.guardrails@.len()
}

/// A world of a run at its start is the one the definition finds it in.
proof fn lemma_at_start(w: Here, f: World, rows: Table, more: bool)
    requires
        at_start(w),
        suits(w, f),
    ensures
        found_in(f, raising_now(f, rows, more)) == f,
{
}

} // verus!
/// An alert that is raised.
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
        at_start(*w),
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> raised_is(
                r, raising_now(f, lines_of(rows@), more), f, alert_of(*rule)),
            Err(why) => lacks_here(*w, why),
        },
)]
fn raise(w: &Here<'_>, rule: &Alert, rows: Vec<Line>, more: bool) -> Result<Raised, Ended> {
    proof! { lemma_alert(module_of(*w.module), *rule); }
    proof_with! { Ghost(alert_of(*rule)) }
    let shown = payload(w, &rule.payload, &rows);
    let shown = shown?;
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies found_in(
            f, raising_now(f, lines_of(rows@), more)) == f by {
            lemma_at_start(*w, f, lines_of(rows@), more);
        }
    }
    Ok(Raised {
        at: w.times.now,
        rows,
        more,
        payload: shown,
    })
}

verus! {

/// The alerts of a run raised, or about to be.
pub open(crate) spec fn raised_now(f: World, of: Seq<(Table, bool)>) -> Seq<formal::Raised> {
    of.map_values(|o: (Table, bool)| raising_now(f, o.0, o.1))
}

/// Whether some alerts raised are those of before and these.
spec fn raised_with(
    w: Here,
    raised: Seq<Raised>,
    before: Seq<Raised>,
    rule: means::Alert,
    more: Seq<(Table, bool)>,
) -> bool {
    &&& raised.len() == before.len() + more.len()
    &&& raised.take(before.len() as int) == before
    &&& forall|f: World, k: int| #[trigger]
        suits(w, f) && 0 <= k < more.len() ==> raised_is(
            #[trigger] raised[before.len() + k],
            raising_now(f, more[k].0, more[k].1),
            f,
            rule,
        )
}

/// Then they are those the definition has.
proof fn lemma_raised_with(
    w: Here,
    raised: Seq<Raised>,
    before: Seq<Raised>,
    rule: means::Alert,
    more: Seq<(Table, bool)>,
    f: World,
    h: Seq<formal::Raised>,
)
    requires
        raised_with(w, raised, before, rule, more),
        suits(w, f),
        raised_are(before, h, f, rule),
    ensures
        raised_are(raised, h + raised_now(f, more), f, rule),
{
    let all = h + raised_now(f, more);
    assert forall|i: int| 0 <= i < raised.len() implies raised_is(
        #[trigger] raised[i],
        all[i],
        f,
        rule,
    ) by {
        if i < before.len() {
            assert(raised.take(before.len() as int)[i] == before[i]);
        } else {
            let k = i - before.len();
            assert(raised[before.len() + k] == raised[i]);
            assert(all[i] == raising_now(f, more[k].0, more[k].1));
        }
    }
}

} // verus!
/// The alerts that a run raises, after those of before.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
        at_start(*w),
        capped_below(*out, all@.len() as int),
    ensures
        match r {
            Ok(r) => raised_with(
                *w, r@, before@, alert_of(*rule), capped_of(all_rows_in(all@), *out).0),
            Err(why) => lacks_here(*w, why),
        },
)]
fn with_raised(
    w: &Here<'_>,
    rule: &Alert,
    all: &Vec<Found>,
    out: &Capped,
    before: Vec<Raised>,
) -> Result<Vec<Raised>, Ended> {
    let mut raised = before;
    let mut i: usize = 0;
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost now = capped_of(tables, *out).0;
        let ghost was = before@;
        let ghost formal_rule = alert_of(*rule);
    }
    proof! {
        assert(raised@.take(was.len() as int) =~= was);
        assert(now.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_home(*w),
            module_of(*w.module).alert == Some(alert_of(*rule)),
            at_start(*w),
            formal_rule == alert_of(*rule),
            all_below(out.kept@, all@.len() as int),
            tables == all_rows_in(all@),
            now == capped_of(tables, *out).0,
            now.len() >= out.kept@.len(),
            i <= out.kept@.len(),
            raised_with(*w, raised@, was, formal_rule, now.take(i as int)),
        decreases out.kept@.len() - i,
    ))]
    while i < out.kept.len() {
        let one = &all[out.kept[i]];
        let one = raise(w, rule, lines_again(&one.rows), false)?;
        look_behind(w.budget, &one.rows)?;
        proof! {
            assert(now[i as int] == (tables[out.kept@[i as int] as int], false));
            assert(now.take(i + 1) =~= now.take(i as int).push(now[i as int]));
        }
        proof_decl! { let ghost held = raised@; }
        raised.push(one);
        proof! {
            assert(raised@.take(was.len() as int) =~= held.take(was.len() as int));
            assert forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i + 1 implies raised_is(
                #[trigger] raised@[was.len() + k], raising_now(f, now.take(i + 1)[k].0, now.take(i + 1)[k].1),
                f, formal_rule) by {
                if k < i {
                    assert(raised@[was.len() + k] == held[was.len() + k]);
                    assert(now.take(i as int)[k] == now[k]);
                }
            }
        }
        i += 1;
    }
    if let Some(of) = &out.more {
        let rows = flat(all, of);
        let one = raise(w, rule, rows, true)?;
        look_behind(w.budget, &one.rows)?;
        proof_decl! { let ghost held = raised@; }
        raised.push(one);
        proof! {
            assert(raised@.take(was.len() as int) =~= held.take(was.len() as int));
            assert(now[i as int] == (chosen_of(tables, of@).flatten(), true));
            assert forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i + 1 implies raised_is(
                #[trigger] raised@[was.len() + k], raising_now(f, now[k].0, now[k].1), f, formal_rule) by {
                if k < i {
                    assert(raised@[was.len() + k] == held[was.len() + k]);
                    assert(now.take(i as int)[k] == now[k]);
                }
            }
        }
        return Ok(raised);
    }
    proof! { assert(now.take(i as int) =~= now); }
    Ok(raised)
}

verus! {

/// Alerts of a run as later ones know them.
pub open(crate) spec fn known_now(f: World, of: Seq<Table>) -> Seq<formal::Raised> {
    of.map_values(|rows: Table| raising_now(f, rows, false))
}

/// Whether some earlier alerts are those of before and these.
spec fn known_with(
    w: Here,
    known: Seq<Known>,
    before: Seq<Known>,
    rule: means::Alert,
    more: Seq<Table>,
) -> bool {
    &&& known.len() == before.len() + more.len()
    &&& known.take(before.len() as int) == before
    &&& forall|f: World, k: int| #[trigger]
        suits(w, f) && 0 <= k < more.len() ==> known_is(
            #[trigger] known[before.len() + k],
            raising_now(f, more[k], false),
            f,
            rule,
        )
}

/// Then they are those the definition has.
proof fn lemma_known_with(
    w: Here,
    known: Seq<Known>,
    before: Seq<Known>,
    rule: means::Alert,
    more: Seq<Table>,
    f: World,
    h: Seq<formal::Raised>,
)
    requires
        known_with(w, known, before, rule, more),
        suits(w, f),
        all_known_are(before, h, f, rule),
    ensures
        all_known_are(known, h + known_now(f, more), f, rule),
{
    let all = h + known_now(f, more);
    assert forall|i: int| 0 <= i < known.len() implies known_is(
        #[trigger] known[i],
        all[i],
        f,
        rule,
    ) by {
        if i < before.len() {
            assert(known.take(before.len() as int)[i] == before[i]);
        } else {
            let k = i - before.len();
            assert(known[before.len() + k] == known[i]);
            assert(all[i] == raising_now(f, more[k], false));
        }
    }
}

} // verus!
/// What counts as an earlier alert after a run: that of before, and each alert
/// it raised.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        at_start(*w),
        are_known(*w, all@, rule),
        all_below(of@, all@.len() as int),
    ensures
        known_with(*w, r@, before@, rule, chosen_of(all_rows_in(all@), of@)),
)]
fn with_known(w: &Here<'_>, all: &Vec<Found>, of: &Vec<usize>, before: Vec<Known>) -> Vec<Known> {
    let mut known = before;
    let mut i: usize = 0;
    proof_decl! {
        let ghost now = chosen_of(all_rows_in(all@), of@);
        let ghost was = before@;
    }
    proof! {
        assert(known@.take(was.len() as int) =~= was);
        assert(now.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at_start(*w),
            are_known(*w, all@, rule),
            all_below(of@, all@.len() as int),
            now == chosen_of(all_rows_in(all@), of@),
            now.len() == of@.len(),
            i <= of@.len(),
            known_with(*w, known@, was, rule, now.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost held = known@; }
        known.push(Known {
            at: w.times.now,
            found: found_again(&all[of[i]]),
        });
        proof! {
            assert(known@.take(was.len() as int) =~= held.take(was.len() as int));
            assert forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i + 1 implies known_is(
                #[trigger] known@[was.len() + k], raising_now(f, now.take(i + 1)[k], false), f, rule) by {
                if k < i {
                    assert(known@[was.len() + k] == held[was.len() + k]);
                    assert(now.take(i as int)[k] == now[k]);
                } else {
                    assert(is_known(all@[of@[i as int] as int], f, rule));
                    assert(now[k] == rows_in(all@[of@[i as int] as int]));
                    lemma_at_start(*w, f, now[k], false);
                }
            }
        }
        i += 1;
    }
    proof! { assert(now.take(i as int) =~= now); }
    known
}

/// The alerts that are open once a run has raised some.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_known(*w, all@, alert_of(*rule)),
        all_below(of@, all@.len() as int),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> all_opened(r@) == formal::opened_by(
            f, alert_of(*rule), all_opened(open@), chosen_of(all_rows_in(all@), of@)),
)]
fn with_opened(
    w: &Here<'_>,
    rule: &Alert,
    all: &Vec<Found>,
    of: &Vec<usize>,
    open: Vec<Opened>,
) -> Vec<Opened> {
    let Some(Dedup::Joins(..)) = &rule.dedup else {
        return open;
    };
    let mut out = open;
    let mut i: usize = 0;
    proof_decl! {
        let ghost formal_rule = alert_of(*rule);
        let ghost now = chosen_of(all_rows_in(all@), of@);
        let ghost was = all_opened(open@);
    }
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies all_opened(out@) == formal::opened_by(
            f, formal_rule, was, now.take(0)) by {
            assert(formal::opened_by(f, formal_rule, was, now.take(0)) =~= was);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            formal_rule == alert_of(*rule),
            formal_rule.dedup matches Some(d) && d is Joins,
            are_known(*w, all@, formal_rule),
            all_below(of@, all@.len() as int),
            now == chosen_of(all_rows_in(all@), of@),
            now.len() == of@.len(),
            i <= of@.len(),
            forall|f: World| #[trigger] suits(*w, f) ==> all_opened(out@) == formal::opened_by(
                f, formal_rule, was, now.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let one = &all[of[i]];
        // An alert without a key stopped its run before.
        let key = match &one.keys.dedup {
            Some(key) => all_again(key),
            None => Vec::new(),
        };
        proof_decl! { let ghost held = all_opened(out@); }
        let new = Opened {
            key,
            since: w.times.now,
            last: w.times.now,
        };
        out.push(new);
        proof! {
            assert(all_opened(out@) =~= held.push(opened_of(new)));
            assert forall|f: World| #[trigger] suits(*w, f) implies all_opened(out@) == formal::opened_by(
                f, formal_rule, was, now.take(i + 1)) by {
                assert(is_known(all@[of@[i as int] as int], f, formal_rule));
                assert(now[i as int] == rows_in(*one));
                assert(opened_of(new).key =~= match formal::alert_key(f, alike_by(formal_rule)->0, rows_in(*one)) {
                    Ok(key) => key,
                    Err(_) => Seq::empty(),
                });
                assert(now.take(i + 1) =~= now.take(i as int).push(now[i as int]));
                assert(formal::opened_by(f, formal_rule, was, now.take(i + 1)) =~= formal::opened_by(
                    f, formal_rule, was, now.take(i as int)).push(opened_of(new)));
            }
        }
        i += 1;
    }
    proof! { assert(now.take(i as int) =~= now); }
    out
}

/// The rows of some alerts, one after another.
#[verus_spec(r =>
    requires
        all_below(of@, all@.len() as int),
    ensures
        lines_of(r@) == chosen_of(all_rows_in(all@), of@).flatten(),
)]
fn flat(all: &Vec<Found>, of: &Vec<usize>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost those = chosen_of(all_rows_in(all@), of@); }
    proof! {
        assert(those.take(0) =~= Seq::empty());
        assert(lines_of(out@) =~= those.take(0).flatten_alt());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all_below(of@, all@.len() as int),
            those == chosen_of(all_rows_in(all@), of@),
            lines_of(out@) == those.take(i as int).flatten_alt(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let mut rows = lines_again(&all[of[i]].rows);
        proof_decl! { let ghost (was, own) = (lines_of(out@), lines_of(rows@)); }
        proof! {
            assert(those[i as int] == own);
            assert(those.take(i + 1).drop_last() =~= those.take(i as int));
        }
        out.append(&mut rows);
        proof! { assert(lines_of(out@) =~= was + own); }
        i += 1;
    }
    proof! {
        assert(those.take(i as int) =~= those);
        those.lemma_flatten_and_flatten_alt_are_equivalent();
    }
    out
}

/// The rows of some alerts.
#[verus_spec(r =>
    requires
        all_below(of@, all@.len() as int),
    ensures
        tables_of(r@) == chosen_of(all_rows_in(all@), of@),
)]
fn rows_of_some(all: &Vec<Found>, of: &Vec<usize>) -> Vec<Vec<Line>> {
    let mut out: Vec<Vec<Line>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost those = chosen_of(all_rows_in(all@), of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            all_below(of@, all@.len() as int),
            those == chosen_of(all_rows_in(all@), of@),
            forall|k: int| 0 <= k < i ==> lines_of((#[trigger] out@[k])@) == those[k],
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(lines_again(&all[of[i]].rows));
        i += 1;
    }
    proof! { assert(tables_of(out@) =~= those); }
    out
}

verus! {

/// What is remembered of the alerts of a run, before it is counted.
pub open(crate) spec fn with_alerts(
    f: World,
    h: History,
    out: (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
    open: Seq<formal::Opened>,
) -> History {
    History {
        raised: h.raised + raised_now(f, out.0),
        known: h.known + known_now(f, out.2),
        waiting: out.1.map_values(|rows: Table| raising_now(f, rows, false)),
        open,
        ..h
    }
}

/// Counted, it is what the definition leaves.
proof fn lemma_left(
    f: World,
    rule: means::Alert,
    h: History,
    out: (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
    open: Seq<formal::Opened>,
)
    ensures
        formal::left_after(f, rule, h, out, open) == formal::idle(
            f,
            rule,
            with_alerts(f, h, out, formal::opened_by(f, rule, open, out.2)),
        ),
{
    let raised = |rows: Table, more: bool| formal::Raised { run: f.run, at: f.run.now, rows, more };
    assert(out.0.map_values(|o: (Table, bool)| raised(o.0, o.1)) =~= raised_now(f, out.0));
    assert(out.2.map_values(|rows: Table| raised(rows, false)) =~= known_now(f, out.2));
    assert(out.1.map_values(|rows: Table| raised(rows, false)) =~= out.1.map_values(
        |rows: Table| raising_now(f, rows, false),
    ));
}

} // verus!
/// What is remembered of a run's alerts.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
        at_start(*w),
        are_known(*w, sorted.all@, alert_of(*rule)),
        capped_below(sorted.out, sorted.all@.len() as int),
        counts_fit(past, *rule),
    ensures
        match r {
            Ok(r) => counts_fit(r, *rule) && r.off == past.off && forall|f: World, h: History|
                #[trigger] is_now(*w, past, f, h, alert_of(*rule)) ==> past_is(
                    r,
                    with_alerts(f, h, capped_of(all_rows_in(sorted.all@), sorted.out), formal::opened_by(
                        f,
                        alert_of(*rule),
                        match sorted.open {
                            Some(open) => all_opened(open@),
                            None => h.open,
                        },
                        capped_of(all_rows_in(sorted.all@), sorted.out).2,
                    )),
                    f,
                    alert_of(*rule),
                ),
            Err(why) => lacks_here(*w, why),
        },
)]
fn remember(w: &Here<'_>, rule: &Alert, past: Past, sorted: Sorted) -> Result<Past, Ended> {
    let Past {
        raised: before,
        known: were,
        waiting: _,
        open: was_open,
        counts,
        off,
    } = past;
    let raised = with_raised(w, rule, &sorted.all, &sorted.out, before)?;
    let waits = rows_of_some(&sorted.all, &sorted.out.waits);
    let open = match sorted.open {
        Some(open) => open,
        None => was_open,
    };
    proof_decl! { let ghost still = all_opened(open@); }
    let open = with_opened(w, rule, &sorted.all, &sorted.out.known, open);
    proof_with! { Ghost(alert_of(*rule)) }
    let known = with_known(w, &sorted.all, &sorted.out.known, were);
    let r = Past {
        raised,
        known,
        waiting: waits,
        open,
        counts,
        off,
    };
    proof! {
        let formal_rule = alert_of(*rule);
        let out = capped_of(all_rows_in(sorted.all@), sorted.out);
        assert forall|f: World, h: History| #[trigger] is_now(*w, past, f, h, formal_rule) implies past_is(
            r, with_alerts(f, h, out, all_opened(open@)), f, formal_rule) by {
            assert(all_opened(open@) == formal::opened_by(f, formal_rule, still, out.2));
            lemma_raised_with(*w, raised@, past.raised@, formal_rule, out.0, f, h.raised);
            lemma_known_with(*w, known@, past.known@, formal_rule, out.2, f, h.known);
            assert(waiting(with_alerts(f, h, out, all_opened(open@))) =~= out.1);
        }
    }
    Ok(r)
}

/// What a run leaves once its rows are counted: "a guardrail turns the rule
/// off".
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
        at_start(*w),
        counts_fit(past, *rule),
        !past.off,
    ensures
        r matches Ok(r) ==> counts_fit(r, *rule),
        forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            past, h, f, alert_of(*rule)) ==> match r {
            Ok(r) => past_is(r, formal::idle(f, alert_of(*rule), h), f, alert_of(*rule)),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn count_up(w: &Here<'_>, rule: &Alert, by: Option<&String>, past: Past) -> Result<Past, Ended> {
    proof! { lemma_rule_opens(*w.env, *rule); }
    proof_with! { Ghost(alert_of(*rule)) }
    let counted = guarded(w, &rule.guardrails, by);
    let counted = counted?;
    let seen = (past.counts.len() as u64).saturating_add(past.raised.len() as u64);
    w.budget
        .spend(seen.saturating_mul(rule.guardrails.len() as u64) / 128)?;
    let mut past = past;
    proof_decl! { let ghost was = past; }
    past.counts.push((w.times.now, counted));
    proof_with! { Ghost(alert_of(*rule)) }
    let off = broken(w, &rule.guardrails, &past);
    proof! {
        let formal_rule = alert_of(*rule);
        assert forall|k: int| 0 <= k < past.counts@.len() implies (#[trigger] past.counts@[k]).1@.len()
            == rule.guardrails@.len() by {
            if k < was.counts@.len() {
                assert(past.counts@[k] == was.counts@[k]);
            }
        }
        assert forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            was, h, f, formal_rule) implies is_now(*w, past, f, History {
            counts: h.counts.push((f.run.now, rows_guarded(f, formal_rule))),
            off: false,
            ..h
        }, formal_rule) by {
            assert(counts_of(past.counts@) =~= h.counts.push((f.run.now, rows_guarded(f, formal_rule))));
        }
    }
    past.off = off?;
    Ok(past)
}

verus! {

/// What is left after a run that ended so: "when any part fails the run, the
/// run gives no rows".
pub open(crate) spec fn next_after(out: Fate<History>, h: History) -> History {
    match out {
        Ok(h) => h,
        Err(Stop::Off) => History { off: true, ..h },
        Err(_) => h,
    }
}

/// Whether this is what is left after a run that ended so.
pub open(crate) spec fn leaves(
    w: Here,
    r: Result<Past, Ended>,
    out: Fate<History>,
    h: History,
    f: World,
    rule: means::Alert,
) -> bool {
    match r {
        Ok(r) => past_is(r, next_after(out, h), f, rule),
        Err(Ended::Lacks(what)) => lacking(*w.env, what),
        Err(_) => false,
    }
}

} // verus!
/// What is left after a run that ended.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => !(why is Lacks) && r == (Past { off: past.off || why is Off, ..past }),
            Err(r) => why is Lacks && r == why,
        },
)]
fn stopped(past: Past, why: Ended) -> Result<Past, Ended> {
    match why {
        Ended::Lacks(what) => Err(Ended::Lacks(what)),
        Ended::Off => {
            let mut past = past;
            past.off = true;
            Ok(past)
        }
        Ended::Row | Ended::Run => Ok(past),
    }
}

/// What a run leaves, whose events are none of those consumed.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        at_start(*w),
        counts_fit(past, *rule),
        !past.off,
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        r matches Ok(r) ==> counts_fit(r, *rule),
        forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            past, h, f, alert_of(*rule)) ==> leaves(
            *w, r, formal::ran_on(f, alert_of(*rule), h), h, f, alert_of(*rule)),
)]
fn ran_on(w: &Here<'_>, rule: &Alert, by: Option<&String>, past: Past) -> Result<Past, Ended> {
    proof_decl! { let ghost formal_rule = alert_of(*rule); }
    let rows = match rows_given(w, "main", by) {
        Ok(rows) => rows,
        Err(why) => return stopped(past, why),
    };
    if let Some(hours) = &rule.active {
        // Each reads the file of its zone, as a `date_part` does.
        w.budget.spend((hours.len() as u64).saturating_mul(2))?;
    }
    proof_with! { Ghost(formal_rule) }
    let active = is_active(&rule.active, w.times.now);
    if !active? {
        return count_up(w, rule, by, past);
    }
    let now = match units(w, rule, rows) {
        Ok(now) => now,
        Err(why) => return stopped(past, why),
    };
    let now = turned(w, rule, now)?;
    hold_tables(w.budget, &now)?;
    hold_tables(w.budget, &past.waiting)?;
    let sorted = match sort_out(w, rule, &past, &now) {
        Ok(sorted) => sorted,
        Err(why) => {
            proof! {
                assert forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
                    past, h, f, formal_rule) implies is_now(*w, past, f, h, formal_rule) by {}
                lemma_raising_all();
            }
            return stopped(past, why);
        }
    };
    proof! {
        lemma_raising_all();
        assert forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            past, h, f, formal_rule) implies is_now(*w, past, f, h, formal_rule) by {}
    }
    let past = remember(w, rule, past, sorted)?;
    count_up(w, rule, by, past)
}

verus! {

/// The definition raises what its parts make of the alerts, counted.
proof fn lemma_raising(f: World, rule: means::Alert, h: History, now: Seq<Table>)
    ensures
        formal::raising(f, rule, h, now) == match sorted_out(f, rule, h, now) {
            Ok((out, open)) => Ok(
                formal::idle(
                    f,
                    rule,
                    with_alerts(f, h, out, formal::opened_by(f, rule, open, out.2)),
                ),
            ),
            Err(stop) => Err(stop),
        },
{
    reveal(passed);
    reveal(capping);
    if let Ok((out, open)) = sorted_out(f, rule, h, now) {
        lemma_left(f, rule, h, out, open);
    }
}

/// The same of all of them.
proof fn lemma_raising_all()
    ensures
        forall|f: World, rule: means::Alert, h: History, now: Seq<Table>| #[trigger]
            formal::raising(f, rule, h, now) == match sorted_out(f, rule, h, now) {
                Ok((out, open)) => Ok(
                    formal::idle(
                        f,
                        rule,
                        with_alerts(f, h, out, formal::opened_by(f, rule, open, out.2)),
                    ),
                ),
                Err(stop) => Err(stop),
            },
{
    assert forall|f: World, rule: means::Alert, h: History, now: Seq<Table>| #[trigger]
        formal::raising(f, rule, h, now) == match sorted_out(f, rule, h, now) {
            Ok((out, open)) => Ok(
                formal::idle(
                    f,
                    rule,
                    with_alerts(f, h, out, formal::opened_by(f, rule, open, out.2)),
                ),
            ),
            Err(stop) => Err(stop),
        } by {
        lemma_raising(f, rule, h, now);
    }
}

/// What is remembered does not depend on the run.
proof fn lemma_past_anywhere(past: Past, h: History, f: World, g: World, rule: means::Alert)
    requires
        past_is(past, h, f, rule),
        g.module == f.module,
        g.env == f.env,
    ensures
        past_is(past, h, g, rule),
{
    assert forall|i: int| 0 <= i < past.raised@.len() implies raised_is(
        #[trigger] past.raised@[i],
        h.raised[i],
        g,
        rule,
    ) by {
        assert(found_in(g, h.raised[i]) == found_in(f, h.raised[i]));
    }
    assert forall|i: int| 0 <= i < past.known@.len() implies known_is(
        #[trigger] past.known@[i],
        h.known[i],
        g,
        rule,
    ) by {
        assert(found_in(g, h.known[i]) == found_in(f, h.known[i]));
    }
}

/// What a run leaves is what the definition has after one run more.
#[verifier::spinoff_prover]
proof fn lemma_next(
    w: Here,
    by: Option<&String>,
    rule: means::Alert,
    runs: Seq<Run>,
    i: nat,
    was: Past,
    next: Result<Past, Ended>,
)
    requires
        i < runs.len(),
        !was.off,
        forall|f: World|
            f.module == module_of(*w.module) && #[trigger] extends(f.env, given_by(*w.env)) ==> {
                let g = world(f.module, f.env, runs[i as int]);
                suits(w, g) && starts(w, by, g)
            },
        forall|f: World|
            f.module == module_of(*w.module) && #[trigger] extends(f.env, given_by(*w.env))
                ==> past_is(was, formal::history(f.module, rule, f.env, runs, i), f, rule),
        forall|f: World, h: History| #[trigger]
            starts(w, by, f) && #[trigger] past_is(was, h, f, rule) ==> leaves(
                w,
                next,
                formal::ran(f, rule, h),
                h,
                f,
                rule,
            ),
    ensures
        forall|f: World|
            f.module == module_of(*w.module) && #[trigger] extends(f.env, given_by(*w.env))
                ==> match next {
                Ok(next) => past_is(
                    next,
                    formal::history(f.module, rule, f.env, runs, (i + 1) as nat),
                    f,
                    rule,
                ),
                Err(Ended::Lacks(what)) => lacking(*w.env, what),
                Err(_) => false,
            },
{
    assert forall|f: World|
        f.module == module_of(*w.module) && #[trigger] extends(
            f.env,
            given_by(*w.env),
        ) implies match next {
        Ok(next) => past_is(
            next,
            formal::history(f.module, rule, f.env, runs, (i + 1) as nat),
            f,
            rule,
        ),
        Err(Ended::Lacks(what)) => lacking(*w.env, what),
        Err(_) => false,
    } by {
        let g = world(f.module, f.env, runs[i as int]);
        let h = formal::history(f.module, rule, f.env, runs, i);
        assert(starts(w, by, g));
        lemma_past_anywhere(was, h, f, g, rule);
        assert(!h.off);
        assert(leaves(w, next, formal::ran(g, rule, h), h, g, rule));
        if let Ok(next) = next {
            lemma_past_anywhere(next, next_after(formal::ran(g, rule, h), h), g, f, rule);
        }
    }
}

} // verus!
/// What one run leaves.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        at_start(*w),
        counts_fit(past, *rule),
        !past.off,
        is_home(*w),
        module_of(*w.module).alert == Some(alert_of(*rule)),
        reads_for(*w.module, readers@),
    ensures
        r matches Ok(r) ==> counts_fit(r, *rule),
        forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            past, h, f, alert_of(*rule)) ==> leaves(
            *w, r, formal::ran(f, alert_of(*rule), h), h, f, alert_of(*rule)),
)]
fn ran(
    w: &Here<'_>,
    rule: &Alert,
    readers: &Vec<Reader>,
    by: Option<&String>,
    past: Past,
) -> Result<Past, Ended> {
    proof_decl! { let ghost formal_rule = alert_of(*rule); }
    let Some(per) = &rule.consumes else {
        return ran_on(w, rule, by, past);
    };
    proof! { lemma_alert(module_of(*w.module), *rule); }
    proof_with! { Ghost(formal_rule) }
    let events = unconsumed(w, per, readers, &past);
    proof! {
        assert forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            past, h, f, formal_rule) implies is_now(*w, past, f, h, formal_rule) by {}
    }
    let events = match events {
        Ok(events) => events,
        Err(why) => return stopped(past, why),
    };
    let left = Here {
        events: &events,
        ..*w
    };
    let r = ran_on(&left, rule, by, past);
    proof! {
        assert forall|f: World, h: History| #[trigger] starts(*w, by, f) && #[trigger] past_is(
            past, h, f, formal_rule) implies leaves(
            *w, r, formal::ran(f, formal_rule, h), h, f, formal_rule) by {
            let g = formal::unconsumed(f, formal_rule, h.known);
            assert(starts(left, by, g));
            lemma_past_anywhere(past, h, f, g, formal_rule);
            let next = next_after(formal::ran_on(g, formal_rule, h), h);
            if let Ok(ref r) = r {
                lemma_past_anywhere(*r, next, g, f, formal_rule);
            }
        }
    }
    r
}

/// What all runs leave.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        m.plans@.len() == module_of(*m).plans.dom().len(),
        reads_for(*m, readers@),
        all_started(*t, turns@),
        well_formed(module_of(*m)),
        module_of(*m).alert == Some(alert_of(*rule)),
        env.module == Some(m),
    ensures
        forall|f: World| f.module == module_of(*m) && #[trigger] extends(f.env, given_by(*env)) ==> match r {
            Ok(r) => past_is(
                r,
                formal::history(
                    module_of(*m), alert_of(*rule), f.env, runs_of(*t, turns@), turns@.len()),
                f,
                alert_of(*rule),
            ),
            Err(Ended::Lacks(what)) => lacking(*env, what),
            Err(_) => false,
        },
)]
#[expect(clippy::many_single_char_names, reason = "the names of the definition")]
pub(crate) fn history(
    m: &Module,
    rule: &Alert,
    env: &Given<'_>,
    readers: &Vec<Reader>,
    t: &Trace,
    turns: &Vec<Turn>,
) -> Result<Past, Ended> {
    let budget = budget::of(env.env);
    check_given(t, env.env)?;
    let shared = shared(t, turns.len(), &budget)?;
    let mut raised: u64 = 0;
    let mut past = Past {
        raised: Vec::new(),
        known: Vec::new(),
        waiting: Vec::new(),
        open: Vec::new(),
        counts: Vec::new(),
        off: false,
    };
    let mut i: usize = 0;
    proof_decl! {
        let ghost module = module_of(*m);
        let ghost formal_rule = alert_of(*rule);
        let ghost runs = runs_of(*t, turns@);
    }
    proof! {
        assert forall|f: World| f.module == module && #[trigger] extends(f.env, given_by(*env)) implies past_is(
            past, formal::history(module, formal_rule, f.env, runs, 0), f, formal_rule) by {
            assert(tables_of(past.waiting@) =~= Seq::empty());
            assert(waiting(formal::history(module, formal_rule, f.env, runs, 0)) =~= Seq::empty());
            assert(all_opened(past.open@) =~= Seq::empty());
            assert(counts_of(past.counts@) =~= Seq::empty());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= turns@.len(),
            module == module_of(*m),
            formal_rule == alert_of(*rule),
            runs == runs_of(*t, turns@),
            m.plans@.len() == module.plans.dom().len(),
            reads_for(*m, readers@),
            all_started(*t, turns@),
            well_formed(module),
            module.alert == Some(formal_rule),
            env.module == Some(m),
            are_shared(shared@, t.events@),
            counts_fit(past, *rule),
            forall|f: World| f.module == module && #[trigger] extends(f.env, given_by(*env)) ==> past_is(
                past, formal::history(module, formal_rule, f.env, runs, i as nat), f, formal_rule),
        decreases turns@.len() - i,
    ))]
    while i < turns.len() {
        if past.off {
            // "It raises nothing more."
            i += 1;
            continue;
        }
        let turn = &turns[i];
        budget.spend(t.events.len() as u64 / 128 + 1)?;
        let had = (past.raised.len(), past.known.len());
        let events = arrived(t, &shared, turn.times.now);
        let w = Here {
            module: m,
            env,
            times: turn.times,
            events: &events,
            edges: turn.edges,
            left: m.plans.len(),
            budget: &budget,
        };
        let by = match turn.by {
            Some(k) => Some(&t.events[k].id),
            None => None,
        };
        proof_decl! { let ghost was = past; }
        let next = ran(&w, rule, readers, by, past);
        proof! {
            assert forall|f: World| f.module == module && #[trigger] extends(f.env, given_by(*env)) implies {
                let g = world(module, f.env, runs[i as int]);
                suits(w, g) && starts(w, by, g)
            } by {
                assert(runs[i as int] == run_of(*t, i as nat, turns@[i as int]));
            }
            lemma_next(w, by, formal_rule, runs, i as nat, was, next);
        }
        past = next?;
        raised = keep_run(&budget, &past, had, raised)?;
        i += 1;
    }
    Ok(past)
}

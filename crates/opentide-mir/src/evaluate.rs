//! "A module means a function from a trace and an environment to alerts"
//! (specs/mir.md, "Meaning"): [`evaluate`].

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, as_alert, meaning, rows_of, shown_rows, world};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Event, Site, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{extends, over, well_formed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, own, place, value_at};
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;

use crate::behind::Behind;
use crate::budget;
use crate::came::Came;
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
use crate::checked::Checked;
#[cfg(verus_keep_ghost)]
use crate::checked::is_form;
use crate::columns::columns;
#[cfg(verus_keep_ghost)]
use crate::columns::outside;
use crate::given::{Ended, Environment, Given, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{asked, given_by, given_of, lacking, lemma_asked, lemma_some_env};
use crate::history::history;
use crate::keyed::map_again;
use crate::module::{Alert, Module};
use crate::past::Raised;
#[cfg(verus_keep_ghost)]
use crate::past::{raised_is, rows_in};
#[cfg(verus_keep_ghost)]
use crate::readers::reads_for;
use crate::readers::{Reader, readers};
#[cfg(verus_keep_ghost)]
use crate::rules::{first_names, lemma_named};
use crate::schedule::{Trace, Turn, all_runs, arrived};
#[cfg(verus_keep_ghost)]
use crate::schedule::{all_started, run_of, runs_of, trace_of};
use crate::scope::Here;
use crate::size::check_given;
use crate::size::hold_lines;
use crate::source::shared;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
use crate::units::rows_given;
#[cfg(verus_keep_ghost)]
use crate::units::starts;
use crate::unread::refuse_unread;
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::{alert_of, module_of, named_plans_of};
use crate::work::look_behind;

/// A row of an alert, as a consumer sees it. A column that is `missing` is one
/// that is not there.
#[verus_verify]
pub struct AlertRow {
    /// Its columns, without the module's own.
    pub row: Row,
    /// The identities of the events behind it.
    pub behind: Behind,
}

/// An alert, as a consumer sees it.
#[verus_verify]
pub struct RaisedAlert {
    /// The time of the run that raised it, in nanoseconds since the epoch.
    pub at: i64,
    /// Its rows, in no order that means anything.
    pub rows: Vec<AlertRow>,
    /// Its payload.
    pub payload: Row,
}

verus! {

/// What a row holds, whatever the order of its columns.
pub open spec fn shown_of(of: AlertRow) -> formal::Shown {
    formal::Shown {
        row: IMap::new(
            |c: Text| !(value_at(record_of(of.row), c) is Missing),
            |c: Text| value_at(record_of(of.row), c),
        ),
        behind: of.behind.ids(),
    }
}

/// Some rows, likewise.
pub open spec fn shown_all(of: Seq<AlertRow>) -> Seq<formal::Shown> {
    of.map_values(|x: AlertRow| shown_of(x))
}

/// The rows of a table, as a consumer sees them.
pub open(crate) spec fn shown_lines(of: Table) -> Seq<formal::Shown> {
    of.map_values(|t: Tuple| formal::shown(t))
}

/// An alert, as the definition has it.
pub open spec fn shows_of(of: RaisedAlert) -> formal::Alert {
    formal::Alert {
        at: of.at as int,
        rows: shown_all(of.rows@).to_multiset(),
        payload: record_of(of.payload),
    }
}

/// Some alerts, likewise.
pub open spec fn alerts_of(of: Seq<RaisedAlert>) -> Seq<formal::Alert> {
    of.map_values(|x: RaisedAlert| shows_of(x))
}

/// A column that is not the module's own is as before without those.
proof fn lemma_outside(r: Record, c: Text)
    ensures
        value_at(outside(r), c) == if own(c) {
            Means::Missing
        } else {
            value_at(r, c)
        },
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let last = r.last();
        let before = outside(r.drop_last());
        lemma_outside(r.drop_last(), c);
        if !own(last.0) {
            assert(outside(r) =~= before.push(last));
            assert(outside(r).drop_last() =~= before);
        } else {
            assert(outside(r) =~= before);
        }
        lemma_placed(outside(r), c);
        lemma_placed(before, c);
        lemma_placed(r, c);
        lemma_placed(r.drop_last(), c);
    }
}

/// A place is one of the record's.
proof fn lemma_placed(r: Record, c: Text)
    ensures
        -1 <= place(r, c) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_placed(r.drop_last(), c);
    }
}

} // verus!

/// Rows, without the module's own columns.
#[verus_spec(r =>
    ensures
        shown_all(r@) == shown_lines(lines_of(rows@)),
)]
fn shown(rows: &Vec<Line>) -> Vec<AlertRow> {
    let mut out: Vec<AlertRow> = Vec::with_capacity(rows.len());
    proof_decl! { let ghost all = lines_of(rows@); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            all == lines_of(rows@),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> shown_of(#[trigger] out@[k]) == formal::shown(all[k]),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let line = &rows[i];
        let one = AlertRow {
            row: columns(&line.row, false),
            behind: line.behind.again(),
        };
        proof! {
            assert(all[i as int] == line_of(*line));
            assert forall|c: Text| value_at(record_of(one.row), c) == if own(c) {
                Means::Missing
            } else {
                #[trigger] value_at(record_of(*line.row), c)
            } by {
                lemma_outside(record_of(*line.row), c);
            }
            assert(shown_of(one).row =~= formal::shown(line_of(*line)).row);
        }
        out.push(one);
        i += 1;
    }
    proof! { assert(shown_all(out@) =~= shown_lines(all)); }
    out
}

verus! {

/// One alert, and none.
proof fn lemma_few(one: formal::Alert)
    ensures
        Seq::<formal::Alert>::empty().to_multiset() == Multiset::<formal::Alert>::empty(),
        seq![one].to_multiset() == Multiset::singleton(one),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let none = Seq::<formal::Alert>::empty();
    assert(none.to_multiset().len() == 0);
    assert(none.to_multiset() =~= Multiset::empty());
    assert(seq![one] =~= none.push(one));
    assert(seq![one].to_multiset() =~= Multiset::singleton(one));
}

} // verus!

/// What a query without a rule means: its rows are those of one alert.
#[verus_spec(r =>
    requires
        well_formed(module_of(*m)),
        m.alert is None,
        env.module == Some(m),
        m.plans@.len() == module_of(*m).plans.dom().len(),
        all_started(*t, turns@),
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_by(*env)) && formal::runs(
                module_of(*m), trace_of(*t), e) == runs_of(*t, turns@) ==> meaning(
                module_of(*m), trace_of(*t), e) == alerts_of(r@).to_multiset(),
            Err(Ended::Lacks(what)) => lacking(*env, what),
            Err(_) => false,
        },
)]
fn of_query(
    m: &Module,
    env: &Given<'_>,
    t: &Trace,
    turns: &Vec<Turn>,
) -> Result<Vec<RaisedAlert>, Ended> {
    let mut out: Vec<RaisedAlert> = Vec::new();
    proof! {
        assert(alerts_of(out@) =~= Seq::empty());
        lemma_few(arbitrary());
    }
    if turns.is_empty() {
        return Ok(out);
    }
    check_given(t, env.env)?;
    let turn = &turns[0];
    let budget = budget::of(env.env);
    let shared = shared(t, 1, &budget)?;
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
    let rows = rows_given(&w, "main", by);
    proof! {
        assert forall|e: Env| #[trigger] extends(e, given_by(*env)) implies starts(
            w, by, world(module_of(*m), e, run_of(*t, 0, turns@[0]))) by {}
    }
    let rows = match rows {
        Ok(rows) => rows,
        Err(Ended::Lacks(what)) => {
            proof! { let _e = lemma_some_env(*env); }
            return Err(Ended::Lacks(what));
        }
        Err(_) => return Ok(out),
    };
    look_behind(w.budget, &rows)?;
    // The rows are copied for the caller while the evaluation still has them.
    hold_lines(w.budget, &rows)?;
    let one = RaisedAlert {
        at: turn.times.now,
        rows: shown(&rows),
        payload: Vec::new(),
    };
    out.push(one);
    proof! {
        assert(record_of(one.payload) =~= Seq::empty());
        assert(alerts_of(out@) =~= seq![shows_of(one)]);
        lemma_few(shows_of(one));
    }
    Ok(out)
}

/// The alerts a rule raised, as a consumer sees them.
#[verus_spec(r =>
    ensures
        r@.len() == all@.len(),
        forall|k: int| 0 <= k < all@.len() ==> #[trigger] shows_of(r@[k]) == shows(all@[k]),
)]
fn all_shown(all: &Vec<Raised>) -> Vec<RaisedAlert> {
    let mut out: Vec<RaisedAlert> = Vec::with_capacity(all.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] shows_of(out@[k]) == shows(all@[k]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let of = &all[i];
        out.push(RaisedAlert {
            at: of.at,
            rows: shown(&of.rows),
            payload: map_again(&of.payload),
        });
        i += 1;
    }
    out
}

verus! {

/// A raised alert as a consumer sees it.
spec fn shows(of: Raised) -> formal::Alert {
    formal::Alert {
        at: of.at as int,
        rows: shown_lines(lines_of(of.rows@)).to_multiset(),
        payload: record_of(of.payload),
    }
}

/// Which is how the definition shows it.
proof fn lemma_shows(x: Raised, h: formal::Raised, f: World, rule: means::Alert)
    requires
        raised_is(x, h, f, rule),
    ensures
        as_alert(f.module, rule, f.env, h) == shows(x),
{
    assert(as_alert(f.module, rule, f.env, h).payload =~= record_of(x.payload));
}

} // verus!

/// What a rule raises.
#[verus_spec(r =>
    requires
        module_of(*m).alert == Some(alert_of(*rule)),
        well_formed(module_of(*m)),
        env.module == Some(m),
        m.plans@.len() == module_of(*m).plans.dom().len(),
        reads_for(*m, readers@),
        all_started(*t, turns@),
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_by(*env)) && formal::runs(
                module_of(*m), trace_of(*t), e) == runs_of(*t, turns@) ==> meaning(
                module_of(*m), trace_of(*t), e) == alerts_of(r@).to_multiset(),
            Err(Ended::Lacks(what)) => lacking(*env, what),
            Err(_) => false,
        },
)]
fn of_rule(
    m: &Module,
    rule: &Alert,
    env: &Given<'_>,
    readers: &Vec<Reader>,
    t: &Trace,
    turns: &Vec<Turn>,
) -> Result<Vec<RaisedAlert>, Ended> {
    let past = history(m, rule, env, readers, t, turns);
    proof! {
        let e = lemma_some_env(*env);
        let f = world(module_of(*m), e, arbitrary());
        assert(extends(f.env, given_by(*env)));
    }
    let past = past?;
    let out = all_shown(&past.raised);
    proof! {
        assert forall|e: Env| #[trigger] extends(e, given_by(*env)) && formal::runs(
            module_of(*m), trace_of(*t), e) == runs_of(*t, turns@) implies meaning(
            module_of(*m), trace_of(*t), e) == alerts_of(out@).to_multiset() by {
            let (module, formal_rule) = (module_of(*m), alert_of(*rule));
            let f = world(module, e, arbitrary());
            assert(extends(f.env, given_by(*env)));
            let raised = formal::history(module, formal_rule, e, runs_of(*t, turns@), turns@.len()).raised;
            let all = raised.map_values(|r: formal::Raised| as_alert(module, formal_rule, e, r));
            assert forall|k: int| 0 <= k < all.len() implies all[k] == #[trigger] alerts_of(out@)[k] by {
                assert(shows_of(out@[k]) == shows(past.raised@[k]));
                lemma_shows(past.raised@[k], raised[k], f, formal_rule);
            }
            assert(all =~= alerts_of(out@));
        }
    }
    Ok(out)
}

/// The alerts of a module on a trace, in an environment: what
/// `opentide_semantics::alert::meaning` defines, for every way to answer what
/// `given` leaves out, whom the engine picks going by the order of the trace.
/// When that is not enough to say, it names what it lacks.
///
/// # Errors
///
/// What the environment lacks, or what this crate can't compute yet.
#[verus_spec(r =>
    ensures
        match r {
            Ok(alerts) => forall|e: Env| #[trigger] extends(
                e,
                over(given_of(*given), trace_of(*t)),
            ) ==> meaning(
                m@, trace_of(*t), e) == alerts_of(alerts@).to_multiset(),
            Err(what) => asked(m@, *given, what),
        },
)]
pub fn evaluate(m: &Checked, t: &Trace, given: &Environment) -> Result<Vec<RaisedAlert>, Lacks> {
    let module = m.module();
    let reads = readers(module);
    proof! {
        lemma_named(named_plans_of(module.plans));
        reveal(is_form);
    }
    let came = Came::of(&t.events);
    let of = Given {
        env: given,
        module: Some(module),
        came: Some(&came),
    };
    proof! {
        assert(came.ids() =~= trace_of(*t).events.map_values(|v: Event| v.id));
        assert(given_by(of) == over(given_of(*given), trace_of(*t)));
    }
    // An unread pattern is said before anything that a row may lack.
    let patterns = budget::of(given);
    let r = match refuse_unread(module, &of, &patterns) {
        Err(why) => Err(why),
        Ok(()) => match all_runs(module, &of, &reads, t) {
            Err(why) => Err(why),
            Ok(turns) => match &module.alert {
                None => of_query(module, &of, t, &turns),
                Some(rule) => of_rule(module, rule, &of, &reads, t, &turns),
            },
        },
    };
    match r {
        Ok(alerts) => Ok(alerts),
        Err(Ended::Lacks(what)) => {
            proof! { lemma_asked(of, what); }
            Err(what)
        }
        // The contracts rule these out.
        Err(Ended::Row | Ended::Run | Ended::Off) => Err(Lacks::Module),
    }
}

//! "A module means a function from a trace and an environment to alerts"
//! (specs/mir.md, "Meaning"): [`evaluate`].

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, as_alert, meaning, rows_of, shown_rows, world};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Pick, Reply, Site, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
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
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
use crate::checked::Checked;
use crate::columns::columns;
#[cfg(verus_keep_ghost)]
use crate::columns::outside;
use crate::given::{Ended, Environment, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{given_of, lacking};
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
use crate::source::identities;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
use crate::units::rows_given;
#[cfg(verus_keep_ghost)]
use crate::units::starts;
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
                #[trigger] value_at(record_of(line.row), c)
            } by {
                lemma_outside(record_of(line.row), c);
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

/// An environment that gives what is given, and `missing` or nothing else.
proof fn lemma_some_env(env: Environment) -> (e: Env)
    ensures
        extends(e, given_of(env)),
{
    let given = given_of(env);
    Env {
        references: |name: Text|
            if given.references.contains_key(name) {
                given.references[name]
            } else {
                Seq::empty()
            },
        opened: |id: Text|
            if given.opened.contains_key(id) {
                given.opened[id]
            } else {
                Pick { nth: 0, value: Means::Missing }
            },
        orders: |id: Text, row: Record| Means::Missing,
        boxes: |a: Ask|
            match (given.boxes)(a.call.name, a.args) {
                Some(v) => Reply::Gives(v),
                None => Reply::Gives(Means::Missing),
            },
        order: match given.order {
            Some(order) => order,
            None => |site: Site, n: nat| Seq::new(n, |i: int| i),
        },
        estimates: |site: Site, v: Means| v,
    }
}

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
        m.alert is None,
        m.plans@.len() == module_of(*m).plans.dom().len(),
        all_started(*t, turns@),
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_of(*env)) && formal::runs(
                module_of(*m), trace_of(*t), e) == runs_of(*t, turns@) ==> meaning(
                module_of(*m), trace_of(*t), e) == alerts_of(r@).to_multiset(),
            Err(Ended::Lacks(what)) => lacking(*env, what),
            Err(_) => false,
        },
)]
fn of_query(
    m: &Module,
    env: &Environment,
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
    check_given(t, env)?;
    let turn = &turns[0];
    let behind = identities(t);
    let events = arrived(t, &behind, turn.times.now);
    let budget = budget::of(env);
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
        assert forall|e: Env| #[trigger] extends(e, given_of(*env)) implies starts(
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
        m.plans@.len() == module_of(*m).plans.dom().len(),
        reads_for(*m, readers@),
        all_started(*t, turns@),
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_of(*env)) && formal::runs(
                module_of(*m), trace_of(*t), e) == runs_of(*t, turns@) ==> meaning(
                module_of(*m), trace_of(*t), e) == alerts_of(r@).to_multiset(),
            Err(Ended::Lacks(what)) => lacking(*env, what),
            Err(_) => false,
        },
)]
fn of_rule(
    m: &Module,
    rule: &Alert,
    env: &Environment,
    readers: &Vec<Reader>,
    t: &Trace,
    turns: &Vec<Turn>,
) -> Result<Vec<RaisedAlert>, Ended> {
    let past = history(m, rule, env, readers, t, turns);
    proof! {
        let e = lemma_some_env(*env);
        let f = world(module_of(*m), e, arbitrary());
        assert(extends(f.env, given_of(*env)));
    }
    let past = past?;
    let out = all_shown(&past.raised);
    proof! {
        assert forall|e: Env| #[trigger] extends(e, given_of(*env)) && formal::runs(
            module_of(*m), trace_of(*t), e) == runs_of(*t, turns@) implies meaning(
            module_of(*m), trace_of(*t), e) == alerts_of(out@).to_multiset() by {
            let (module, formal_rule) = (module_of(*m), alert_of(*rule));
            let f = world(module, e, arbitrary());
            assert(extends(f.env, given_of(*env)));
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
/// `given` leaves out. When that is not enough to say, it names what it lacks.
///
/// # Errors
///
/// What the environment lacks, or what this crate can't compute yet.
#[verus_spec(r =>
    ensures
        match r {
            Ok(alerts) => forall|e: Env| #[trigger] extends(e, given_of(*given)) ==> meaning(
                m@, trace_of(*t), e) == alerts_of(alerts@).to_multiset(),
            Err(what) => lacking(*given, what),
        },
)]
pub fn evaluate(m: &Checked, t: &Trace, given: &Environment) -> Result<Vec<RaisedAlert>, Lacks> {
    let module = m.module();
    let reads = readers(module);
    proof! {
        lemma_named(named_plans_of(module.plans));
    }
    let r = match all_runs(module, given, &reads, t) {
        Err(why) => Err(why),
        Ok(turns) => match &module.alert {
            None => of_query(module, given, t, &turns),
            Some(rule) => of_rule(module, rule, given, &reads, t, &turns),
        },
    };
    match r {
        Ok(alerts) => Ok(alerts),
        Err(Ended::Lacks(what)) => Err(what),
        // The contracts rule these out.
        Err(Ended::Row | Ended::Run | Ended::Off) => Err(Lacks::Module),
    }
}

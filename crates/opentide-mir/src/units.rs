//! The rows a run gives, and the alerts they would raise (specs/mir.md, "The
//! alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{lemma_alert, lemma_named};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{
    alert_scope, by_events, found, in_turn, led, rows_of, with_events,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Fate, Scope as Sees, Site, Table, Tuple, picked as picked_of, shuffled, taken,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::well_formed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::those;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, Groups, KeyedBy, grouped_by};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{self as formal, World, reads};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{ListKey, MissingKey, TriggerOp, Unit};

use crate::alike::alone;
#[cfg(verus_keep_ghost)]
use crate::alike::lacks_here;
use crate::by_key::grouped_on;
#[cfg(verus_keep_ghost)]
use crate::by_key::{by_terms, to_groups};
#[cfg(verus_keep_ghost)]
use crate::entered::lemma_ids;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
#[cfg(verus_keep_ghost)]
use crate::given::given_of;
use crate::given::{Ended, Row};
#[cfg(verus_keep_ghost)]
use crate::grouping::{Gathered, group_of, grouping_of, groups_of, ints_of, within};
use crate::module::{Alert, Dedup};
use crate::option::limit;
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
#[cfg(verus_keep_ghost)]
use crate::plans::{is_table, tables_of, to_tables};
use crate::plans::{plan_named, table};
use crate::raising::lines_again;
#[cfg(verus_keep_ghost)]
use crate::rows::to_table;
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::table::{Line, same_line};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::{alert_of, module_of, plan_of, terms_of};
use crate::work::compare_events;

verus! {

/// The event a run was started by, to the definition.
pub open(crate) spec fn starter_of(by: Option<&String>) -> Option<Text> {
    match by {
        Some(id) => Some(id@),
        None => None,
    }
}

/// Whether a world is one of a run at hand: its first, with all of its plans
/// still to follow, and started by this event.
pub open(crate) spec fn starts(w: Here, by: Option<&String>, f: World) -> bool {
    &&& suits(w, f)
    &&& f.run.started_by == starter_of(by)
}

} // verus!

/// The rows that have an event behind them.
#[verus_spec(r =>
    ensures
        lines_of(r@) == lines_of(rows@).filter(|t: Tuple| t.behind.contains(id@)),
)]
fn with_event(rows: Vec<Line>, id: &String) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost has = |t: Tuple| t.behind.contains(id@); }
    proof! {
        assert(lines_of(rows@).take(0) =~= Seq::empty());
        reveal(Seq::filter);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            has == (|t: Tuple| t.behind.contains(id@)),
            lines_of(out@) == lines_of(rows@).take(i as int).filter(has),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        proof_decl! { let ghost before = lines_of(out@); }
        proof! {
            let all = lines_of(rows@);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all[i as int] == line_of(rows@[i as int]));
                        reveal(Seq::filter);
        }
        if rows[i].behind.has(id.as_str()) {
            out.push(same_line(&rows[i]));
            proof! { assert(lines_of(out@) =~= before.push(line_of(rows@[i as int]))); }
        }
        i += 1;
    }
    proof! { assert(lines_of(rows@).take(rows@.len() as int) =~= lines_of(rows@)); }
    out
}

/// The rows of a named plan in a run.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        well_formed(module_of(*w.module)),
        w.left == module_of(*w.module).plans.dom().len(),
    ensures
        forall|f: World| #[trigger] starts(*w, by, f) ==> agrees(
            *w,
            to_table(r),
            rows_of(f.module, plan@, f.env, f.run),
        ),
)]
pub(crate) fn rows_given(
    w: &Here<'_>,
    plan: &str,
    by: Option<&String>,
) -> Result<Vec<Line>, Ended> {
    let Some(p) = plan_named(w.module, plan) else {
        let none: Vec<Line> = Vec::new();
        proof! { assert(lines_of(none@) =~= Seq::empty()); }
        return Ok(none);
    };
    proof! { lemma_named(module_of(*w.module), plan@); }
    let row: Row = Vec::new();
    let at = alone(&row);
    let found = table(w, p, at);
    proof_decl! { let ghost given = to_table(found); }
    proof! {
        assert(record_of(row) =~= Seq::empty());
        assert forall|f: World| #[trigger] starts(*w, by, f) implies agrees(
            *w,
            given,
            formal::table(
                opentide_semantics::alert::world(f.module, f.env, f.run),
                f.module.plans[plan@],
                Sees::empty(Site { run: f.run.id, way: seq![Crumb::Plan(plan@)] }),
            ),
        ) by {
            let first = opentide_semantics::alert::world(f.module, f.env, f.run);
            assert(first == f);
            let s = Sees::empty(Site { run: f.run.id, way: seq![Crumb::Plan(plan@)] });
            assert(is_here(*w, at, f, s));
        }
    }
    match (found, by) {
        (Ok(rows), Some(id)) => {
            w.budget.spend(rows.len() as u64)?;
            Ok(with_event(rows, id))
        }
        (found, _) => found,
    }
}

/// Whether so many rows are enough.
#[verus_spec(r =>
    ensures
        r == opentide_semantics::alert::triggers(op, many as nat, count as nat),
)]
fn triggers(op: TriggerOp, many: usize, count: u64) -> bool {
    let many = many as u64;
    match op {
        TriggerOp::Gt => many > count,
        TriggerOp::Ge => many >= count,
        TriggerOp::Lt => many < count,
        TriggerOp::Le => many <= count,
        TriggerOp::Eq => many == count,
        TriggerOp::Ne => many != count,
    }
}

/// A row by itself, for each.
#[verus_spec(r =>
    ensures
        tables_of(r@) == lines_of(rows@).map_values(|t: Tuple| seq![t]),
)]
fn each_alone(rows: Vec<Line>) -> Vec<Vec<Line>> {
    let mut out: Vec<Vec<Line>> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> lines_of(#[trigger] out@[k]@) == seq![line_of(rows@[k])],
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let one = vec![same_line(&rows[i])];
        proof! { assert(lines_of(one@) =~= seq![line_of(rows@[i as int])]); }
        out.push(one);
        i += 1;
    }
    proof! { assert(tables_of(out@) =~= lines_of(rows@).map_values(|t: Tuple| seq![t])); }
    out
}

verus! {

/// A row joins the first table whose first row has its events behind it.
proof fn lemma_with(of: Seq<Table>, row: Tuple, j: int)
    requires
        0 <= j < of.len(),
        of[j][0].behind == row.behind,
        forall|i: int| 0 <= i < j ==> (#[trigger] of[i])[0].behind != row.behind,
    ensures
        with_events(of, row) == of.update(j, of[j].push(row)),
    decreases of.len(),
{
    let rest = of.drop_first();
    if j == 0 {
        assert(seq![of[0].push(row)] + rest =~= of.update(0, of[0].push(row)));
    } else {
        assert(of[0][0].behind != row.behind);
        assert forall|i: int| 0 <= i < j - 1 implies (#[trigger] rest[i])[0].behind
            != row.behind by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_with(rest, row, j - 1);
        assert(seq![of[0]] + rest.update(j - 1, of[j].push(row)) =~= of.update(j, of[j].push(row)));
    }
}

/// Or stands after all of them.
proof fn lemma_without(of: Seq<Table>, row: Tuple)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i])[0].behind != row.behind,
    ensures
        with_events(of, row) == of.push(seq![row]),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.push(seq![row]) =~= seq![seq![row]]);
    } else {
        let rest = of.drop_first();
        assert(of[0][0].behind != row.behind);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i])[0].behind
            != row.behind by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_without(rest, row);
        assert(seq![of[0]] + rest.push(seq![row]) =~= of.push(seq![row]));
    }
}

} // verus!

/// The rows, together when the same events stand behind them.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        tables_of(r@) == by_events(lines_of(rows@)),
)]
fn event_units(rows: Vec<Line>) -> Vec<Vec<Line>> {
    let mut out: Vec<Vec<Line>> = Vec::new();
    let mut i: usize = 0;
    proof! {
        assert(lines_of(rows@).take(0) =~= Seq::empty());
        assert(tables_of(out@) =~= by_events(Seq::empty()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            tables_of(out@) == by_events(lines_of(rows@).take(i as int)),
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k])@.len() > 0,
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let row = same_line(&rows[i]);
        proof_decl! {
            let ghost before = tables_of(out@);
            let ghost own = line_of(rows@[i as int]);
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= out@.len(),
                before == tables_of(out@),
                own == line_of(row),
                forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k])@.len() > 0,
                forall|k: int| 0 <= k < j ==> (#[trigger] before[k])[0].behind != own.behind,
            ensures
                j < out@.len() ==> before[j as int][0].behind == own.behind,
            decreases out@.len() - j,
        ))]
        while j < out.len() {
            proof! {
                assert(before[j as int] == lines_of(out@[j as int]@));
                assert(before[j as int][0] == line_of(out@[j as int]@[0]));
            }
            if out[j][0].behind.is_same(&row.behind) {
                break;
            }
            j += 1;
        }
        proof! {
            let all = lines_of(rows@);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == own);
        }
        if j < out.len() {
            proof! { lemma_with(before, own, j as int); }
            proof_decl! { let ghost was = out@[j as int]@; }
            out[j].push(row);
            proof! {
                assert(lines_of(out@[j as int]@) =~= lines_of(was).push(own));
                assert(tables_of(out@) =~= before.update(j as int, before[j as int].push(own)));
            }
        } else {
            proof! { lemma_without(before, own); }
            let one = vec![row];
            proof! { assert(lines_of(one@) =~= seq![own]); }
            out.push(one);
            proof! { assert(tables_of(out@) =~= before.push(seq![own])); }
        }
        i += 1;
    }
    proof! { assert(lines_of(rows@).take(rows@.len() as int) =~= lines_of(rows@)); }
    out
}

/// Some of the rows, by their numbers.
#[verus_spec(r =>
    requires
        forall|k: int| 0 <= k < of@.len() ==> #[trigger] of@[k] < rows@.len(),
    ensures
        lines_of(r@) == those(lines_of(rows@), ints_of(of@)),
)]
fn picked(rows: &Vec<Line>, of: &Vec<usize>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < of@.len() ==> #[trigger] of@[k] < rows@.len(),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == line_of(rows@[of@[k] as int]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(same_line(&rows[of[i]]));
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= those(lines_of(rows@), ints_of(of@))); }
    out
}

verus! {

/// The groups that have enough rows, as tables.
pub open(crate) spec fn enough(op: TriggerOp, count: nat, of: Seq<Group>, rows: Table) -> Seq<
    Table,
> {
    of.filter(|g: Group| opentide_semantics::alert::triggers(op, g.rows.len(), count)).map_values(
        |g: Group| those(rows, g.rows),
    )
}

/// One group more.
proof fn lemma_enough(op: TriggerOp, count: nat, of: Seq<Group>, g: Group, rows: Table)
    ensures
        enough(op, count, of.push(g), rows) == if opentide_semantics::alert::triggers(
            op,
            g.rows.len(),
            count,
        ) {
            enough(op, count, of, rows).push(those(rows, g.rows))
        } else {
            enough(op, count, of, rows)
        },
{
    reveal(Seq::filter);
    assert(of.push(g).drop_last() =~= of);
    assert(enough(op, count, of.push(g), rows) =~= if opentide_semantics::alert::triggers(
        op,
        g.rows.len(),
        count,
    ) {
        enough(op, count, of, rows).push(those(rows, g.rows))
    } else {
        enough(op, count, of, rows)
    });
}

} // verus!

/// The tables of the groups with enough rows, the last group first.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        crate::grouping::all_within(of@, rows@.len() as int),
    ensures
        tables_of(r@) == enough(op, count as nat, groups_of(of@), lines_of(rows@)),
)]
fn group_units(
    rows: &Vec<Line>,
    of: &Vec<crate::grouping::Gathered>,
    op: TriggerOp,
    count: u64,
) -> Vec<Vec<Line>> {
    let mut out: Vec<Vec<Line>> = Vec::new();
    let mut i = of.len();
    proof! {
        reveal(Seq::filter);
        assert(groups_of(of@).take(0) =~= Seq::empty());
        assert(tables_of(out@) =~= enough(op, count as nat, Seq::empty(), lines_of(rows@)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            crate::grouping::all_within(of@, rows@.len() as int),
            tables_of(out@) == enough(
                op,
                count as nat,
                groups_of(of@).take(of@.len() - i),
                lines_of(rows@),
            ),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof_decl! { let ghost before = tables_of(out@); }
        proof! {
            let all = groups_of(of@);
            let n = of@.len() - 1 - i;
            assert(all[n] == group_of(of@[i as int]));
            assert(all.take(n + 1) =~= all.take(n).push(all[n]));
            lemma_enough(op, count as nat, all.take(n), all[n], lines_of(rows@));
            assert(crate::grouping::are_rows(of@[i as int].rows@, rows@.len() as int));
        }
        if triggers(op, of[i].rows.len(), count) {
            out.push(picked(rows, &of[i].rows));
            proof! {
                assert(tables_of(out@) =~= before.push(
                    those(lines_of(rows@), ints_of(of@[i as int].rows@)),
                ));
            }
        }
    }
    proof! { assert(groups_of(of@).take(of@.len() as int) =~= groups_of(of@)); }
    out
}

/// What a run's rows would raise.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        well_formed(module_of(*w.module)),
        module_of(*w.module).alert == Some(alert_of(*rule)),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> agrees(
            *w,
            to_tables(r),
            found(f, alert_of(*rule), lines_of(rows@)),
        ),
)]
pub(crate) fn units(w: &Here<'_>, rule: &Alert, rows: Vec<Line>) -> Result<Vec<Vec<Line>>, Ended> {
    let op = rule.trigger.0;
    let count = limit(w.env, &rule.trigger.1)?;
    let none: Vec<Vec<Line>> = Vec::new();
    proof! { assert(tables_of(none@) =~= Seq::empty()); }
    if let Unit::Group = rule.unit {
        proof! { lemma_alert(module_of(*w.module), *rule); }
        let row: Row = Vec::new();
        let at = alone(&row);
        let how = (MissingKey::Same, ListKey::Whole);
        let found = grouped_on(w, &rule.group_by, how, &rows, at);
        proof_decl! { let ghost given = to_groups(found); }
        proof! {
            assert(record_of(row) =~= Seq::empty());
            assert forall|f: World| #[trigger] suits(*w, f) implies agrees(
                *w,
                given,
                grouped_by(
                    by_terms(f, terms_of(rule.group_by), how),
                    lines_of(rows@),
                    alert_scope(f.run.id, 1, Seq::empty()),
                    rows@.len(),
                ),
            ) by {
                assert(is_here(*w, at, f, alert_scope(f.run.id, 1, Seq::empty())));
            }
        }
        let all = found?;
        return Ok(group_units(&rows, &all.groups, op, count));
    }
    if !triggers(op, rows.len(), count) {
        return Ok(none);
    }
    match rule.unit {
        Unit::Row => Ok(each_alone(rows)),
        Unit::Event => {
            compare_events(w.budget, &rows)?;
            Ok(event_units(rows))
        }
        _ => {
            proof_decl! { let ghost all = rows@; }
            let one = vec![rows];
            proof! { assert(tables_of(one@) =~= seq![lines_of(all)]); }
            Ok(one)
        }
    }
}

/// Whether a part of a rule reads a row of an alert.
#[verus_spec(r =>
    ensures
        r == opentide_semantics::alert::reads_a_row(alert_of(*rule)),
)]
fn reads_a_row(rule: &Alert) -> bool {
    let by_values = matches!(rule.dedup, Some(Dedup::SameValues(..) | Dedup::Joins(..)));
    let in_order = match &rule.cap {
        Some(cap) => cap.order.is_some(),
        None => false,
    };
    rule.consumes.is_some()
        || by_values
        || matches!(rule.suppression, Some((_, _, false)))
        || in_order
}

/// The alerts of a run, each with the row it is known by first.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> tables_of(r@) == led(
                f, alert_of(*rule), tables_of(now@)),
            Err(why) => lacks_here(*w, why),
        },
)]
fn known_first(w: &Here<'_>, rule: &Alert, now: Vec<Vec<Line>>) -> Result<Vec<Vec<Line>>, Ended> {
    if !reads_a_row(rule) {
        return Ok(now);
    }
    let mut out: Vec<Vec<Line>> = Vec::with_capacity(now.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= now@.len(),
            out@.len() == i,
            opentide_semantics::alert::reads_a_row(alert_of(*rule)),
            forall|f: World, k: int| #[trigger] suits(*w, f) && 0 <= k < i ==> lines_of(
                (#[trigger] out@[k])@) == led(f, alert_of(*rule), tables_of(now@))[k],
        decreases now@.len() - i,
    ))]
    while i < now.len() {
        let rows = &now[i];
        let picks = order(w.env, rows.len())?;
        out.push(picked(rows, &picks));
        proof! {
            let k = i as int;
            assert forall|f: World| #[trigger] suits(*w, f) implies lines_of(out@[k]@) == led(
                f, alert_of(*rule), tables_of(now@))[k] by {
                let site = alert_scope(f.run.id, 6, Seq::empty()).site.at(Crumb::Row(k as nat));
                assert(extends(f.env, given_of(*w.env)));
                assert(picked_of(f.env, site, rows@.len()) == numbers_of(picks@));
                assert(tables_of(now@)[k] == lines_of(rows@));
                assert(lines_of(out@[k]@) =~= shuffled(f.env, site, lines_of(rows@)));
            }
        }
        i += 1;
    }
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies tables_of(out@) == led(
            f, alert_of(*rule), tables_of(now@)) by {
            assert(tables_of(out@) =~= led(f, alert_of(*rule), tables_of(now@)));
        }
    }
    Ok(out)
}

/// The alerts of a run in the order they are looked at.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|f: World| #[trigger] suits(*w, f) ==> tables_of(r@) == in_turn(
                f, alert_of(*rule), led(f, alert_of(*rule), tables_of(now@))),
            Err(why) => lacks_here(*w, why),
        },
)]
pub(crate) fn turned(
    w: &Here<'_>,
    rule: &Alert,
    now: Vec<Vec<Line>>,
) -> Result<Vec<Vec<Line>>, Ended> {
    proof_decl! { let ghost found = tables_of(now@); }
    let now = known_first(w, rule, now)?;
    if rule.dedup.is_none() && !matches!(rule.suppression, Some((_, _, false))) {
        return Ok(now);
    }
    let picks = order(w.env, now.len())?;
    let mut out: Vec<Vec<Line>> = Vec::with_capacity(picks.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= picks@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < picks@.len() ==> #[trigger] picks@[k] < now@.len(),
            forall|k: int| 0 <= k < i ==> lines_of((#[trigger] out@[k])@) == lines_of(
                now@[picks@[k] as int]@),
        decreases picks@.len() - i,
    ))]
    while i < picks.len() {
        out.push(lines_again(&now[picks[i]]));
        i += 1;
    }
    proof! {
        assert forall|f: World| #[trigger] suits(*w, f) implies tables_of(out@) == in_turn(
            f, alert_of(*rule), led(f, alert_of(*rule), found)) by {
            let site = alert_scope(f.run.id, 5, Seq::empty()).site;
            assert(extends(f.env, given_of(*w.env)));
            assert(picked_of(f.env, site, now@.len()) == numbers_of(picks@));
            assert(tables_of(out@) =~= shuffled(f.env, site, tables_of(now@)));
        }
    }
    Ok(out)
}

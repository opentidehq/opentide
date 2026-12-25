//! **Lineage** of a module (specs/mir.md, "Three readings"): what it asks of
//! the events of each source, and that two traces that have the same in that
//! raise the same alerts.

use vstd::prelude::*;

use crate::alert::*;
#[cfg(verus_keep_ghost)]
use crate::alerts_near::*;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::{lemma_fewer, near};
#[cfg(verus_keep_ghost)]
use crate::depends::lemma_table;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::formed::{self, alert_parts, cap_terms, deciding, maybe_terms, suppression_terms};
use crate::keys::*;
#[cfg(verus_keep_ghost)]
use crate::lineage::*;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
#[cfg(verus_keep_ghost)]
use crate::module::entry;
use crate::module::{Alert as Rule, Dedup, Module, Term, Timing};
#[cfg(verus_keep_ghost)]
use crate::nodes::event_row;
#[cfg(verus_keep_ghost)]
use crate::owned::*;
use crate::part::Parts;
#[cfg(verus_keep_ghost)]
use crate::part::{At, Part, Way, at, maybe_order, part_at, set_terms, some_terms};
#[cfg(verus_keep_ghost)]
use crate::reading::*;
use crate::sources::Asks;
#[cfg(verus_keep_ghost)]
use crate::sources::*;
use crate::value::*;
use crate::words::*;

verus! {

/// The terms of a module's rule that are asked for: those that decide, and
/// those of its payload when that is.
pub open spec fn rule_parts(m: Module, paid: bool) -> Parts {
    match m.alert {
        Some(rule) => if paid {
            alert_parts(rule)
        } else {
            deciding(rule)
        },
        None => Seq::empty(),
    }
}

/// Whether the order of a rule's cap may be any.
pub open spec fn any_cap(rule: Rule) -> bool {
    rule.cap matches Some(cap) && cap.order matches Some(order) && may_be_any(order)
}

/// What is asked of the rows of `main`, when some columns of them are: those,
/// and what the rule reads.
pub open spec fn of_main(m: Module, shown: Columns, paid: bool) -> Columns {
    shown.and(own_of(rule_parts(m, paid), None)).and(
        whole_if(m.alert matches Some(rule) && any_cap(rule)),
    )
}

/// What `consumes` reads of an event.
pub open spec fn of_consumed(m: Module) -> Columns {
    match m.alert {
        Some(rule) => match rule.consumes {
            Some(per) => own_of(some_terms(per), None),
            None => Columns::none(),
        },
        None => Columns::none(),
    }
}

/// Whether a module asks the events of a source for a column, or for the whole
/// row: by `main`, by a plan in a term of its rule, by `consumes`, or by the
/// plan of a guardrail, of which only the number of rows is read.
pub open spec fn module_asks_for(
    m: Module,
    shown: Columns,
    paid: bool,
    source: Text,
    column: Option<Text>,
) -> bool {
    let left = m.plans.dom().len();
    ||| m.plans.contains_key(entry()) && asks_for(
        m,
        Part::Plan(m.plans[entry()]),
        of_main(m, shown, paid),
        source,
        left,
        column,
    )
    ||| exists|i: int|
        0 <= i < rule_parts(m, paid).len() && asks_for(
            m,
            (#[trigger] rule_parts(m, paid)[i]).0,
            Columns::all(),
            source,
            left,
            column,
        )
    ||| has_column(of_consumed(m), column)
    ||| exists|plan: Text| #[trigger]
        guards(m, plan) && asks_for(
            m,
            Part::Plan(m.plans[plan]),
            Columns::none(),
            source,
            left,
            column,
        )
}

/// Whether a guardrail counts the rows of a plan.
pub open spec fn guards(m: Module, plan: Text) -> bool {
    &&& m.plans.contains_key(plan)
    &&& m.alert matches Some(rule) && exists|i: int|
        0 <= i < rule.guardrails.len() && (#[trigger] rule.guardrails[i]).2 == Some(plan)
}

/// What a module asks of the events of each source, when some columns of the
/// rows of its alerts are asked of it, and their payload or not.
pub open spec fn module_asks(m: Module, shown: Columns, paid: bool) -> Asks {
    |source: Text|
        Columns {
            names: ISet::new(|c: Text| module_asks_for(m, shown, paid, source, Some(c))),
            whole: module_asks_for(m, shown, paid, source, None),
        }
}

/// Two runs that differ in their events alone, and those are one to the
/// module.
pub open spec fn runs_alike(m: Module, r: Run, q: Run, most: Asks) -> bool {
    &&& q == Run { events: q.events, ..r }
    &&& events_alike(m, r.events, q.events, most)
}

/// A module reads what its plans name.
proof fn lemma_plans_read(m: Module)
    ensures
        forall|plan: Text| #[trigger]
            m.plans.contains_key(plan) ==> is_of(m, Part::Plan(m.plans[plan])),
{
    hide(is_named);
    assert forall|plan: Text| #[trigger] m.plans.contains_key(plan) implies is_of(
        m,
        Part::Plan(m.plans[plan]),
    ) by {
        let of = Part::Plan(m.plans[plan]);
        assert forall|way: Way, source: Text| #[trigger]
            part_at(of, way) is Some && #[trigger] is_named(
                part_at(of, way)->0,
                source,
            ) implies is_read(m, source) by {
            assert(at(m, At { plan, way }) == part_at(of, way));
        }
    }
}

/// And what the terms of its rule do.
proof fn lemma_rule_read(m: Module, paid: bool, i: int)
    requires
        0 <= i < rule_parts(m, paid).len(),
    ensures
        is_of(m, rule_parts(m, paid)[i].0),
{
    hide(is_named);
    hide(deciding);
    let rule = m.alert->0;
    assert(alert_parts(rule)[i] == rule_parts(m, paid)[i]);
    let of = rule_parts(m, paid)[i].0;
    assert forall|way: Way, source: Text| #[trigger]
        part_at(of, way) is Some && #[trigger] is_named(
            part_at(of, way)->0,
            source,
        ) implies is_read(m, source) by {
        assert(part_at(alert_parts(rule)[i].0, way) is Some);
    }
}

/// The terms of a rule are terms.
proof fn lemma_rule_terms(m: Module, paid: bool)
    ensures
        forall|i: int|
            0 <= i < rule_parts(m, paid).len() ==> (#[trigger] rule_parts(m, paid)[i]).0 is Term,
{
    if let Some(rule) = m.alert {
        if let Some(cap) = rule.cap {
            if let Some(order) = cap.order {
                order_are_terms(order);
            }
        }
        let of = deciding(rule);
        assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 is Term by {}
    }
}

/// Those of an order are.
proof fn order_are_terms(order: crate::module::Choice<Seq<crate::module::OrderKey>>)
    ensures
        forall|i: int|
            0 <= i < crate::part::order_terms(order).len() ==> (#[trigger] crate::part::order_terms(
                order,
            )[i]).0 is Term,
{
    if let crate::module::Choice::Open(open) = order {
        if let Some(of) = open.candidates {
            let is_term = |p: (Part, Seq<crate::part::Role>)| p.0 is Term;
            let each = crate::part::each_order(of);
            assert forall|i: int| 0 <= i < each.len() implies crate::each::all(
                #[trigger] each[i],
                is_term,
            ) by {
                reveal(crate::each::all);
            }
            crate::each::all_flat(each, is_term);
            assert forall|i: int| 0 <= i < each.flatten().len() implies (
            #[trigger] each.flatten()[i]).0 is Term by {
                crate::each::lemma_one(each.flatten(), is_term, i);
            }
        }
    }
}

/// Two worlds whose events are one to a module.
pub open spec fn worlds_alike(m: Module, w: World, v: World, most: Asks) -> bool {
    &&& differ_in_events(w, v)
    &&& w.module == m
    &&& w.left == m.plans.dom().len()
    &&& events_alike(m, w.run.events, v.run.events, most)
}

/// In those, `main` and the plans of guardrails agree.
proof fn plans_agree(m: Module, w: World, v: World, shown: Columns, paid: bool)
    requires
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
    ensures
        m.plans.contains_key(entry()) ==> agree(
            w,
            v,
            Part::Plan(m.plans[entry()]),
            of_main(m, shown, paid),
        ),
        forall|plan: Text| #[trigger]
            guards(m, plan) ==> agree(w, v, Part::Plan(m.plans[plan]), Columns::none()),
{
    hide(agree);
    hide(events_alike);
    hide(asks_for);
    hide(is_of);
    hide(of_main);
    hide(rule_parts);
    hide(of_consumed);
    let most = module_asks(m, shown, paid);
    lemma_plans_read(m);
    if m.plans.contains_key(entry()) {
        let of = Part::Plan(m.plans[entry()]);
        assert(asks_within(m, of, of_main(m, shown, paid), w.left, most));
        alike_agree(m, w, v, of, of_main(m, shown, paid), most);
    }
    assert forall|plan: Text| #[trigger] guards(m, plan) implies agree(
        w,
        v,
        Part::Plan(m.plans[plan]),
        Columns::none(),
    ) by {
        let of = Part::Plan(m.plans[plan]);
        assert(asks_within(m, of, Columns::none(), w.left, most));
        alike_agree(m, w, v, of, Columns::none(), most);
    }
}

/// And the terms of the rule are settled.
proof fn rule_settled(m: Module, w: World, v: World, shown: Columns, paid: bool)
    requires
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
    ensures
        settled(w, v, rule_parts(m, paid), of_main(m, shown, paid)),
{
    hide(agree);
    hide(events_alike);
    hide(asks_for);
    hide(is_of);
    hide(rule_parts);
    hide(of_consumed);
    let most = module_asks(m, shown, paid);
    let of = rule_parts(m, paid);
    lemma_plans_read(m);
    lemma_rule_terms(m, paid);
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 is Term && agree(
        w,
        v,
        of[i].0,
        Columns::all(),
    ) by {
        lemma_rule_read(m, paid, i);
        assert(asks_within(m, of[i].0, Columns::all(), w.left, most));
        alike_agree(m, w, v, of[i].0, Columns::all(), most);
    }
    assert(own_of(of, None).within(of_main(m, shown, paid)));
    lemma_settled(w, v, of, of_main(m, shown, paid));
}

/// Each part of it.
pub open spec fn all_settled(w: World, v: World, rule: Rule, columns: Columns) -> bool {
    &&& settled(w, v, some_terms(rule.group_by), columns)
    &&& rule.consumes matches Some(per) ==> settled(w, v, some_terms(per), columns)
    &&& rule.dedup matches Some(dedup) ==> settled(w, v, dedup_terms(dedup), columns)
    &&& rule.suppression matches Some((_, by, _)) ==> settled(w, v, some_terms(by.terms), columns)
    &&& rule.cap matches Some(cap) ==> settled(w, v, maybe_order(cap.order), columns)
}

proof fn lemma_all_settled(w: World, v: World, rule: Rule, columns: Columns)
    requires
        settled(w, v, deciding(rule), columns),
    ensures
        all_settled(w, v, rule, columns),
{
    hide(settled);
    hide(some_terms);
    let a = some_terms(rule.group_by);
    let b = cap_terms(rule.cap);
    let c = formed::dedup_terms(rule.dedup);
    let d = maybe_terms(rule.consumes);
    let e = suppression_terms(rule.suppression);
    assert(deciding(rule) == a + b + c + d + e);
    settled_and(w, v, a + b + c + d, e, columns);
    settled_and(w, v, a + b + c, d, columns);
    settled_and(w, v, a + b, c, columns);
    settled_and(w, v, a, b, columns);
}

/// The rows of a plan in two runs.
proof fn rows_near(m: Module, plan: Text, e: Env, r: Run, q: Run, columns: Columns)
    requires
        differ_in_events(world(m, e, r), world(m, e, q)),
        m.plans.contains_key(plan) ==> agree(
            world(m, e, r),
            world(m, e, q),
            Part::Plan(m.plans[plan]),
            columns,
        ),
    ensures
        fates_near(rows_of(m, plan, e, r), rows_of(m, plan, e, q), columns),
{
    hide(agree);
    hide(near);
    if m.plans.contains_key(plan) {
        let (w, v) = (world(m, e, r), world(m, e, q));
        assert(r.id == q.id && r.started_by == q.started_by);
        let start = Scope::empty(Site { run: r.id, way: seq![Crumb::Plan(plan)] });
        lemma_table(w, v, m.plans[plan], start, columns);
        if let (Ok(a), Ok(b), Some(id)) = (
            table(w, m.plans[plan], start),
            table(v, m.plans[plan], start),
            r.started_by,
        ) {
            let f = |t: Tuple| t.behind.contains(id);
            let near_row = |s: Tuple, t: Tuple| near(s.row, t.row, columns) && s.behind == t.behind;
            assert forall|i: int| 0 <= i < a.len() implies f(#[trigger] a[i]) == f(b[i]) && (f(a[i])
                ==> near_row(a[i], b[i])) by {
                assert(near(a[i].row, b[i].row, columns));
            }
            kept_pairs(a, b, f, f, near_row);
            assert forall|i: int| 0 <= i < a.filter(f).len() implies near(
                (#[trigger] a.filter(f)[i]).row,
                b.filter(f)[i].row,
                columns,
            ) && a.filter(f)[i].behind == b.filter(f)[i].behind by {
                assert(near_row(a.filter(f)[i], b.filter(f)[i]));
            }
        }
    }
}

/// One event is consumed if one like it is.
proof fn consumed_too(
    w: World,
    v: World,
    per: Seq<Term>,
    r: Seq<Raised>,
    q: Seq<Raised>,
    x: Event,
    y: Event,
)
    requires
        w.module == v.module,
        read_of(w.module, w.run.events).len() == read_of(v.module, v.run.events).len(),
        forall|k: int|
            0 <= k < read_of(w.module, w.run.events).len() ==> {
                let (a, b) = (#[trigger]
                    read_of(w.module, w.run.events)[k],
                    read_of(v.module, v.run.events)[k],
                );
                a.id == b.id && a.source == b.source && a.time == b.time
            },
        r.len() == q.len(),
        forall|i: int|
            0 <= i < r.len() ==> behind((#[trigger] r[i]).rows) == behind(q[i].rows) && alert_key(
                found_in(w, r[i]),
                per,
                r[i].rows,
            ) == alert_key(found_in(v, q[i]), per, q[i].rows),
        x.time == y.time,
        x.source == y.source,
        event_key(w, per, x) == event_key(v, per, y),
        consumed(w, per, r, x),
    ensures
        consumed(v, per, q, y),
{
    hide(alert_key);
    hide(event_key);
    hide(found_in);
    hide(behind);
    hide(is_read);
    let read = |v: Event| is_read(w.module, v.source);
    let (i, j) = choose|i: int, j: int|
        0 <= i < r.len() && 0 <= j < w.run.events.len() && {
            let last = #[trigger] w.run.events[j];
            &&& is_read(w.module, last.source)
            &&& behind((#[trigger] r[i]).rows).contains(last.id)
            &&& x.time <= last.time
            &&& alert_key(found_in(w, r[i]), per, r[i].rows) is Ok
            &&& alert_key(found_in(w, r[i]), per, r[i].rows) == event_key(w, per, x)
        };
    let last = w.run.events[j];
    let (a, b) = (read_of(w.module, w.run.events), read_of(v.module, v.run.events));
    w.run.events.lemma_filter_contains(read, j);
    let k = choose|k: int| 0 <= k < a.len() && a[k] == last;
    v.run.events.lemma_filter_pred(read, k);
    kept_from(v.run.events, read, k);
    let l = choose|l: int| 0 <= l < v.run.events.len() && v.run.events[l] == b[k];
    assert(a[k].id == b[k].id);
    assert(behind(q[i].rows) == behind(r[i].rows));
    assert(v.run.events[l].id == last.id);
}

/// What one event gives for the terms of `consumes`.
proof fn event_key_near(w: World, v: World, per: Seq<Term>, x: Event, y: Event, most: Asks)
    requires
        events_same(x, y, most),
        settled(w, v, some_terms(per), own_of(some_terms(per), None)),
        own_of(some_terms(per), None).within(most(x.source)),
    ensures
        event_key(w, per, x) == event_key(v, per, y),
{
    hide(near);
    hide(settled);
    hide(alert_key);
    hide(own_of);
    hide(event_row);
    let own = own_of(some_terms(per), None);
    lemma_fewer(event_row(x), event_row(y), most(x.source), own);
    let one = |v: Event| seq![Tuple { row: event_row(v), behind: Set::<Text>::empty() }];
    assert(tables_near(one(x), one(y), own));
    alert_key_near(w, v, per, own, one(x), one(y));
}

/// And all of them.
proof fn event_keys_near(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    r: Seq<Raised>,
    q: Seq<Raised>,
    most: Asks,
)
    requires
        worlds_alike(m, w, v, most),
        r.len() == q.len(),
        rule.consumes matches Some(per) ==> {
            &&& settled(w, v, some_terms(per), own_of(some_terms(per), None))
            &&& forall|source: Text| own_of(some_terms(per), None).within(#[trigger] most(source))
        },
    ensures
        event_keys(w, rule, r) == event_keys(v, rule, q),
{
    hide(settled);
    hide(own_of);
    hide(is_read);
    hide(event_key);
    hide(events_same);
    if let Some(per) = rule.consumes {
        let (a, b) = (read_of(m, w.run.events), read_of(m, v.run.events));
        let f = |i: int| event_key(w, per, a[i]);
        let g = |i: int| event_key(v, per, b[i]);
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] f(i) == g(i) by {
            assert(events_same(a[i], b[i], most));
            event_key_near(w, v, per, a[i], b[i], most);
        }
        each_same(a.len(), f, g);
    }
}

/// `consumes` leaves of two runs what is one to the module.
proof fn unconsumed_alike(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    r: Seq<Raised>,
    q: Seq<Raised>,
    columns: Columns,
    most: Asks,
)
    requires
        worlds_alike(m, w, v, most),
        raised_near(r, q, columns),
        rule.consumes matches Some(per) ==> {
            &&& then_settled(w, v, r, q, some_terms(per), columns)
            &&& settled(w, v, some_terms(per), own_of(some_terms(per), None))
            &&& forall|source: Text| own_of(some_terms(per), None).within(#[trigger] most(source))
        },
    ensures
        worlds_alike(m, unconsumed(w, rule, r), unconsumed(v, rule, q), most),
{
    hide(near);
    hide(settled);
    hide(alert_key);
    hide(event_key);
    hide(found_in);
    hide(is_read);
    hide(tables_near);
    hide(event_row);
    hide(own_of);
    if let Some(per) = rule.consumes {
        let (f, g) = (|x: Event| !consumed(w, per, r, x), |y: Event| !consumed(v, per, q, y));
        let (a, b) = (read_of(m, w.run.events), read_of(m, v.run.events));
        assert forall|i: int| 0 <= i < r.len() implies behind((#[trigger] r[i]).rows) == behind(
            q[i].rows,
        ) && alert_key(found_in(w, r[i]), per, r[i].rows) == alert_key(
            found_in(v, q[i]),
            per,
            q[i].rows,
        ) by {
            behind_near(r[i].rows, q[i].rows, columns);
            alert_key_near(
                found_in(w, r[i]),
                found_in(v, q[i]),
                per,
                columns,
                r[i].rows,
                q[i].rows,
            );
        }
        assert forall|i: int| 0 <= i < q.len() implies behind((#[trigger] q[i]).rows) == behind(
            r[i].rows,
        ) && alert_key(found_in(v, q[i]), per, q[i].rows) == alert_key(
            found_in(w, r[i]),
            per,
            r[i].rows,
        ) by {
            assert(r[i].at == q[i].at);
        }
        assert forall|k: int| 0 <= k < b.len() implies {
            let (y, x) = (#[trigger] b[k], a[k]);
            y.id == x.id && y.source == x.source && y.time == x.time
        } by {
            assert(events_same(a[k], b[k], most));
        }
        assert forall|k: int| 0 <= k < a.len() implies f(#[trigger] a[k]) == g(b[k]) by {
            let (x, y) = (a[k], b[k]);
            assert(events_same(x, y, most));
            event_key_near(w, v, per, x, y, most);
            if consumed(w, per, r, x) {
                consumed_too(w, v, per, r, q, x, y);
            }
            if consumed(v, per, q, y) {
                consumed_too(v, w, per, q, r, y, x);
            }
        }
        kept_alike(m, w.run.events, v.run.events, most, f, g);
    }
}

/// What two runs left, one to who asks for some columns of the rows.
pub open spec fn histories_near(
    m: Module,
    h: History,
    g: History,
    columns: Columns,
    most: Asks,
) -> bool {
    &&& raised_near(h.raised, g.raised, columns)
    &&& forall|i: int|
        0 <= i < h.raised.len() ==> runs_alike(
            m,
            (#[trigger] h.raised[i]).run,
            g.raised[i].run,
            most,
        )
    &&& raised_near(h.known, g.known, columns)
    &&& forall|i: int|
        0 <= i < h.known.len() ==> runs_alike(m, (#[trigger] h.known[i]).run, g.known[i].run, most)
    &&& raised_near(h.waiting, g.waiting, columns)
    &&& h.open == g.open
    &&& h.counts == g.counts
    &&& h.off == g.off
}

/// The guardrails count the same.
proof fn guarded_near(m: Module, w: World, v: World, rule: Rule, shown: Columns, paid: bool)
    requires
        m.alert == Some(rule),
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
    ensures
        guarded(w, rule) == guarded(v, rule),
{
    hide(agree);
    hide(events_alike);
    hide(rows_of);
    hide(near);
    plans_agree(m, w, v, shown, paid);
    assert forall|i: int| 0 <= i < rule.guardrails.len() implies guarded(w, rule)[i]
        == #[trigger] guarded(v, rule)[i] by {
        if let Some(plan) = rule.guardrails[i].2 {
            if m.plans.contains_key(plan) {
                assert(guards(m, plan));
            }
            rows_near(m, plan, w.env, w.run, v.run, Columns::none());
        }
    }
    assert(guarded(w, rule) =~= guarded(v, rule));
}

/// As many were raised since a time.
proof fn later_near(a: Seq<Raised>, b: Seq<Raised>, from: int, columns: Columns)
    requires
        raised_near(a, b, columns),
    ensures
        a.filter(|r: Raised| r.at > from).len() == b.filter(|r: Raised| r.at > from).len(),
{
    hide(tables_near);
    let f = |r: Raised| r.at > from;
    kept_pairs(a, b, f, f, |x: Raised, y: Raised| true);
}

/// The guardrails break at once.
proof fn broken_near(w: World, v: World, rule: Rule, h: History, g: History, columns: Columns)
    requires
        w.env == v.env,
        w.run.now == v.run.now,
        raised_near(h.raised, g.raised, columns),
        h.counts == g.counts,
    ensures
        broken(w, rule, h) == broken(v, rule, g),
{
    hide(tables_near);
    assert forall|i: int| 0 <= i < rule.guardrails.len() implies {
        let (n, per, of) = #[trigger] rule.guardrails[i];
        let from = w.run.now - taken(w.env, per);
        h.raised.filter(|r: Raised| r.at > from).len() == g.raised.filter(
            |r: Raised| r.at > from,
        ).len()
    } by {
        let from = w.run.now - taken(w.env, rule.guardrails[i].1);
        later_near(h.raised, g.raised, from, columns);
    }
}

/// What two runs raise, or stopped alike.
spec fn rans_near(
    m: Module,
    a: Fate<History>,
    b: Fate<History>,
    columns: Columns,
    most: Asks,
) -> bool {
    match (a, b) {
        (Ok(a), Ok(b)) => histories_near(m, a, b, columns, most),
        (Err(a), Err(b)) => a == b,
        _ => false,
    }
}

/// What decides is settled.
proof fn decided(m: Module, w: World, v: World, rule: Rule, shown: Columns, paid: bool)
    requires
        m.alert == Some(rule),
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
    ensures
        all_settled(w, v, rule, of_main(m, shown, paid)),
        any_cap(rule) ==> of_main(m, shown, paid).whole,
        paid ==> settled(w, v, set_terms(rule.payload), of_main(m, shown, paid)),
{
    hide(settled);
    hide(deciding);
    hide(all_settled);
    hide(events_alike);
    hide(module_asks);
    let columns = of_main(m, shown, paid);
    rule_settled(m, w, v, shown, paid);
    if paid {
        settled_and(w, v, deciding(rule), set_terms(rule.payload), columns);
    }
    lemma_all_settled(w, v, rule, columns);
}

/// The terms of `consumes` are settled in what they ask for, which is asked of
/// every source.
proof fn consumes_settled(m: Module, w: World, v: World, per: Seq<Term>, shown: Columns, paid: bool)
    requires
        m.alert matches Some(rule) && rule.consumes == Some(per),
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
    ensures
        settled(w, v, some_terms(per), own_of(some_terms(per), None)),
        forall|source: Text|
            own_of(some_terms(per), None).within(#[trigger] module_asks(m, shown, paid)(source)),
{
    hide(events_alike);
    hide(own_of);
    hide(asks_for);
    let own = own_of(some_terms(per), None);
    decided(m, w, v, m.alert->0, shown, paid);
    assert(settled(w, v, some_terms(per), of_main(m, shown, paid)));
    settled_own(w, v, some_terms(per), of_main(m, shown, paid));
    assert forall|source: Text| own.within(#[trigger] module_asks(m, shown, paid)(source)) by {
        assert forall|c: Option<Text>| #[trigger] has_column(own, c) implies module_asks_for(
            m,
            shown,
            paid,
            source,
            c,
        ) by {}
        assert(has_column(own, None) == own.whole);
        assert forall|c: Text| #[trigger] own.names.contains(c) implies module_asks_for(
            m,
            shown,
            paid,
            source,
            Some(c),
        ) by {
            assert(has_column(own, Some(c)));
        }
    }
}

/// What is left after two runs.
proof fn after_near(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    x: (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
    y: (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
    open: Seq<Opened>,
    columns: Columns,
    most: Asks,
)
    requires
        histories_near(m, h, g, columns, most),
        runs_alike(m, w.run, v.run, most),
        w.env == v.env,
        guarded(w, rule) == guarded(v, rule),
        capped_near(Ok(x), Ok(y), columns),
        opened_by(w, rule, open, x.2) == opened_by(v, rule, open, y.2),
    ensures
        histories_near(
            m,
            left_after(w, rule, h, x, open),
            left_after(v, rule, g, y, open),
            columns,
            most,
        ),
{
    hide(tables_near);
    hide(events_alike);
    hide(broken);
    hide(guarded);
    hide(opened_by);
    let (a, b) = (left_after(w, rule, h, x, open), left_after(v, rule, g, y, open));
    assert forall|i: int| 0 <= i < a.known.len() implies (#[trigger] a.known[i]).at == b.known[i].at
        && a.known[i].more == b.known[i].more && tables_near(
        a.known[i].rows,
        b.known[i].rows,
        columns,
    ) && runs_alike(m, a.known[i].run, b.known[i].run, most) by {
        let n = h.known.len() as int;
        if i < n {
            assert(h.known[i].at == g.known[i].at);
            assert(a.known[i] == h.known[i] && b.known[i] == g.known[i]);
        } else {
            assert(tables_near(x.2[i - n], y.2[i - n], columns));
        }
    }
    assert forall|i: int| 0 <= i < a.raised.len() implies (#[trigger] a.raised[i]).at
        == b.raised[i].at && a.raised[i].more == b.raised[i].more && tables_near(
        a.raised[i].rows,
        b.raised[i].rows,
        columns,
    ) && runs_alike(m, a.raised[i].run, b.raised[i].run, most) by {
        let n = h.raised.len() as int;
        if i < n {
            assert(h.raised[i].at == g.raised[i].at);
            assert(a.raised[i] == h.raised[i] && b.raised[i] == g.raised[i]);
        } else {
            assert(x.0[i - n].1 == y.0[i - n].1);
        }
    }
    assert forall|i: int| 0 <= i < a.waiting.len() implies (#[trigger] a.waiting[i]).at
        == b.waiting[i].at && a.waiting[i].more == b.waiting[i].more && tables_near(
        a.waiting[i].rows,
        b.waiting[i].rows,
        columns,
    ) by {
        assert(tables_near(x.1[i], y.1[i], columns));
    }
    broken_near(w, v, rule, History { off: false, ..a }, History { off: false, ..b }, columns);
}

/// What two runs outside the rule's hours leave.
proof fn idle_near(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    shown: Columns,
    paid: bool,
)
    requires
        m.alert == Some(rule),
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
        histories_near(m, h, g, of_main(m, shown, paid), module_asks(m, shown, paid)),
    ensures
        histories_near(
            m,
            idle(w, rule, h),
            idle(v, rule, g),
            of_main(m, shown, paid),
            module_asks(m, shown, paid),
        ),
{
    hide(tables_near);
    hide(events_alike);
    hide(broken);
    hide(guarded);
    hide(module_asks);
    hide(of_main);
    guarded_near(m, w, v, rule, shown, paid);
    let (a, b) = (idle(w, rule, h), idle(v, rule, g));
    broken_near(
        w,
        v,
        rule,
        History { off: false, ..a },
        History { off: false, ..b },
        of_main(m, shown, paid),
    );
}

/// The terms of the alert's keys were settled when two histories were made.
proof fn keys_were(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    shown: Columns,
    paid: bool,
)
    requires
        m.alert == Some(rule),
        w.module == m,
        differ_in_events(w, v),
        histories_near(m, h, g, of_main(m, shown, paid), module_asks(m, shown, paid)),
    ensures
        rule.dedup matches Some(dedup) ==> then_settled(
            w,
            v,
            h.known,
            g.known,
            dedup_terms(dedup),
            of_main(m, shown, paid),
        ),
        rule.suppression matches Some((_, by, _)) ==> then_settled(
            w,
            v,
            h.known,
            g.known,
            some_terms(by.terms),
            of_main(m, shown, paid),
        ),
        rule.consumes matches Some(per) ==> then_settled(
            w,
            v,
            h.known,
            g.known,
            some_terms(per),
            of_main(m, shown, paid),
        ),
{
    hide(settled);
    hide(events_alike);
    hide(module_asks);
    hide(of_main);
    hide(raised_near);
    let columns = of_main(m, shown, paid);
    assert forall|i: int| 0 <= i < h.known.len() implies all_settled(
        found_in(w, #[trigger] h.known[i]),
        found_in(v, g.known[i]),
        rule,
        columns,
    ) by {
        decided(m, found_in(w, h.known[i]), found_in(v, g.known[i]), rule, shown, paid);
    }
}

/// What the parts make of the alerts two runs find.
#[verifier::spinoff_prover]
proof fn raising_near(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    a: Seq<Table>,
    b: Seq<Table>,
    shown: Columns,
    paid: bool,
)
    requires
        m.alert == Some(rule),
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
        histories_near(m, h, g, of_main(m, shown, paid), module_asks(m, shown, paid)),
        lists_near(a, b, of_main(m, shown, paid)),
    ensures
        rans_near(
            m,
            raising(w, rule, h, a),
            raising(v, rule, g, b),
            of_main(m, shown, paid),
            module_asks(m, shown, paid),
        ),
{
    hide(events_alike);
    hide(settled);
    hide(then_settled);
    hide(tables_near);
    hide(module_asks);
    hide(of_main);
    hide(all_keyed);
    hide(deduplicated);
    hide(let_through);
    hide(capped);
    hide(guarded);
    hide(broken);
    hide(left_after);
    let (most, columns) = (module_asks(m, shown, paid), of_main(m, shown, paid));
    decided(m, w, v, rule, shown, paid);
    keys_were(m, w, v, rule, h, g, shown, paid);
    let (s, t) = (waiting(h), waiting(g));
    assert forall|i: int| 0 <= i < s.len() implies tables_near(#[trigger] s[i], t[i], columns) by {
        assert(h.waiting[i].at == g.waiting[i].at);
    }
    joined_near(s, t, a, b, columns);
    all_keyed_near(w, v, rule, s + a, t + b, columns);
    deduplicated_near(w, v, rule, h, g, a, b, columns);
    if let (Ok((open, a)), Ok((_, b))) = (
        deduplicated(w, rule, h, a),
        deduplicated(v, rule, g, b),
    ) {
        joined_near(s, t, a, b, columns);
        let_through_near(w, v, rule, h, g, s + a, t + b, columns);
        let (x, y) = (let_through(w, rule, h, s + a), let_through(v, rule, g, t + b));
        capped_are_near(w, v, rule, h, g, x, y, columns);
        guarded_near(m, w, v, rule, shown, paid);
        if let (Ok(x), Ok(y)) = (capped(w, rule, h, x), capped(v, rule, g, y)) {
            opened_near(w, v, rule, open, x.2, y.2, columns);
            after_near(m, w, v, rule, h, g, x, y, open, columns, most);
        }
    }
}

/// Lists that are near, one after the other.
proof fn joined_near(s: Seq<Table>, t: Seq<Table>, a: Seq<Table>, b: Seq<Table>, columns: Columns)
    requires
        lists_near(s, t, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(s + a, t + b, columns),
{
    hide(tables_near);
    assert forall|i: int| 0 <= i < (s + a).len() implies tables_near(
        #[trigger] (s + a)[i],
        (t + b)[i],
        columns,
    ) by {
        if i < s.len() {
            assert(tables_near(s[i], t[i], columns));
        } else {
            assert(tables_near(a[i - s.len()], b[i - s.len()], columns));
        }
    }
}

/// **One run adds the same.**
#[verifier::spinoff_prover]
proof fn ran_near(
    m: Module,
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    shown: Columns,
    paid: bool,
)
    requires
        m.alert == Some(rule),
        worlds_alike(m, w, v, module_asks(m, shown, paid)),
        histories_near(m, h, g, of_main(m, shown, paid), module_asks(m, shown, paid)),
    ensures
        rans_near(
            m,
            ran(w, rule, h),
            ran(v, rule, g),
            of_main(m, shown, paid),
            module_asks(m, shown, paid),
        ),
{
    hide(agree);
    hide(events_alike);
    hide(settled);
    hide(then_settled);
    hide(tables_near);
    hide(own_of);
    hide(some_terms);
    hide(module_asks);
    hide(of_main);
    hide(event_keys);
    hide(unconsumed);
    hide(rows_of);
    hide(is_active);
    hide(found);
    hide(raising);
    hide(in_turn);
    hide(led);
    hide(idle);
    let (most, columns) = (module_asks(m, shown, paid), of_main(m, shown, paid));
    keys_were(m, w, v, rule, h, g, shown, paid);
    if let Some(per) = rule.consumes {
        consumes_settled(m, w, v, per, shown, paid);
    }
    event_keys_near(m, w, v, rule, h.known, g.known, most);
    unconsumed_alike(m, w, v, rule, h.known, g.known, columns, most);
    let (w, v) = (unconsumed(w, rule, h.known), unconsumed(v, rule, g.known));
    decided(m, w, v, rule, shown, paid);
    plans_agree(m, w, v, shown, paid);
    rows_near(m, entry(), w.env, w.run, v.run, columns);
    if let (Ok(a), Ok(b)) = (rows_of(m, entry(), w.env, w.run), rows_of(m, entry(), v.env, v.run)) {
        if is_active(rule, w.run.now) {
            found_near(w, v, rule, a, b, columns);
            if let (Ok(a), Ok(b)) = (found(w, rule, a), found(v, rule, b)) {
                led_near(w, v, rule, a, b, columns);
                let (a, b) = (led(w, rule, a), led(v, rule, b));
                in_turn_near(w, v, rule, a, b, columns);
                raising_near(
                    m,
                    w,
                    v,
                    rule,
                    h,
                    g,
                    in_turn(w, rule, a),
                    in_turn(v, rule, b),
                    shown,
                    paid,
                );
            }
        } else {
            idle_near(m, w, v, rule, h, g, shown, paid);
        }
    }
}

/// So do all runs.
proof fn history_near(
    m: Module,
    rule: Rule,
    e: Env,
    a: Seq<Run>,
    b: Seq<Run>,
    n: nat,
    shown: Columns,
    paid: bool,
)
    requires
        m.alert == Some(rule),
        n <= a.len(),
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> runs_alike(m, #[trigger] a[i], b[i], module_asks(m, shown, paid)),
    ensures
        histories_near(
            m,
            history(m, rule, e, a, n),
            history(m, rule, e, b, n),
            of_main(m, shown, paid),
            module_asks(m, shown, paid),
        ),
    decreases n,
{
    hide(ran);
    hide(tables_near);
    hide(events_alike);
    hide(of_main);
    hide(module_asks);
    if n > 0 {
        history_near(m, rule, e, a, b, (n - 1) as nat, shown, paid);
        let (h, g) = (
            history(m, rule, e, a, (n - 1) as nat),
            history(m, rule, e, b, (n - 1) as nat),
        );
        assert(runs_alike(m, a[n - 1], b[n - 1], module_asks(m, shown, paid)));
        ran_near(m, world(m, e, a[n - 1]), world(m, e, b[n - 1]), rule, h, g, shown, paid);
    }
}

/// Whether two traces are one to a module: they have the same times, as many
/// events of the sources it reads, and those have the same in what is asked
/// of them.
pub open spec fn traces_alike(m: Module, t: Trace, u: Trace, most: Asks) -> bool {
    &&& t.times == u.times
    &&& events_alike(m, t.events, u.events, most)
}

/// The moments a schedule runs at are the same.
proof fn moments_same(m: Module, e: Env, s: crate::module::Schedule, t: Trace, u: Trace, most: Asks)
    requires
        traces_alike(m, t, u, most),
    ensures
        moments(m, e, s, t) == moments(m, e, s, u),
{
    hide(near);
    hide(is_read);
    if s.timing is Stream {
        let read = |v: Event| is_read(m, v.source);
        let early = |v: Event| t.times.len() > 0 && v.arrived <= t.times.last();
        let seen = |v: Event|
            t.times.len() > 0 && v.arrived <= t.times.last() && is_read(m, v.source);
        let of = |v: Event| Moment { now: v.arrived, from: v.arrived, started_by: Some(v.id) };
        let (x, y) = (read_of(m, t.events), read_of(m, u.events));
        kept_twice(t.events, read, early);
        kept_twice(u.events, read, early);
        kept_agree(t.events, |v: Event| read(v) && early(v), seen);
        kept_agree(u.events, |v: Event| read(v) && early(v), seen);
        assert forall|i: int| 0 <= i < x.len() implies early(#[trigger] x[i]) == early(y[i]) && of(
            x[i],
        ) == of(y[i]) by {
            assert(events_same(x[i], y[i], most));
        }
        kept_pairs(x, y, early, early, |a: Event, b: Event| of(a) == of(b));
        assert(t.events.filter(seen).map_values(of) =~= u.events.filter(seen).map_values(of));
    }
}

/// And so are the runs, but for the events that nothing reads.
proof fn runs_near(m: Module, t: Trace, u: Trace, e: Env, most: Asks)
    requires
        traces_alike(m, t, u, most),
    ensures
        runs(m, t, e).len() == runs(m, u, e).len(),
        forall|i: int|
            0 <= i < runs(m, t, e).len() ==> runs_alike(
                m,
                #[trigger] runs(m, t, e)[i],
                runs(m, u, e)[i],
                most,
            ),
{
    hide(near);
    hide(is_read);
    hide(moments);
    if let Some(rule) = m.alert {
        moments_same(m, e, rule.schedule, t, u, most);
    }
    assert forall|i: int| 0 <= i < runs(m, t, e).len() implies runs_alike(
        m,
        #[trigger] runs(m, t, e)[i],
        runs(m, u, e)[i],
        most,
    ) by {
        let now = runs(m, t, e)[i].now;
        let f = |v: Event| v.arrived <= now;
        let (x, y) = (read_of(m, t.events), read_of(m, u.events));
        assert forall|k: int| 0 <= k < x.len() implies f(#[trigger] x[k]) == f(y[k]) by {
            assert(events_same(x[k], y[k], most));
        }
        kept_alike(m, t.events, u.events, most, f, f);
    }
}

/// The alerts a rule raises, before they are shown.
pub open spec fn raises(m: Module, rule: Rule, t: Trace, e: Env) -> Seq<Raised> {
    let all = runs(m, t, e);
    history(m, rule, e, all, all.len()).raised
}

/// **Two traces that have the same in what decides, and in some columns,
/// raise the same alerts, with the same in those columns**, whatever else
/// they hold.
pub proof fn lemma_decides(
    m: Module,
    rule: Rule,
    t: Trace,
    u: Trace,
    e: Env,
    shown: Columns,
    paid: bool,
)
    requires
        m.alert == Some(rule),
        traces_alike(m, t, u, module_asks(m, shown, paid)),
    ensures
        raised_near(raises(m, rule, t, e), raises(m, rule, u, e), shown),
        forall|i: int|
            0 <= i < raises(m, rule, t, e).len() ==> runs_alike(
                m,
                (#[trigger] raises(m, rule, t, e)[i]).run,
                raises(m, rule, u, e)[i].run,
                module_asks(m, shown, paid),
            ),
        raised_near(raises(m, rule, t, e), raises(m, rule, u, e), of_main(m, shown, paid)),
{
    hide(near);
    hide(history);
    hide(runs);
    hide(events_alike);
    hide(module_asks);
    hide(own_of);
    let (a, b) = (runs(m, t, e), runs(m, u, e));
    let most = module_asks(m, shown, paid);
    let columns = of_main(m, shown, paid);
    runs_near(m, t, u, e, most);
    history_near(m, rule, e, a, b, a.len(), shown, paid);
    let (x, y) = (raises(m, rule, t, e), raises(m, rule, u, e));
    assert(shown.within(columns));
    assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i]).at == y[i].at && x[i].more
        == y[i].more && tables_near(x[i].rows, y[i].rows, shown) by {
        fewer_tables(x[i].rows, y[i].rows, columns, shown);
    }
}

/// Tables near in some columns are in fewer.
proof fn fewer_tables(a: Table, b: Table, columns: Columns, fewer: Columns)
    requires
        tables_near(a, b, columns),
        fewer.within(columns),
    ensures
        tables_near(a, b, fewer),
{
    hide(near);
    assert forall|i: int| 0 <= i < a.len() implies near((#[trigger] a[i]).row, b[i].row, fewer)
        && a[i].behind == b[i].behind by {
        lemma_fewer(a[i].row, b[i].row, columns, fewer);
    }
}

/// Every column by its name: all that a consumer sees of a row.
pub open spec fn each_column() -> Columns {
    Columns { names: ISet::full(), whole: false }
}

/// Rows that have the same in each are shown as one.
proof fn shown_same(a: Table, b: Table, columns: Columns)
    requires
        tables_near(a, b, columns),
        each_column().within(columns),
    ensures
        shown_rows(a) == shown_rows(b),
{
    hide(near);
    let show = |t: Tuple| shown(t);
    assert forall|i: int| 0 <= i < a.len() implies show(#[trigger] a[i]) == show(b[i]) by {
        let (s, t) = (a[i], b[i]);
        assert(near(s.row, t.row, columns));
        lemma_fewer(s.row, t.row, columns, each_column());
        assert forall|c: Text| #[trigger] value_at(s.row, c) == value_at(t.row, c) by {
            reveal(near);
            assert(each_column().names.contains(c));
        }
        assert(shown(s).row =~= shown(t).row);
    }
    assert(a.map_values(show) =~= b.map_values(show));
}

/// What a payload's term gives.
proof fn carried_near(w: World, v: World, x: Term, a: Table, b: Table, columns: Columns)
    requires
        settled(w, v, some_terms(seq![x]), columns),
        tables_near(a, b, columns),
    ensures
        carried(w, x, a) == carried(v, x, b),
{
    hide(near);
    hide(settled);
    assert(w.run.id == v.run.id) by {
        reveal(settled);
    }
    assert forall|i: nat, s: Record, t: Record| near(s, t, columns) implies #[trigger] carried_of(
        w,
        x,
        i,
        s,
    ) == #[trigger] carried_of(v, x, i, t) by {
        let at = alert_scope(w.run.id, 4, Seq::empty()).on(i, s);
        one_term_near(w, v, x, columns, at, s, t);
        assert(Scope { row: s, ..at } == at);
        assert(Scope { row: t, ..at } == alert_scope(v.run.id, 4, Seq::empty()).on(i, t));
    }
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] each_carried(w, x, a)[i]
            == each_carried(v, x, b)[i] by {
            assert(near(a[i].row, b[i].row, columns));
        }
    } else {
        assert(near(Seq::empty(), Seq::empty(), columns)) by {
            reveal(near);
        }
    }
    assert(each_carried(w, x, a) =~= each_carried(v, x, b));
}

/// **Two traces that agree on what a module reads have the same meaning.**
/// That is what M6 says of `reads`.
#[verifier::spinoff_prover]
pub proof fn lemma_reads(m: Module, t: Trace, u: Trace, e: Env)
    requires
        traces_alike(m, t, u, module_asks(m, each_column(), true)),
    ensures
        meaning(m, t, e) == meaning(m, u, e),
{
    hide(near);
    hide(history);
    hide(events_alike);
    hide(runs);
    hide(own_of);
    hide(module_asks_for);
    hide(shown_rows);
    hide(carried);
    hide(settled);
    let shown = each_column();
    let most = module_asks(m, shown, true);
    let columns = of_main(m, shown, true);
    runs_near(m, t, u, e, most);
    let (a, b) = (runs(m, t, e), runs(m, u, e));
    match m.alert {
        None => if a.len() > 0 {
            let (r, q) = (a[0], b[0]);
            assert(runs_alike(m, r, q, most));
            plans_agree(m, world(m, e, r), world(m, e, q), shown, true);
            rows_near(m, entry(), e, r, q, columns);
            if let (Ok(x), Ok(y)) = (rows_of(m, entry(), e, r), rows_of(m, entry(), e, q)) {
                shown_same(x, y, columns);
            }
        },
        Some(rule) => {
            lemma_decides(m, rule, t, u, e, shown, true);
            let (x, y) = (raises(m, rule, t, e), raises(m, rule, u, e));
            let show = |r: Raised| as_alert(m, rule, e, r);
            assert forall|i: int| 0 <= i < x.len() implies show(#[trigger] x[i]) == show(y[i]) by {
                let (r, q) = (x[i], y[i]);
                assert(runs_alike(m, r.run, q.run, most));
                shown_same(r.rows, q.rows, columns);
                let (w, v) = (world(m, e, r.run), world(m, e, q.run));
                decided(m, w, v, rule, shown, true);
                assert forall|k: int| 0 <= k < rule.payload.len() implies carried(
                    w,
                    (#[trigger] rule.payload[k]).1,
                    r.rows,
                ) == carried(v, rule.payload[k].1, q.rows) by {
                    one_settled(w, v, rule.payload, k, columns);
                    carried_near(w, v, rule.payload[k].1, r.rows, q.rows, columns);
                }
                assert(show(r).payload =~= show(q).payload);
            }
            assert(x.map_values(show) =~= y.map_values(show));
        },
    }
}

/// **Events of a source that a module doesn't read change nothing.**
pub proof fn lemma_unread(m: Module, t: Trace, e: Env)
    ensures
        meaning(m, t, e) == meaning(
            m,
            Trace { events: t.events.filter(|v: Event| is_read(m, v.source)), ..t },
            e,
        ),
{
    hide(is_read);
    let read = |v: Event| is_read(m, v.source);
    let u = Trace { events: t.events.filter(read), ..t };
    kept_twice(t.events, read, read);
    kept_agree(t.events, |v: Event| read(v) && read(v), read);
    lemma_reads(m, t, u, e);
}

} // verus!

//! Trial of the contracts of RFC 0052, section 10. A model, not shipped code: each contract is
//! stated once and proved on a small implementation, so it can be met and says something.
//! Texts are numbers here (a rule id, a tenant, a machine name in lower case).
//! Run: verus --crate-type=lib contracts.rs
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- 1. the gate of a machine

pub enum Undo { Command, Reset, Nothing, Missing }
pub struct Case {
    pub undo: Undo,
    pub reset_possible: bool,
    pub trusted_source: bool,
    pub from_pull_request: bool,
    pub host_key_matches: bool,
    /// The range's exclusion is in the applied record, for every rule and tenant that can take it.
    pub exclusion_deployed: bool,
    /// Every enabled rule on the machine's tenants can take it.
    pub all_can_take: bool,
    /// `real_alerts = "allow"` for every machine touched.
    pub alerts_allowed: bool,
}
pub open spec fn undoable(c: Case) -> bool {
    match c.undo { Undo::Missing => false, Undo::Reset => c.reset_possible, _ => true }
}
pub open spec fn admissible(c: Case) -> bool {
    &&& undoable(c) && c.trusted_source && !c.from_pull_request && c.host_key_matches
    &&& c.exclusion_deployed && (c.all_can_take || c.alerts_allowed)
}
#[derive(Clone, Copy)]
pub enum Event {
    Sent { unit: u64, procedure: u64, owes: bool },
    Cut { unit: u64, procedure: u64 },
    Cleaned { unit: u64, procedure: u64 },
    Reset,
}
pub struct Debt { pub unit: u64, pub procedure: u64, pub reset_only: bool }
pub open spec fn paid(d: Debt, unit: u64, procedure: u64) -> bool {
    d.unit == unit && d.procedure == procedure && !d.reset_only
}
pub open spec fn owed(log: Seq<Event>) -> Seq<Debt> decreases log.len() {
    if log.len() == 0 { Seq::empty() } else {
        let before = owed(log.drop_last());
        match log.last() {
            Event::Sent { unit, procedure, owes } =>
                if owes { before.push(Debt { unit, procedure, reset_only: false }) } else { before },
            Event::Cut { unit, procedure } => before.push(Debt { unit, procedure, reset_only: true }),
            Event::Cleaned { unit, procedure } => before.filter(|d: Debt| !paid(d, unit, procedure)),
            Event::Reset => Seq::empty(),
        }
    }
}
/// This machine owes nothing to another unit, and nothing that only a reset pays.
pub open spec fn clean_for(log: Seq<Event>, unit: u64) -> bool {
    forall|i: int| 0 <= i < owed(log).len() ==> (#[trigger] owed(log)[i]).unit == unit && !owed(log)[i].reset_only
}
/// A command of `setup` or of a step. `logs` are the histories of every machine that the procedure touches.
pub open spec fn may_attack(c: Case, logs: Seq<Seq<Event>>, unit: u64) -> bool {
    admissible(c) && forall|m: int| 0 <= m < logs.len() ==> clean_for(#[trigger] logs[m], unit)
}
/// A cleanup: only for what this machine owes, with the host key checked.
pub open spec fn may_clean(host_key_matches: bool, log: Seq<Event>, unit: u64, procedure: u64) -> bool {
    host_key_matches && exists|i: int| 0 <= i < owed(log).len()
        && (#[trigger] owed(log)[i]).unit == unit && owed(log)[i].procedure == procedure
}
/// Only `attack` and `clean` below make one: the field is private to this module.
pub struct Attack { made: () }
pub struct Cleanup { made: () }

pub struct Machine { pub debts: Vec<Debt>, pub log: Ghost<Seq<Event>> }
impl Machine {
    pub open spec fn wf(&self) -> bool { self.debts@ == owed(self.log@) }
    pub fn record(&mut self, e: Event)
        requires old(self).wf(),
        ensures final(self).wf(), final(self).log@ == old(self).log@.push(e),
    {
        let ghost before = self.log@;
        proof { assert(before.push(e).drop_last() =~= before); }
        match e {
            Event::Sent { unit, procedure, owes } => {
                if owes { self.debts.push(Debt { unit, procedure, reset_only: false }); }
            }
            Event::Cut { unit, procedure } => { self.debts.push(Debt { unit, procedure, reset_only: true });
            }
            Event::Cleaned { unit, procedure } => {
                let ghost all = self.debts@;
                let ghost keep = |d: Debt| !paid(d, unit, procedure);
                let mut kept: Vec<Debt> = Vec::new();
                let mut i = 0;
                while i < self.debts.len()
                    invariant
                        i <= self.debts.len(), self.debts@ == all,
                        keep == (|d: Debt| !paid(d, unit, procedure)),
                        kept@ == all.take(i as int).filter(keep),
                    decreases self.debts.len() - i,
                {
                    proof {
                        reveal(Seq::filter);
                        assert(all.take(i + 1).drop_last() =~= all.take(i as int));
                    }
                    let d = &self.debts[i];
                    if d.unit != unit || d.procedure != procedure || d.reset_only {
                        kept.push(Debt { unit: d.unit, procedure: d.procedure, reset_only: d.reset_only });
                    }
                    i += 1;
                }
                proof {
                    reveal(Seq::filter);
                    assert(all.take(all.len() as int) =~= all);
                }
                self.debts = kept;
            }
            Event::Reset => { self.debts = Vec::new(); }
        }
        self.log = Ghost(before.push(e));
        proof { assert(self.debts@ =~= owed(self.log@)); }
    }
    pub fn clean(&self, key: bool, unit: u64, procedure: u64) -> (r: Option<Cleanup>)
        requires self.wf(),
        ensures r is Some <==> may_clean(key, self.log@, unit, procedure),
    {
        if !key { return None; }
        let mut i = 0;
        while i < self.debts.len()
            invariant i <= self.debts.len(), self.wf(), key,
                forall|j: int| 0 <= j < i ==> !((#[trigger] self.debts@[j]).unit == unit && self.debts@[j].procedure == procedure),
            decreases self.debts.len() - i,
        {
            if self.debts[i].unit == unit && self.debts[i].procedure == procedure {
                assert(owed(self.log@)[i as int].unit == unit);
                return Some(Cleanup { made: () });
            }
            i += 1;
        }
        None
    }
}
pub open spec fn logs_of(ms: Seq<Machine>) -> Seq<Seq<Event>> { ms.map_values(|m: Machine| m.log@) }
pub fn attack(c: &Case, ms: &Vec<Machine>, unit: u64) -> (r: Option<Attack>)
    requires forall|m: int| 0 <= m < ms.len() ==> (#[trigger] ms@[m]).wf(),
    ensures r is Some <==> may_attack(*c, logs_of(ms@), unit),
{
    let undo = match c.undo { Undo::Missing => false, Undo::Reset => c.reset_possible, _ => true };
    if !(undo && c.trusted_source && !c.from_pull_request && c.host_key_matches && c.exclusion_deployed && (c.all_can_take || c.alerts_allowed)) { return None; }
    let ghost logs = logs_of(ms@);
    let mut m = 0;
    while m < ms.len()
        invariant m <= ms.len(), admissible(*c), logs == logs_of(ms@),
            forall|k: int| 0 <= k < ms.len() ==> (#[trigger] ms@[k]).wf(),
            forall|k: int| 0 <= k < m ==> clean_for(#[trigger] logs[k], unit),
        decreases ms.len() - m,
    {
        let mut i = 0;
        assert(ms@[m as int].wf());
        assert(logs[m as int] == ms@[m as int].log@);
        while i < ms[m].debts.len()
            invariant m < ms.len(), i <= ms@[m as int].debts.len(), logs == logs_of(ms@), ms@[m as int].debts@ == owed(logs[m as int]),
                forall|j: int| 0 <= j < i ==> (#[trigger] owed(logs[m as int])[j]).unit == unit && !owed(logs[m as int])[j].reset_only,
            decreases ms@[m as int].debts.len() - i,
        {
            if ms[m].debts[i].unit != unit || ms[m].debts[i].reset_only {
                assert(!clean_for(logs[m as int], unit)) by { let q = owed(logs[m as int])[i as int]; assert(q.unit != unit || q.reset_only); }
                return None;
            }
            i += 1;
        }
        m += 1;
    }
    Some(Attack { made: () })
}

/// Every history of one machine that the runner can write.
pub open spec fn legal(cases: spec_fn(u64) -> Case, log: Seq<Event>) -> bool
    decreases log.len(),
{
    log.len() == 0 || (legal(cases, log.drop_last()) && match log.last() {
        Event::Sent { unit, procedure, .. } => admissible(cases(procedure)) && clean_for(log.drop_last(), unit),
        _ => true,
    })
}
/// In any history, however long: no command without a way back, none from a pull request, and none
/// on a machine that still owes another unit's cleanup or a reset.
pub proof fn no_way_back_no_run(cases: spec_fn(u64) -> Case, log: Seq<Event>, i: int)
    requires legal(cases, log), 0 <= i < log.len(),
    ensures log[i] matches Event::Sent { unit, procedure, .. } ==>
        undoable(cases(procedure)) && !cases(procedure).from_pull_request && clean_for(log.take(i), unit),
    decreases log.len(),
{
    if i < log.len() - 1 {
        no_way_back_no_run(cases, log.drop_last(), i);
        assert(log.drop_last().take(i) =~= log.take(i));
    } else { assert(log.drop_last() =~= log.take(i)); }
}
/// A command that may still run is paid by a reset and by nothing else.
pub proof fn cut_needs_reset(log: Seq<Event>, u: u64, p: u64, v: u64, q: u64)
    ensures !clean_for(log.push(Event::Cut { unit: u, procedure: p }).push(Event::Cleaned { unit: v, procedure: q }), u),
{
    let a = log.push(Event::Cut { unit: u, procedure: p }); let e = Event::Cleaned { unit: v, procedure: q }; let b = a.push(e);
    assert(a.drop_last() =~= log); assert(b.drop_last() =~= a);
    let keep = |d: Debt| !paid(d, v, q); let d = Debt { unit: u, procedure: p, reset_only: true };
    let o = owed(log).push(d);
    assert(owed(a) == o); assert(owed(b) == o.filter(keep));
    reveal(Seq::filter);
    assert(o.drop_last() =~= owed(log)); assert(o.last() == d); assert(keep(d));
    let f = o.filter(keep);
    assert(f == owed(log).filter(keep).push(d));
    assert(f[f.len() - 1].reset_only);
}

// ---------------------------------------------------------------- 2. the range's exceptions

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Kind { Host, Ip, Account }

pub struct Seen { pub kind: Kind, pub text: u64 }
pub struct TestMachine { pub slug: u64, pub tenants: Vec<u64>, pub seen: Vec<Seen> }
pub struct Entry { pub slug: u64, pub kind: Kind, pub tenants: Vec<u64>, pub is: Vec<u64> }

pub open spec fn has(s: Seq<u64>, x: u64) -> bool { exists|i: int| 0 <= i < s.len() && s[i] == x }

pub open spec fn sees(s: Seq<Seen>, k: Kind, x: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).kind == k && s[i].text == x
}

pub open spec fn in_range(ms: Seq<TestMachine>, t: u64, k: Kind, x: u64) -> bool {
    exists|m: int| 0 <= m < ms.len() && has((#[trigger] ms[m]).tenants@, t) && sees(ms[m].seen@, k, x)
}

pub open spec fn excepted(es: Seq<Entry>, t: u64, k: Kind, x: u64) -> bool {
    exists|e: int| 0 <= e < es.len() && (#[trigger] es[e]).kind == k && has(es[e].tenants@, t) && has(es[e].is@, x)
}

pub open spec fn slugs_differ(ms: Seq<TestMachine>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ms.len() ==> (#[trigger] ms[i]).slug != (#[trigger] ms[j]).slug
}

pub open spec fn names_differ(es: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < es.len() ==>
        (#[trigger] es[i]).slug != (#[trigger] es[j]).slug || es[i].kind != es[j].kind
}

fn copy(v: &Vec<u64>) -> (r: Vec<u64>)
    ensures r@ == v@,
{
    let mut r: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant i <= v.len(), r@ == v@.take(i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
        assert(r@ =~= v@.take(i as int));
    }
    assert(v@.take(v.len() as int) =~= v@);
    r
}

fn of_kind(seen: &Vec<Seen>, k: Kind) -> (r: Vec<u64>)
    ensures forall|x: u64| has(r@, x) <==> sees(seen@, k, x),
{
    let mut r: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < seen.len()
        invariant
            i <= seen.len(),
            forall|x: u64| has(r@, x) <==> sees(seen@.take(i as int), k, x),
        decreases seen.len() - i,
    {
        let ghost old_r = r@;
        let ghost a = seen@.take(i as int);
        let ghost b = seen@.take(i + 1);
        let hit = seen[i].kind == k;
        if hit { r.push(seen[i].text); }
        proof {
            assert forall|x: u64| has(r@, x) <==> sees(b, k, x) by {
                if has(r@, x) {
                    let j = choose|j: int| 0 <= j < r@.len() && r@[j] == x;
                    if j < old_r.len() {
                        assert(old_r[j] == x); assert(has(old_r, x));
                        let q = choose|q: int| 0 <= q < a.len() && (#[trigger] a[q]).kind == k && a[q].text == x;
                        assert(b[q] == a[q]);
                    } else { assert(b[i as int].kind == k); }
                }
                if sees(b, k, x) {
                    let q = choose|q: int| 0 <= q < b.len() && (#[trigger] b[q]).kind == k && b[q].text == x;
                    if q < i {
                        assert(a[q] == b[q]); assert(has(old_r, x));
                        let j = choose|j: int| 0 <= j < old_r.len() && old_r[j] == x;
                        assert(r@[j] == x);
                    } else { assert(r@[old_r.len() as int] == x); }
                }
            }
        }
        i += 1;
    }
    assert(seen@.take(seen.len() as int) =~= seen@);
    r
}

/// The generated file: exactly the range, on exactly its tenants, or a refusal.
pub fn exceptions(ms: &Vec<TestMachine>) -> (r: Option<Vec<Entry>>)
    ensures
        r is Some <==> slugs_differ(ms@),
        r matches Some(es) ==> names_differ(es@) && filled(es@) && forall|t: u64, k: Kind, x: u64|
            excepted(es@, t, k, x) <==> in_range(ms@, t, k, x),
{
    let mut i = 0;
    while i < ms.len()
        invariant
            i <= ms.len(),
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] ms@[a]).slug != (#[trigger] ms@[b]).slug,
        decreases ms.len() - i,
    {
        let mut j = 0;
        while j < i
            invariant
                j <= i < ms.len(),
                forall|a: int| 0 <= a < j ==> (#[trigger] ms@[a]).slug != ms@[i as int].slug,
            decreases i - j,
        {
            if ms[j].slug == ms[i].slug { return None; }
            j += 1;
        }
        i += 1;
    }
    let mut es: Vec<Entry> = Vec::new();
    let mut m = 0;
    while m < ms.len()
        invariant
            m <= ms.len(), slugs_differ(ms@), names_differ(es@), filled(es@),
            forall|e: int| 0 <= e < es.len() ==> exists|q: int| 0 <= q < m && (#[trigger] es@[e]).slug == (#[trigger] ms@[q]).slug,
            forall|t: u64, k: Kind, x: u64| excepted(es@, t, k, x) <==> in_range(ms@.take(m as int), t, k, x),
        decreases ms.len() - m,
    {
        let ghost a = ms@.take(m as int);
        let ghost b = ms@.take(m + 1);
        let ghost es0 = es@;
        proof { assert forall|e: int| 0 <= e < es.len() implies (#[trigger] es@[e]).slug != ms@[m as int].slug by {
            let q = choose|q: int| 0 <= q < m && es@[e].slug == (#[trigger] ms@[q]).slug; assert(ms@[q].slug != ms@[m as int].slug); } }
        add(&mut es, &ms[m], Kind::Host);
        add(&mut es, &ms[m], Kind::Ip);
        add(&mut es, &ms[m], Kind::Account);
        proof {
            assert forall|t: u64, k: Kind, x: u64| excepted(es@, t, k, x) <==> in_range(b, t, k, x) by {
                assert(excepted(es@, t, k, x) <==> excepted(es0, t, k, x) || (has(ms@[m as int].tenants@, t) && sees(ms@[m as int].seen@, k, x)));
                if in_range(a, t, k, x) { let q = choose|q: int| 0 <= q < a.len() && has((#[trigger] a[q]).tenants@, t) && sees(a[q].seen@, k, x); assert(b[q] == a[q]); }
                if in_range(b, t, k, x) { let q = choose|q: int| 0 <= q < b.len() && has((#[trigger] b[q]).tenants@, t) && sees(b[q].seen@, k, x); if q < m { assert(a[q] == b[q]); } }
                assert(b[m as int] == ms@[m as int]);
            }
            assert forall|e: int| 0 <= e < es.len() implies exists|q: int| 0 <= q < m + 1 && (#[trigger] es@[e]).slug == (#[trigger] ms@[q]).slug by {
                if es@[e].slug != ms@[m as int].slug { assert(e < es0.len() && es@[e] == es0[e]); }
            }
        }
        m += 1;
    }
    assert(ms@.take(ms.len() as int) =~= ms@);
    Some(es)
}
/// No entry says "every tenant" or "every value" by leaving its list empty.
pub open spec fn filled(es: Seq<Entry>) -> bool {
    forall|e: int| 0 <= e < es.len() ==> (#[trigger] es[e]).tenants.len() > 0 && es[e].is.len() > 0
}
fn add(es: &mut Vec<Entry>, m: &TestMachine, k: Kind)
    requires names_differ(old(es)@), filled(old(es)@),
        forall|e: int| 0 <= e < old(es).len() ==> (#[trigger] old(es)@[e]).slug != m.slug || old(es)@[e].kind != k,
    ensures names_differ(final(es)@), filled(final(es)@), old(es).len() <= final(es).len(),
        forall|e: int| 0 <= e < old(es).len() ==> #[trigger] final(es)@[e] == old(es)@[e],
        forall|e: int| old(es).len() <= e < final(es).len() ==> (#[trigger] final(es)@[e]).slug == m.slug && final(es)@[e].kind == k,
        forall|t: u64, q: Kind, x: u64| #[trigger] excepted(final(es)@, t, q, x) <==> excepted(old(es)@, t, q, x) || (q == k && has(m.tenants@, t) && sees(m.seen@, k, x)),
{
    let ghost o = es@;
    let is = of_kind(&m.seen, k);
    if is.len() > 0 && m.tenants.len() > 0 {
        es.push(Entry { slug: m.slug, kind: k, tenants: copy(&m.tenants), is });
        proof {
            let n = o.len() as int;
            assert forall|t: u64, q: Kind, x: u64| #[trigger] excepted(es@, t, q, x) <==> excepted(o, t, q, x) || (q == k && has(m.tenants@, t) && sees(m.seen@, k, x)) by {
                if excepted(o, t, q, x) { let e = choose|e: int| 0 <= e < o.len() && (#[trigger] o[e]).kind == q && has(o[e].tenants@, t) && has(o[e].is@, x); assert(es@[e] == o[e]); }
                if excepted(es@, t, q, x) { let e = choose|e: int| 0 <= e < es@.len() && (#[trigger] es@[e]).kind == q && has(es@[e].tenants@, t) && has(es@[e].is@, x); if e < n { assert(es@[e] == o[e]); } }
                assert(es@[n].kind == k);
            }
        }
    } else {
        proof { assert forall|t: u64, x: u64| !(has(m.tenants@, t) && sees(m.seen@, k, x)) by { if sees(m.seen@, k, x) { assert(has(is@, x)); } } }
    }
}

// ---------------------------------------------------------------- 3. the result

/// Matches of one window that belong to the attack's minutes.
#[derive(Clone, Copy)]
pub struct Count { pub by_run_id: u64, pub by_machine: u64, pub untied: u64 }

pub struct Window {
    /// Every page of every answer for this window was read, the one behind `then` too.
    pub complete: bool,
    pub now: Count,
    /// The same query over the logs that had arrived when the live rule ran. `None`: no arrival time.
    pub then: Option<Count>,
    /// No other attack that this rule could join with this one lies in the window.
    pub alone: bool,
}
/// The same windows, without the workspace's other exclusions.
pub struct Bare { pub complete: bool, pub found: Count, pub alone: bool, pub quiet: Option<bool> }

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Logs { Arrived, NoneArrived, Unknown }
/// `NotSent`: every dataset that the procedure needs is silent.
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Run { Done, Failed, NotSent }

pub struct Facts {
    pub run: Run,
    pub logs: Logs,
    /// A trace that should have arrived did not, though the machine's other events did.
    pub trace_missing: bool,
    /// Whether the rule matched the machine in the quiet run. `None`: nothing can be said.
    pub quiet: Option<bool>,
    pub windows: Vec<Window>,
    pub bare: Bare,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Verdict { Caught, TooLate, Excluded, NotProven, Unclear, Missed, TraceNotSeen, NoLogs, DidNotRun, CannotCheck }

pub open spec fn proven(c: Count, alone: bool, quiet: Option<bool>) -> bool {
    c.by_run_id > 0 || (c.by_machine > 0 && alone && quiet == Some(false))
}
pub open spec fn any_match(c: Count) -> bool { c.by_run_id > 0 || c.by_machine > 0 || c.untied > 0 }
pub open spec fn alerted(w: Window, quiet: Option<bool>) -> bool {
    proven(w.now, w.alone, quiet) && (w.then matches Some(c) ==> proven(c, w.alone, quiet))
}
/// Some window has the property.
pub open spec fn some(f: Facts, p: spec_fn(Window) -> bool) -> bool { exists|i: int| 0 <= i < f.windows.len() && p(#[trigger] f.windows@[i]) }
pub open spec fn all(f: Facts, p: spec_fn(Window) -> bool) -> bool { forall|i: int| 0 <= i < f.windows.len() ==> p(#[trigger] f.windows@[i]) }

/// The first line that holds is the result.
pub open spec fn result(f: Facts) -> Verdict {
    if f.run == Run::Failed { Verdict::DidNotRun }
    else if f.run == Run::NotSent { Verdict::NoLogs }
    else if some(f, |w: Window| alerted(w, f.quiet)) { Verdict::Caught }
    else if f.logs == Logs::NoneArrived && !any_match(f.bare.found) && !some(f, |w: Window| any_match(w.now)) { Verdict::NoLogs }
    else if f.windows.len() == 0 || some(f, |w: Window| !w.complete) { Verdict::CannotCheck }
    else if some(f, |w: Window| proven(w.now, w.alone, f.quiet)) { Verdict::TooLate }
    else if some(f, |w: Window| w.now.by_machine > 0) { Verdict::NotProven }
    else if some(f, |w: Window| w.now.untied > 0) { Verdict::Unclear }
    else if !f.bare.complete { Verdict::CannotCheck }
    else if proven(f.bare.found, f.bare.alone, f.bare.quiet) { Verdict::Excluded }
    else if f.bare.found.by_machine > 0 { Verdict::NotProven }
    else if f.bare.found.untied > 0 { Verdict::Unclear }
    else if f.logs == Logs::Unknown { Verdict::CannotCheck }
    else if f.trace_missing { Verdict::TraceNotSeen }
    else { Verdict::Missed }
}

fn proves(c: &Count, alone: bool, quiet: Option<bool>) -> (r: bool) ensures r == proven(*c, alone, quiet) {
    c.by_run_id > 0 || (c.by_machine > 0 && alone && match quiet { Some(q) => !q, None => false })
}
fn matched(c: &Count) -> (r: bool) ensures r == any_match(*c) { c.by_run_id > 0 || c.by_machine > 0 || c.untied > 0 }

pub fn verdict(f: &Facts) -> (v: Verdict)
    ensures v == result(*f),
{
    match f.run { Run::Failed => return Verdict::DidNotRun, Run::NotSent => return Verdict::NoLogs, Run::Done => {} }
    let (mut caught, mut seen, mut partial, mut tied, mut machine, mut untied) = (false, false, false, false, false, false);
    let mut i = 0;
    while i < f.windows.len()
        invariant i <= f.windows.len(),
            caught <==> exists|k: int| 0 <= k < i && alerted(#[trigger] f.windows@[k], f.quiet),
            seen <==> exists|k: int| 0 <= k < i && any_match((#[trigger] f.windows@[k]).now),
            partial <==> exists|k: int| 0 <= k < i && !(#[trigger] f.windows@[k]).complete,
            tied <==> exists|k: int| 0 <= k < i && proven((#[trigger] f.windows@[k]).now, f.windows@[k].alone, f.quiet),
            machine <==> exists|k: int| 0 <= k < i && (#[trigger] f.windows@[k]).now.by_machine > 0,
            untied <==> exists|k: int| 0 <= k < i && (#[trigger] f.windows@[k]).now.untied > 0,
        decreases f.windows.len() - i,
    {
        let w = &f.windows[i];
        let p = proves(&w.now, w.alone, f.quiet);
        let intime = match &w.then { None => true, Some(c) => proves(c, w.alone, f.quiet) };
        assert(*w == f.windows@[i as int]);
        if p && intime { caught = true; }
        if p { tied = true; }
        if matched(&w.now) { seen = true; }
        if !w.complete { partial = true; }
        if w.now.by_machine > 0 { machine = true; }
        if w.now.untied > 0 { untied = true; }
        i += 1;
    }
    let bare = matched(&f.bare.found);
    proof {
        assert(caught == some(*f, |w: Window| alerted(w, f.quiet)));
        assert(seen == some(*f, |w: Window| any_match(w.now)));
        assert(partial == some(*f, |w: Window| !w.complete));
        assert(tied == some(*f, |w: Window| proven(w.now, w.alone, f.quiet)));
        assert(machine == some(*f, |w: Window| w.now.by_machine > 0));
        assert(untied == some(*f, |w: Window| w.now.untied > 0));
    }
    if caught { return Verdict::Caught; }
    if f.logs == Logs::NoneArrived && !bare && !seen { return Verdict::NoLogs; }
    if f.windows.len() == 0 || partial { return Verdict::CannotCheck; }
    if tied { return Verdict::TooLate; }
    if machine { return Verdict::NotProven; }
    if untied { return Verdict::Unclear; }
    if !f.bare.complete { return Verdict::CannotCheck; }
    if proves(&f.bare.found, f.bare.alone, f.bare.quiet) { return Verdict::Excluded; }
    if f.bare.found.by_machine > 0 { return Verdict::NotProven; }
    if f.bare.found.untied > 0 { return Verdict::Unclear; }
    if f.logs == Logs::Unknown { return Verdict::CannotCheck; }
    if f.trace_missing { Verdict::TraceNotSeen } else { Verdict::Missed }
}

/// What a reader may rely on.
pub proof fn promises(f: Facts)
    ensures
        // "Missed" is said exactly when everything was checked and nothing matched.
        result(f) == Verdict::Missed <==> f.run == Run::Done && f.logs == Logs::Arrived && !f.trace_missing && f.windows.len() > 0
            && all(f, |w: Window| w.complete && !any_match(w.now)) && f.bare.complete && !any_match(f.bare.found),
        result(f) == Verdict::Caught <==> f.run == Run::Done && some(f, |w: Window| alerted(w, f.quiet)),
        // Every failure rests on complete answers.
        result(f) == Verdict::TooLate || result(f) == Verdict::Excluded || result(f) == Verdict::TraceNotSeen
            || result(f) == Verdict::Missed ==> f.windows.len() > 0 && all(f, |w: Window| w.complete),
        // Too late: a proven match, whose logs are known to have come after the live rule looked.
        result(f) == Verdict::TooLate ==> some(f, |w: Window| proven(w.now, w.alone, f.quiet) && w.then is Some && !proven(w.then->0, w.alone, f.quiet)),
        result(f) == Verdict::Excluded ==> all(f, |w: Window| !any_match(w.now)) && proven(f.bare.found, f.bare.alone, f.bare.quiet),
        result(f) == Verdict::NoLogs ==> f.run == Run::NotSent || f.logs == Logs::NoneArrived,
        result(f) == Verdict::TraceNotSeen ==> f.logs == Logs::Arrived && f.trace_missing && all(f, |w: Window| !any_match(w.now)),
{
    let q = |w: Window| proven(w.now, w.alone, f.quiet);
    if some(f, q) && !some(f, |w: Window| alerted(w, f.quiet)) {
        let i = choose|i: int| 0 <= i < f.windows.len() && q(#[trigger] f.windows@[i]);
        let w = f.windows@[i];
        assert(!(|w: Window| alerted(w, f.quiet))(w));
        assert((|w: Window| proven(w.now, w.alone, f.quiet) && w.then is Some && !proven(w.then->0, w.alone, f.quiet))(w));
    }
    let (m, u, c, s) = (|w: Window| w.now.by_machine > 0, |w: Window| w.now.untied > 0, |w: Window| !w.complete, |w: Window| any_match(w.now));
    if f.run == Run::Done {
        assert forall|i: int| 0 <= i < f.windows.len() implies (
            (!some(f, q) && !some(f, m) && !some(f, u) ==> !any_match((#[trigger] f.windows@[i]).now)) && (!some(f, c) ==> f.windows@[i].complete)
            && (!some(f, s) ==> !any_match(f.windows@[i].now)) && (!any_match(f.windows@[i].now) ==> !alerted(f.windows@[i], f.quiet))) by {
            let w = f.windows@[i];
            assert(q(w) == proven(w.now, w.alone, f.quiet)); assert(m(w) == (w.now.by_machine > 0)); assert(u(w) == (w.now.untied > 0)); assert(c(w) == !w.complete); assert(s(w) == any_match(w.now));
        }
    }
}


/// `known`: the platform or kind of rule has no query check, or the rule looks back further than `every`.
#[derive(Clone, Copy)]
pub struct Said { pub result: Verdict, pub known: bool }
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Class { Good, Failure, Gap, Note }
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Outcome { Passed, Failed, Incomplete }

pub open spec fn class(s: Said) -> Class {
    match s.result {
        Verdict::Caught => Class::Good,
        Verdict::Missed | Verdict::Excluded | Verdict::TooLate | Verdict::TraceNotSeen => Class::Failure,
        Verdict::CannotCheck | Verdict::NotProven => if s.known { Class::Note } else { Class::Gap },
        Verdict::NoLogs | Verdict::Unclear | Verdict::DidNotRun => Class::Gap,
    }
}
fn classify(s: &Said) -> (c: Class) ensures c == class(*s) {
    match s.result {
        Verdict::Caught => Class::Good,
        Verdict::Missed | Verdict::Excluded | Verdict::TooLate | Verdict::TraceNotSeen => Class::Failure,
        Verdict::CannotCheck | Verdict::NotProven => if s.known { Class::Note } else { Class::Gap },
        Verdict::NoLogs | Verdict::Unclear | Verdict::DidNotRun => Class::Gap,
    }
}
pub open spec fn holds(r: Seq<Said>, c: Class) -> bool { exists|i: int| 0 <= i < r.len() && class(#[trigger] r[i]) == c }

pub fn outcome(r: &Vec<Said>, overdue: bool) -> (o: Outcome)
    ensures
        o == Outcome::Failed <==> holds(r@, Class::Failure),
        o == Outcome::Passed <==> !holds(r@, Class::Failure) && !holds(r@, Class::Gap) && !overdue,
{
    let (mut f, mut g) = (false, false);
    let mut i = 0;
    while i < r.len()
        invariant i <= r.len(), f <==> exists|j: int| 0 <= j < i && class(#[trigger] r@[j]) == Class::Failure,
            g <==> exists|j: int| 0 <= j < i && class(#[trigger] r@[j]) == Class::Gap,
        decreases r.len() - i,
    {
        let c = classify(&r[i]);
        if c == Class::Failure { f = true; }
        if c == Class::Gap { g = true; }
        i += 1;
    }
    if f { Outcome::Failed } else if g || overdue { Outcome::Incomplete } else { Outcome::Passed }
}

// ---------------------------------------------------------------- 4. the night's plan

pub struct Claim {
    pub rule: u64,
    /// How long two attacks that this rule claims stay apart (section 4).
    pub gap: u32,
    /// The rule groups by something other than the machine, so other machines count too.
    pub wide: bool,
}

/// The machines that a unit takes together: the main machine and every other one that it touches.
pub struct Place {
    pub machines: Vec<u64>,
    /// Seconds after the first attack may start: until then a rule that claims this unit still sees an earlier night's attack.
    pub from: u32,
}

/// A due unit. The list is in the policy's order.
pub struct Due {
    pub places: Vec<Place>,
    pub cost: u32,
    pub claims: Vec<Claim>,
}

pub struct Slot { pub due: usize, pub place: usize, pub start: u64 }

pub open spec fn end(d: Seq<Due>, s: Slot) -> int { s.start + d[s.due as int].cost }

pub open spec fn exists_at(d: Seq<Due>, s: Slot) -> bool { s.due < d.len() && s.place < d[s.due as int].places.len() }

pub open spec fn machines(d: Seq<Due>, s: Slot) -> Seq<u64> { d[s.due as int].places[s.place as int].machines@ }

pub open spec fn share(x: Seq<u64>, y: Seq<u64>) -> bool {
    exists|i: int, j: int| 0 <= i < x.len() && 0 <= j < y.len() && #[trigger] x[i] == #[trigger] y[j]
}

/// `b` starts once `a` has ended, and once no rule that claims both can join them.
pub open spec fn before(d: Seq<Due>, a: Slot, b: Slot) -> bool {
    let near = share(machines(d, a), machines(d, b));
    &&& near ==> b.start >= end(d, a)
    &&& forall|x: int, y: int|
        0 <= x < d[a.due as int].claims.len() && 0 <= y < d[b.due as int].claims.len()
        && (#[trigger] d[a.due as int].claims[x]).rule == (#[trigger] d[b.due as int].claims[y]).rule
        && (near || d[a.due as int].claims[x].wide)
        ==> b.start >= end(d, a) + d[a.due as int].claims[x].gap
}

pub open spec fn apart(d: Seq<Due>, a: Slot, b: Slot) -> bool { before(d, a, b) || before(d, b, a) }

pub open spec fn ready(d: Seq<Due>, b: Slot) -> bool { b.start >= d[b.due as int].places[b.place as int].from }

pub open spec fn free(d: Seq<Due>, slots: Seq<Slot>, k: int, b: Slot) -> bool {
    ready(d, b) && forall|s: int| 0 <= s < k ==> apart(d, #[trigger] slots[s], b)
}

pub open spec fn planned(slots: Seq<Slot>, i: int) -> bool { exists|s: int| 0 <= s < slots.len() && (#[trigger] slots[s]).due == i }
pub open spec fn listed(left: Seq<usize>, i: int) -> bool { exists|s: int| 0 <= s < left.len() && #[trigger] left[s] == i }

/// With only the `k` slots of units that rank before `i`, it fits nowhere: on no place, at no time in the budget.
pub open spec fn full(d: Seq<Due>, slots: Seq<Slot>, budget: u64, i: int, k: int) -> bool {
    &&& forall|s: int| 0 <= s < k ==> (#[trigger] slots[s]).due < i
    &&& forall|p: usize, t: u64| p < d[i].places.len() && t + d[i].cost <= budget
        ==> !#[trigger] free(d, slots, k, Slot { due: i as usize, place: p, start: t })
}

pub open spec fn no_room(d: Seq<Due>, slots: Seq<Slot>, budget: u64, i: int) -> bool {
    exists|k: int| 0 <= k <= slots.len() && #[trigger] full(d, slots, budget, i, k)
}

pub open spec fn sound(d: Seq<Due>, slots: Seq<Slot>, budget: u64) -> bool {
    &&& forall|s: int| 0 <= s < slots.len() ==> exists_at(d, #[trigger] slots[s]) && ready(d, slots[s]) && end(d, slots[s]) <= budget
    &&& forall|a: int, b: int| 0 <= a < b < slots.len() ==>
        (#[trigger] slots[a]).due < (#[trigger] slots[b]).due && apart(d, slots[a], slots[b])
}

/// No place would have let slot `s` start sooner, with the slots before it as they are.
pub open spec fn earliest(d: Seq<Due>, slots: Seq<Slot>, s: int) -> bool {
    forall|p: usize, t: u64| p < d[slots[s].due as int].places.len() && t < slots[s].start
        ==> !#[trigger] free(d, slots, s, Slot { due: slots[s].due, place: p, start: t })
}

fn meet(x: &Vec<u64>, y: &Vec<u64>) -> (r: bool)
    ensures r == share(x@, y@),
{
    let mut i = 0;
    while i < x.len()
        invariant i <= x.len(), forall|p: int, q: int| 0 <= p < i && 0 <= q < y.len() ==> #[trigger] x@[p] != #[trigger] y@[q],
        decreases x.len() - i,
    {
        let mut j = 0;
        while j < y.len()
            invariant i < x.len(), j <= y.len(), forall|q: int| 0 <= q < j ==> x@[i as int] != #[trigger] y@[q],
            decreases y.len() - j,
        {
            if x[i] == y[j] { return true; }
            j += 1;
        }
        i += 1;
    }
    false
}

/// How long after `a`'s end `b` may start. `None`: they do not concern each other in this order.
fn distance(d: &Vec<Due>, a: &Slot, b: &Slot) -> (r: Option<u32>)
    requires exists_at(d@, *a), exists_at(d@, *b),
    ensures
        forall|u: Slot, v: Slot| u.due == a.due && u.place == a.place && v.due == b.due && v.place == b.place ==>
            (#[trigger] before(d@, u, v) <==> (r matches Some(g) ==> v.start >= end(d@, u) + g)),
{
    let near = meet(&d[a.due].places[a.place].machines, &d[b.due].places[b.place].machines);
    let mut r: Option<u32> = if near { Some(0) } else { None };
    let ghost ca = d@[a.due as int].claims@;
    let ghost cb = d@[b.due as int].claims@;
    let mut x = 0;
    while x < d[a.due].claims.len()
        invariant
            exists_at(d@, *a), exists_at(d@, *b), x <= ca.len(), ca == d@[a.due as int].claims@, cb == d@[b.due as int].claims@,
            near ==> r is Some,
            forall|p: int, q: int| 0 <= p < x && 0 <= q < cb.len() && (#[trigger] ca[p]).rule == (#[trigger] cb[q]).rule && (near || ca[p].wide)
                ==> r is Some && r->0 >= ca[p].gap,
            r is None || (near && r->0 == 0) || exists|p: int, q: int| 0 <= p < x && 0 <= q < cb.len()
                && (#[trigger] ca[p]).rule == (#[trigger] cb[q]).rule && (near || ca[p].wide) && r->0 == ca[p].gap,
        decreases d[a.due as int].claims.len() - x,
    {
        let mut y = 0;
        while y < d[b.due].claims.len()
            invariant
                exists_at(d@, *a), exists_at(d@, *b), x < ca.len(), y <= cb.len(), ca == d@[a.due as int].claims@, cb == d@[b.due as int].claims@,
                near ==> r is Some,
                forall|p: int, q: int| 0 <= p < x && 0 <= q < cb.len() && (#[trigger] ca[p]).rule == (#[trigger] cb[q]).rule && (near || ca[p].wide)
                    ==> r is Some && r->0 >= ca[p].gap,
                forall|q: int| 0 <= q < y && ca[x as int].rule == (#[trigger] cb[q]).rule && (near || ca[x as int].wide)
                    ==> r is Some && r->0 >= ca[x as int].gap,
                r is None || (near && r->0 == 0) || exists|p: int, q: int| 0 <= p <= x && 0 <= q < cb.len()
                    && (#[trigger] ca[p]).rule == (#[trigger] cb[q]).rule && (near || ca[p].wide) && r->0 == ca[p].gap,
            decreases d[b.due as int].claims.len() - y,
        {
            let c = &d[a.due].claims[x];
            if c.rule == d[b.due].claims[y].rule && (near || c.wide) {
                let larger = match r { None => true, Some(g) => c.gap > g };
                if larger {
                    r = Some(c.gap);
                    assert(ca[x as int].rule == cb[y as int].rule);
                }
            }
            y += 1;
        }
        x += 1;
    }
    r
}

/// A start for unit `i` on its place `p`, the earliest one, or `None` when there is none in the budget.
fn start(d: &Vec<Due>, slots: &Vec<Slot>, i: usize, p: usize, budget: u64) -> (r: Option<u64>)
    requires
        budget <= u32::MAX, sound(d@, slots@, budget), i < d.len(), p < d@[i as int].places.len(),
    ensures
        r matches Some(t) ==> t + d@[i as int].cost <= budget
            && free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: t }),
        r matches Some(t) ==> forall|u: u64| u < t ==> !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: u }),
        r is None ==> forall|t: u64| t + d@[i as int].cost <= budget
            ==> !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: t }),
{
    let mut t: u64 = d[i].places[p].from as u64;
    loop
        invariant
            budget <= u32::MAX, sound(d@, slots@, budget), i < d.len(), p < d@[i as int].places.len(), d@[i as int].places@[p as int].from <= t <= 2 * u32::MAX as u64,
            forall|u: u64| u < t ==> !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: u }),
        decreases 2 * u32::MAX - t,
    {
        if t + d[i].cost as u64 > budget { return None; }
        let me = Slot { due: i, place: p, start: t };
        let mut next: Option<u64> = None;
        let mut s = 0;
        while s < slots.len() && next.is_none()
            invariant
                s <= slots.len(), budget <= u32::MAX, sound(d@, slots@, budget), exists_at(d@, me), me == (Slot { due: i, place: p, start: t }), ready(d@, me),
                next is None ==> free(d@, slots@, s as int, me),
                next matches Some(n) ==> t < n <= 2 * u32::MAX as u64 && forall|u: u64| t <= u < n
                    ==> !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: u }),
            decreases slots.len() - s, (if next is None { 1int } else { 0int }),
        {
            let o = &slots[s];
            assert(exists_at(d@, *o));
            let g = distance(d, o, &me);
            let h = distance(d, &me, o);
            let oe = o.start + d[o.due].cost as u64;
            let ok = match g { None => true, Some(g) => t >= oe + g as u64 }
                || match h { None => true, Some(h) => o.start >= t + d[i].cost as u64 + h as u64 };
            assert(ok == apart(d@, *o, me));
            if ok {
                s += 1;
            } else {
                let n = oe + g.unwrap() as u64;
                proof {
                    assert forall|u: u64| t <= u < n implies
                        !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: u }) by {
                        let v = Slot { due: i, place: p, start: u };
                        assert(!before(d@, *o, v));
                        assert(!before(d@, v, *o));
                        assert(!apart(d@, slots@[s as int], v));
                    }
                }
                next = Some(n);
            }
        }
        match next {
            None => { return Some(t); }
            Some(n) => {
                proof {
                    assert forall|u: u64| u < n implies
                        !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: p, start: u }) by {}
                }
                t = n;
            }
        }
    }
}

pub fn night(d: &Vec<Due>, budget: u64) -> (r: (Vec<Slot>, Vec<usize>))
    requires budget <= u32::MAX,
    ensures
        sound(d@, r.0@, budget),
        forall|s: int| 0 <= s < r.0.len() ==> #[trigger] earliest(d@, r.0@, s),
        forall|i: int| 0 <= i < d.len() ==> (#[trigger] planned(r.0@, i) <==> !listed(r.1@, i)),
        forall|i: int| 0 <= i < d.len() && listed(r.1@, i) ==> #[trigger] no_room(d@, r.0@, budget, i),
{
    let mut slots: Vec<Slot> = Vec::new();
    let mut left: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < d.len()
        invariant
            i <= d.len(), budget <= u32::MAX, sound(d@, slots@, budget),
            forall|s: int| 0 <= s < slots.len() ==> #[trigger] earliest(d@, slots@, s),
            forall|s: int| 0 <= s < slots.len() ==> (#[trigger] slots@[s]).due < i,
            forall|s: int| 0 <= s < left.len() ==> #[trigger] left@[s] < i,
            forall|j: int| 0 <= j < i ==> (#[trigger] planned(slots@, j) <==> !listed(left@, j)),
            forall|j: int| 0 <= j < i && listed(left@, j) ==> #[trigger] no_room(d@, slots@, budget, j),
        decreases d.len() - i,
    {
        let mut best: Option<Slot> = None;
        let mut p = 0;
        while p < d[i].places.len()
            invariant
                i < d.len(), p <= d@[i as int].places.len(), budget <= u32::MAX, sound(d@, slots@, budget),
                best matches Some(b) ==> b.due == i && exists_at(d@, b) && end(d@, b) <= budget && free(d@, slots@, slots.len() as int, b),
                best matches Some(b) ==> forall|q: usize, t: u64| q < p && t < b.start
                    ==> !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: q, start: t }),
                best is None ==> forall|q: usize, t: u64| q < p && t + d@[i as int].cost <= budget
                    ==> !#[trigger] free(d@, slots@, slots.len() as int, Slot { due: i, place: q, start: t }),
            decreases d@[i as int].places.len() - p,
        {
            if let Some(t) = start(d, &slots, i, p, budget) {
                let sooner = match &best { None => true, Some(b) => t < b.start };
                if sooner { best = Some(Slot { due: i, place: p, start: t }); }
            }
            p += 1;
        }
        let ghost s0 = slots@;
        let ghost l0 = left@;
        match best {
            Some(b) => {
                slots.push(b);
                proof {
                    assert(slots@[s0.len() as int] == b);
                    assert forall|s: int| 0 <= s < slots.len() implies #[trigger] earliest(d@, slots@, s) by {
                        let me = slots@[s];
                        if s < s0.len() { assert(me == s0[s]); assert(earliest(d@, s0, s)); }
                        assert forall|p: usize, t: u64| p < d@[me.due as int].places.len() && t < me.start
                            implies !#[trigger] free(d@, slots@, s, Slot { due: me.due, place: p, start: t }) by {
                            let v = Slot { due: me.due, place: p, start: t };
                            assert(!free(d@, s0, s, v));
                            if free(d@, slots@, s, v) {
                                assert forall|q: int| 0 <= q < s implies apart(d@, #[trigger] s0[q], v) by { assert(apart(d@, slots@[q], v)); }
                            }
                        }
                    }
                    assert forall|x: int, y: int| 0 <= x < y < slots.len() implies
                        (#[trigger] slots@[x]).due < (#[trigger] slots@[y]).due && apart(d@, slots@[x], slots@[y]) by {
                        assert(slots@[x] == s0[x]);
                        if y < s0.len() { assert(slots@[y] == s0[y]); }
                    }
                    assert forall|j: int| 0 <= j < i implies (planned(slots@, j) <==> planned(s0, j)) by {
                        if planned(s0, j) {
                            let q = choose|q: int| 0 <= q < s0.len() && (#[trigger] s0[q]).due == j;
                            assert(slots@[q].due == j);
                        }
                    }
                    assert forall|j: int| 0 <= j < i && listed(left@, j) implies #[trigger] no_room(d@, slots@, budget, j) by {
                        assert(no_room(d@, s0, budget, j));
                        let k = choose|k: int| 0 <= k <= s0.len() && #[trigger] full(d@, s0, budget, j, k);
                        assert(forall|s: int| 0 <= s < k ==> slots@[s] == s0[s]);
                        assert forall|p: usize, u: u64| p < d@[j].places.len() && u + d@[j].cost <= budget
                            implies !#[trigger] free(d@, slots@, k, Slot { due: j as usize, place: p, start: u }) by {
                            let v = Slot { due: j as usize, place: p, start: u };
                            assert(!free(d@, s0, k, v));
                            if free(d@, slots@, k, v) {
                                assert forall|q: int| 0 <= q < k implies apart(d@, #[trigger] s0[q], v) by {
                                    assert(apart(d@, slots@[q], v));
                                }
                            }
                        }
                        assert(full(d@, slots@, budget, j, k));
                    }
                    assert(planned(slots@, i as int));
                    assert(!listed(left@, i as int));
                }
            }
            None => {
                left.push(i);
                proof {
                    assert(left@[l0.len() as int] == i);
                    assert(listed(left@, i as int));
                    assert(!planned(slots@, i as int));
                    assert forall|j: int| 0 <= j < i implies (listed(left@, j) <==> listed(l0, j)) by {
                        if listed(l0, j) {
                            let q = choose|q: int| 0 <= q < l0.len() && #[trigger] l0[q] == j;
                            assert(left@[q] == j);
                        }
                    }
                    assert(full(d@, slots@, budget, i as int, slots@.len() as int));
                }
            }
        }
        proof {
            assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] planned(slots@, j) <==> !listed(left@, j)) by {
                if j < i { assert(planned(s0, j) <==> !listed(l0, j)); }
            }
        }
        i += 1;
    }
    (slots, left)
}

/// What ranks first and fits the budget by itself always runs, so nothing waits for ever.
pub proof fn first_always_runs(d: Seq<Due>, slots: Seq<Slot>, left: Seq<usize>, budget: u64)
    requires
        d.len() > 0, d[0].places.len() > 0, d[0].places[0].from + d[0].cost <= budget,
        planned(slots, 0) <==> !listed(left, 0),
        listed(left, 0) ==> no_room(d, slots, budget, 0),
    ensures planned(slots, 0),
{
    if listed(left, 0) {
        let k = choose|k: int| 0 <= k <= slots.len() && #[trigger] full(d, slots, budget, 0, k);
        assert(k == 0) by { if k > 0 { assert(slots[0].due < 0); } }
        assert(free(d, slots, k, Slot { due: 0, place: 0, start: d[0].places[0].from as u64 }));
    }
}

} // verus!

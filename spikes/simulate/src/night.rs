//! One night: plan, check the machines, quiet run, attacks side by side, one wait.
use crate::config::{Machine, Procedure, Rule, Threat, Workspace, duration};
use crate::contracts::{self as c, Case, Event, Undo};
use crate::elastic::{Elastic, values};
use crate::ssh::{Host, Sent, now};
use crate::{judge, range};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Mutex;
use std::time::Duration;
use vstd::prelude::Ghost;

pub struct Options {
    pub dry: bool,
    pub plan: bool,
    pub wrapper: String,
    pub allow: bool,
    pub only: Option<String>,
    pub json: Option<String>,
    pub die_after: Option<String>,
    pub steal: bool,
    pub record: bool,
}

/// What one procedure left in time.
#[derive(Clone)]
pub struct Did {
    pub procedure: String,
    pub run: String,
    pub from: f64,
    pub to: f64,
    pub failed: Option<String>,
}
/// One attacked unit. Times are the test machine's.
pub struct Unit {
    pub threat: usize,
    pub machines: Vec<usize>,
    pub did: Vec<Did>,
    pub from: f64,
    pub to: f64,
    pub cleaned: bool,
    /// A machine was reset before its logs had left it.
    pub lost: bool,
    pub skipped: Option<String>,
}

pub struct Lab {
    pub hosts: Vec<Host>,
    pub clock: Vec<f64>,
    pub gate: Vec<Mutex<c::Machine>>,
    pub usable: Vec<Option<String>>,
    pub signed_in: Vec<f64>,
    pub first_marker: Vec<f64>,
}

pub fn id() -> String {
    let mut b = [0u8; 4];
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut b).unwrap();
    format!(
        "opentide-{}",
        b.iter().map(|x| format!("{x:02x}")).collect::<String>()
    )
}
fn number(s: &str) -> u64 {
    u64::from_str_radix(&s[s.len() - 8..], 16).unwrap_or(0)
}
fn below(label: &str, surface: &str) -> bool {
    label == surface || label.starts_with(&format!("{surface}::"))
}

/// The other machines that a procedure touches.
fn touched(p: &Procedure, main: usize, ms: &[Machine]) -> Option<Vec<(String, usize)>> {
    let mut labels: Vec<String> = p.steps.iter().filter_map(|s| s.machine.clone()).collect();
    if p.steps.iter().any(|s| {
        s.command
            .as_deref()
            .unwrap_or("")
            .contains("{{target.host}}")
    }) {
        labels.push("target".into());
    }
    labels.sort();
    labels.dedup();
    labels
        .into_iter()
        .map(|l| {
            ms.iter()
                .enumerate()
                .position(|(i, m)| {
                    i != main
                        && m.labels.contains(&l)
                        && m.tenants.iter().any(|t| ms[main].tenants.contains(t))
                })
                .map(|i| (l, i))
        })
        .collect()
}
fn undo(p: &Procedure) -> Undo {
    match p.cleanup.as_deref() {
        None => Undo::Missing,
        Some("reset") => Undo::Reset,
        Some("none") => Undo::Nothing,
        _ => Undo::Command,
    }
}

pub struct Job {
    pub threat: usize,
    pub procedures: Vec<usize>,
    pub places: Vec<Vec<usize>>,
}

pub fn claims<'a>(w: &'a Workspace, uuid: &str) -> Vec<&'a Rule> {
    w.rules
        .iter()
        .filter(|r| r.implements.iter().any(|p| p == uuid))
        .collect()
}

/// Units: a malware's or campaign's procedures together, any other procedure alone. Oldest result first.
fn jobs(
    w: &Workspace,
    o: &Options,
    last: &BTreeMap<String, f64>,
    left: &mut Vec<String>,
) -> Vec<Job> {
    let ms = &w.simulation.machines;
    let mut out = vec![];
    for (t, threat) in w.threats.iter().enumerate() {
        let runs = |p: &&(usize, &Procedure)| {
            let ok = p.1.cleanup.is_some() && p.1.steps.iter().any(|s| s.command.is_some());
            ok && o.only.as_ref().is_none_or(|u| *u == p.1.uuid)
        };
        for p in &threat.procedures {
            if p.cleanup.is_none() {
                left.push(format!("{}: no cleanup, so it never runs", p.name));
            }
        }
        let all: Vec<(usize, &Procedure)> = threat.procedures.iter().enumerate().collect();
        let can: Vec<usize> = all.iter().filter(runs).map(|p| p.0).collect();
        let groups: Vec<Vec<usize>> = if matches!(threat.kind.as_str(), "malware" | "campaign") {
            vec![can]
        } else {
            can.into_iter().map(|p| vec![p]).collect()
        };
        for g in groups.into_iter().filter(|g| !g.is_empty()) {
            let places: Vec<Vec<usize>> = (0..ms.len())
                .filter(|m| {
                    threat
                        .surface
                        .iter()
                        .any(|s| ms[*m].labels.iter().any(|l| below(l, s)))
                })
                .filter_map(|m| {
                    let mut v = vec![m];
                    for p in &g {
                        for (_, i) in touched(&threat.procedures[*p], m, ms)? {
                            if !v.contains(&i) {
                                v.push(i);
                            }
                        }
                    }
                    Some(v)
                })
                .collect();
            if places.is_empty() {
                left.push(format!("{}: no machine fits", threat.procedures[g[0]].name));
                continue;
            }
            out.push(Job {
                threat: t,
                procedures: g,
                places,
            });
        }
    }
    out.sort_by(|a, b| {
        let f = |j: &Job| {
            j.procedures
                .iter()
                .map(|p| {
                    last.get(&w.threats[j.threat].procedures[*p].uuid)
                        .copied()
                        .unwrap_or(0.0)
                })
                .fold(f64::MAX, f64::min)
        };
        f(a).total_cmp(&f(b))
    });
    out
}
pub fn gap(r: &Rule) -> u32 {
    if r.judges == "event" {
        60
    } else {
        duration(&r.schedule.lookback).as_secs() as u32
    }
}

fn plan(w: &Workspace, jobs: &[Job], usable: &[bool], cost: u32) -> (Vec<c::Slot>, Vec<usize>) {
    let due: Vec<c::Due> = jobs
        .iter()
        .map(|j| {
            let mut claims: Vec<c::Claim> = vec![];
            for p in &j.procedures {
                for r in self::claims(w, &w.threats[j.threat].procedures[*p].uuid) {
                    let rule = w.rules.iter().position(|x| x.uuid == r.uuid).unwrap() as u64;
                    if !claims.iter().any(|c| c.rule == rule) {
                        claims.push(c::Claim {
                            rule,
                            gap: gap(r),
                            wide: r.wide,
                        });
                    }
                }
            }
            c::Due {
                cost: cost * j.procedures.len() as u32,
                claims,
                places: j
                    .places
                    .iter()
                    .filter(|p| p.iter().all(|m| usable[*m]))
                    .map(|p| c::Place {
                        machines: p.iter().map(|m| *m as u64).collect(),
                        from: 0,
                    })
                    .collect(),
            }
        })
        .collect();
    let budget = duration(&w.simulation.policy.budget)
        .as_secs()
        .saturating_sub(duration(&w.simulation.simulation.wait).as_secs());
    c::night(&due, budget)
}

pub fn simulate(w: &Workspace, dir: &Path, o: &Options) -> i32 {
    let t0 = now();
    let ms = &w.simulation.machines;
    let state = dir.join("state");
    std::fs::create_dir_all(&state).unwrap();
    let last: BTreeMap<String, f64> = std::fs::read_to_string(state.join("last.json"))
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default();
    let mut left = vec![];
    let jobs = jobs(w, o, &last, &mut left);
    let deployed =
        std::fs::read_to_string(state.join("applied")).unwrap_or_default() == range::file(w);

    // Which rules would alert anyway, and what the setting makes of it.
    let accepted = &w.simulation.simulation.real_alerts_from;
    let mut allowed = vec![];
    for m in ms {
        let bad: Vec<(&Rule, &str)> = w
            .rules
            .iter()
            .filter(|r| m.tenants.contains(&r.tenant))
            .filter_map(|r| range::cannot(r).map(|y| (r, y)))
            .collect();
        let allow = o.allow
            || m.real_alerts
                .as_ref()
                .unwrap_or(&w.simulation.simulation.real_alerts)
                == "allow"
            || bad.iter().all(|(r, _)| accepted.contains(&r.uuid));
        if !bad.is_empty() {
            println!(
                "{} {}: a rule there cannot take its exception and could raise a real alert.",
                m.name,
                if allow {
                    "is attacked anyway"
                } else {
                    "is left alone"
                }
            );
            for (r, why) in &bad {
                let by = if accepted.contains(&r.uuid) {
                    "  (accepted by real_alerts_from)"
                } else {
                    ""
                };
                println!("  {}  \"{}\"  {why}{by}", r.tenant, r.name);
            }
            if !allow {
                let rest: Vec<&str> = bad
                    .iter()
                    .map(|(r, _)| r.uuid.as_str())
                    .filter(|u| !accepted.iter().any(|a| a == u))
                    .collect();
                println!(
                    "  To accept alerts from these rules only, add to [simulation] in simulation.toml:  real_alerts_from = {rest:?}"
                );
                println!(
                    "  To accept them from every rule, add to [[machines]] {}:  real_alerts = \"allow\"",
                    m.name
                );
            }
        }
        allowed.push((bad.is_empty(), allow));
    }
    if !deployed {
        println!("The range's exclusion is not on every rule yet, so nothing is attacked.");
    }
    let (slots, no_room) = plan(
        w,
        &jobs,
        &allowed.iter().map(|(a, b)| *a || *b).collect::<Vec<_>>(),
        20,
    );
    let name = |j: &Job| {
        if j.procedures.len() > 1 {
            w.threats[j.threat].name.clone()
        } else {
            w.threats[j.threat].procedures[j.procedures[0]].name.clone()
        }
    };
    println!("\nPlan: {} units on {} machines", slots.len(), ms.len());
    let mut order: Vec<&c::Slot> = slots.iter().collect();
    order.sort_by_key(|s| s.start);
    for s in &order {
        let j = &jobs[s.due];
        println!(
            "  +{:>4}s  {:<13} {}",
            s.start,
            ms[slot_machines(s, j, &allowed)[0]].name,
            name(j)
        );
    }
    for i in &no_room {
        left.push(format!("{}: no room, or no machine", name(&jobs[*i])));
    }
    for l in &left {
        println!("  left out  {l}");
    }
    if o.dry {
        for j in &jobs {
            for p in &j.procedures {
                let p = &w.threats[j.threat].procedures[*p];
                for s in &p.steps {
                    if let Some(c) = &s.command {
                        println!("    $ {c}");
                    }
                }
                println!("    cleanup: {}", p.cleanup.as_deref().unwrap_or("-"));
            }
        }
    }
    if o.plan || o.dry {
        return 0;
    }

    // Nothing is even connected to from a pull request. The gate refuses it too.
    if from_pull_request() {
        println!("\nA pull request never starts a simulation.");
        return 2;
    }
    // The machines.
    let me = id();
    let mut lab = Lab {
        hosts: ms.iter().map(|m| Host::new(m, &o.wrapper)).collect(),
        clock: vec![0.0; ms.len()],
        gate: ms
            .iter()
            .map(|_| {
                Mutex::new(c::Machine {
                    debts: vec![],
                    log: Ghost::assume_new(),
                })
            })
            .collect(),
        usable: vec![None; ms.len()],
        signed_in: vec![0.0; ms.len()],
        first_marker: vec![0.0; ms.len()],
    };
    println!("\nMachines");
    for i in 0..ms.len() {
        let t = now();
        let r = ready(&lab, i, &me, w, o);
        // A machine that is not used gives its lock back.
        if r.is_some() {
            unlock(&lab.hosts[i], &me);
        }
        lab.clock[i] = lab.hosts[i].clock().unwrap_or(0.0);
        lab.signed_in[i] = t + lab.clock[i];
        println!(
            "  {:<13} {}  (clock {:+.3}s, {:.1}s)",
            ms[i].name,
            r.as_ref()
                .map_or("ready".to_string(), |e| format!("NOT USED: {e}")),
            lab.clock[i],
            now() - t
        );
        lab.usable[i] = r;
    }
    // The quiet run: everything but the attack, then the first marker.
    let t = now();
    let first: Vec<String> = ms.iter().map(|_| id()).collect();
    std::thread::scope(|s| {
        for i in 0..ms.len() {
            let (lab, first) = (&lab, &first);
            if lab.usable[i].is_none() {
                s.spawn(move || {
        lab.hosts[i].probe("mkdir -p opentide/quiet && cd opentide/quiet && echo quiet > unit && cat unit >/dev/null; cd; rm -rf opentide/quiet");
        marker(&lab.hosts[i], &first[i]);
    });
            }
        }
    });
    for i in 0..ms.len() {
        lab.first_marker[i] = now() + lab.clock[i];
    }
    println!("  quiet run {:.1}s", now() - t);

    // The attacks.
    println!("\nAttacks");
    let budget_end = t0 + duration(&w.simulation.policy.budget).as_secs_f64()
        - duration(&w.simulation.simulation.wait).as_secs_f64();
    let units: Mutex<Vec<(usize, Unit)>> = Mutex::new(vec![]);
    // The machines in use, and the units that run on them.
    let busy: Mutex<(Vec<bool>, Vec<(usize, Vec<usize>)>)> =
        Mutex::new((vec![false; ms.len()], vec![]));
    let start = now();
    std::thread::scope(|scope| {
        for s in &order {
            let (lab, units, busy, jobs, allowed) = (&lab, &units, &busy, &jobs, &allowed);
            let me = &me;
            scope.spawn(move || {
                let j = &jobs[s.due];
                let machines = slot_machines(s, j, allowed);
                // The real time decides, not the plan: free machines, and far enough from what a shared rule could join.
                loop {
                    if now() > budget_end {
                        units
                            .lock()
                            .unwrap()
                            .push((s.due, skipped(j, &machines, "the budget is used up")));
                        return;
                    }
                    if let Some(m) = machines.iter().find(|m| lab.usable[**m].is_some()) {
                        units.lock().unwrap().push((
                            s.due,
                            skipped(j, &machines, lab.usable[*m].as_ref().unwrap()),
                        ));
                        return;
                    }
                    let mut b = busy.lock().unwrap();
                    // Whether some rule could join it with a unit that runs now, or that ended less than the rule's gap ago.
                    let running =
                        b.1.iter()
                            .any(|(d, on)| joins(w, &jobs[*d], j, on, &machines).is_some());
                    let near = units.lock().unwrap().iter().any(|(d, u)| {
                        u.skipped.is_none()
                            && joins(w, &jobs[*d], j, &u.machines, &machines).is_some_and(|g| {
                                now() < u.to - lab.clock[u.machines[0]] + f64::from(g)
                            })
                    });
                    if !running && !near && machines.iter().all(|m| !b.0[*m]) {
                        machines.iter().for_each(|m| b.0[*m] = true);
                        b.1.push((s.due, machines.clone()));
                        break;
                    }
                    drop(b);
                    std::thread::sleep(Duration::from_millis(100));
                }
                let u = attack(w, lab, j, &machines, me, deployed, allowed, o);
                print!("{}", told(w, j, &u, start));
                units.lock().unwrap().push((s.due, u));
                let mut b = busy.lock().unwrap();
                machines.iter().for_each(|m| b.0[*m] = false);
                b.1.retain(|r| r.0 != s.due);
            });
        }
    });
    let attacked = now();
    // The last marker of each machine, then the wait.
    let marks: Vec<String> = ms.iter().map(|_| id()).collect();
    for i in 0..ms.len() {
        if lab.usable[i].is_none() {
            marker(&lab.hosts[i], &marks[i]);
        }
    }
    let units: Vec<Unit> = {
        let mut v = units.into_inner().unwrap();
        v.sort_by(|a, b| a.1.from.total_cmp(&b.1.from));
        v.into_iter().map(|x| x.1).collect()
    };
    let es: BTreeMap<&str, Elastic> = w
        .tenants
        .iter()
        .map(|(k, t)| (k.as_str(), Elastic::new(t)))
        .collect();
    let arrived = wait(w, &lab, &es, &marks);
    println!(
        "\nWaited {:.1}s for the logs: {}",
        now() - attacked,
        ms.iter()
            .zip(&arrived)
            .map(|(m, a)| format!(
                "{} {}",
                m.name,
                a.map_or("not arrived".into(), |s| format!("{s:.1}s"))
            ))
            .collect::<Vec<_>>()
            .join(", ")
    );
    // The lock goes last.
    for i in 0..ms.len() {
        if lab.usable[i].is_none() {
            unlock(&lab.hosts[i], &me);
        }
        lab.hosts[i].close();
    }
    let queries = now();
    // A machine that still owes a cleanup never passes.
    let owes: Vec<&str> = (0..ms.len())
        .filter(|i| !lab.gate[*i].lock().unwrap().debts.is_empty())
        .map(|i| ms[i].name.as_str())
        .collect();
    let (code, report) = judge::judge(w, &lab, &units, &es, &arrived, &left, !owes.is_empty());
    let n: u64 = es
        .values()
        .map(|e| e.queries.load(std::sync::atomic::Ordering::Relaxed))
        .sum();
    println!(
        "\n{n} queries in {:.1}s. The whole run took {:.0}s.",
        now() - queries,
        now() - t0
    );
    if let Some(f) = &o.json {
        std::fs::write(f, serde_json::to_string_pretty(&report).unwrap()).unwrap();
    }
    if o.record {
        let mut last = last;
        for u in units.iter().filter(|u| u.skipped.is_none()) {
            for d in &u.did {
                last.insert(d.procedure.clone(), d.from);
            }
        }
        std::fs::write(
            state.join("last.json"),
            serde_json::to_string_pretty(&last).unwrap(),
        )
        .unwrap();
    }
    if !owes.is_empty() {
        println!(
            "Not cleaned: {}. Nothing runs there until it is.",
            owes.join(", ")
        );
    }
    code
}
fn slot_machines(s: &c::Slot, j: &Job, allowed: &[(bool, bool)]) -> Vec<usize> {
    j.places
        .iter()
        .filter(|p| p.iter().all(|m| allowed[*m].0 || allowed[*m].1))
        .nth(s.place)
        .unwrap()
        .clone()
}
/// The gap between two units that some rule could join, or `None`.
fn joins(w: &Workspace, a: &Job, b: &Job, am: &[usize], bm: &[usize]) -> Option<u32> {
    let rules = |j: &Job| -> Vec<&Rule> {
        j.procedures
            .iter()
            .flat_map(|p| claims(w, &w.threats[j.threat].procedures[*p].uuid))
            .collect()
    };
    let near = am.iter().any(|m| bm.contains(m));
    rules(a)
        .iter()
        .filter(|r| rules(b).iter().any(|x| x.uuid == r.uuid) && (near || r.wide))
        .map(|r| gap(r))
        .max()
}
fn skipped(j: &Job, machines: &[usize], why: &str) -> Unit {
    Unit {
        threat: j.threat,
        machines: machines.to_vec(),
        did: vec![],
        from: now(),
        to: now(),
        cleaned: true,
        lost: false,
        skipped: Some(why.into()),
    }
}
/// Takes the lock again after a reset, which brought back a state without it.
fn take_lock(h: &Host, me: &str) -> bool {
    h.probe(&format!("mkdir -p opentide && mkdir opentide/lock 2>/dev/null && echo {me} > opentide/lock/run; [ \"$(cat opentide/lock/run)\" = {me} ]")).ok()
}
fn from_pull_request() -> bool {
    std::env::var("GITHUB_EVENT_NAME").is_ok_and(|e| e.starts_with("pull_request"))
}
fn unlock(h: &Host, me: &str) {
    h.probe(&format!(
        "[ \"$(cat opentide/lock/run 2>/dev/null)\" = {me} ] && rm -r opentide/lock"
    ));
}
fn marker(h: &Host, id: &str) {
    h.probe(&format!("/bin/true {id}"));
}

/// The checks before the first command: it answers, its key matches, the lock, and what an earlier run left.
fn ready(lab: &Lab, i: usize, me: &str, w: &Workspace, o: &Options) -> Option<String> {
    let h = &lab.hosts[i];
    let r = h.probe("echo in");
    if !r.ok() {
        return Some(
            r.err
                .trim()
                .lines()
                .last()
                .unwrap_or("no answer")
                .to_string(),
        );
    }
    let lock = h.probe(&format!("mkdir -p opentide && if mkdir opentide/lock 2>/dev/null; then echo {me} > opentide/lock/run; echo ours; else echo \"$(cat opentide/lock/run) $(( $(date +%s) - $(stat -c %Y opentide/lock) ))\"; fi"));
    if lock.out.trim() != "ours" {
        let age: u64 = lock
            .out
            .split_whitespace()
            .last()
            .and_then(|a| a.parse().ok())
            .unwrap_or(0);
        let limit = duration(&w.simulation.policy.budget).as_secs() + 1800;
        if age < limit && !o.steal {
            return Some(format!(
                "locked by {} for {age}s, and a lock is taken over after {limit}s",
                lock.out.split_whitespace().next().unwrap_or("?")
            ));
        }
        h.probe(&format!("echo {me} > opentide/lock/run"));
    }
    // Debts: every folder that is still there.
    let found = h.probe("cd opentide && for d in */; do [ \"$d\" = lock/ ] || { [ -d \"$d\" ] && echo \"${d%/} $(cat \"$d/main\" 2>/dev/null) $(ls \"$d\" | grep -c '^cleanup-')\"; }; done; true");
    for line in found.out.lines() {
        let f: Vec<&str> = line.split_whitespace().collect();
        let folder = format!("opentide/{}", f[0]);
        let unit = number(f[0]);
        let ended = h.end(&folder);
        let n: usize = f.last().and_then(|n| n.parse().ok()).unwrap_or(0);
        let mut g = lab.gate[i].lock().unwrap();
        for p in 0..n {
            g.record(Event::Sent {
                unit,
                procedure: p as u64,
                owes: true,
            });
        }
        if !ended && n > 0 && !h.probe(&format!("test ! -e {folder}/pid")).ok() {
            g.record(Event::Cut { unit, procedure: 0 });
        }
        for p in (0..n).rev() {
            let Some(permit) = g.clean(true, unit, p as u64) else {
                continue;
            };
            let s = h.clean(
                &permit,
                &folder,
                &format!("bash ./cleanup-{p}.sh"),
                duration(&w.simulation.simulation.timeout),
            );
            println!(
                "  {:<13} paid what {} left: cleanup {p} {}",
                h.machine.name,
                f[0],
                if s.ok() { "worked" } else { "FAILED" }
            );
            if s.ok() {
                g.record(Event::Cleaned {
                    unit,
                    procedure: p as u64,
                });
            }
        }
        if !g.debts.is_empty() {
            if let Err(e) = reset(h) {
                return Some(format!("it still owes a cleanup of {}: {e}", f[0]));
            }
            g.record(Event::Reset);
            if !take_lock(h, me) {
                return Some("another run took it during the reset".into());
            }
        }
        h.probe(&format!("rm -rf {folder}"));
    }
    None
}
fn reset(h: &Host) -> Result<(), String> {
    let Some(r) = &h.machine.reset else {
        return Err("there is no reset".into());
    };
    h.close();
    let ok = std::process::Command::new("sh")
        .args(["-c", r])
        .status()
        .is_ok_and(|s| s.success());
    if ok {
        Ok(())
    } else {
        Err("the reset failed".into())
    }
}

fn attack(
    w: &Workspace,
    lab: &Lab,
    j: &Job,
    machines: &[usize],
    me: &str,
    deployed: bool,
    allowed: &[(bool, bool)],
    o: &Options,
) -> Unit {
    let threat: &Threat = &w.threats[j.threat];
    let main = machines[0];
    let h = &lab.hosts[main];
    let timeout = duration(&w.simulation.simulation.timeout);
    let unit_id = id();
    let unit = number(&unit_id);
    let folder = format!("opentide/{unit_id}");
    let at = |m: usize| now() + lab.clock[m];
    let mut u = Unit {
        threat: j.threat,
        machines: machines.to_vec(),
        did: vec![],
        from: at(main),
        to: at(main),
        cleaned: true,
        lost: false,
        skipped: None,
    };
    // The lock is read again before every unit.
    for m in machines {
        if lab.hosts[*m].probe("cat opentide/lock/run").out.trim() != me {
            u.skipped = Some(format!(
                "{} was taken over by another run",
                lab.hosts[*m].machine.name
            ));
            return u;
        }
    }
    let runs: Vec<String> = j.procedures.iter().map(|_| id()).collect();
    let fill = |s: &str, k: usize| {
        s.replace("{{run}}", &runs[k]).replace(
            "{{target.host}}",
            &touched(
                &threat.procedures[j.procedures[k]],
                main,
                &w.simulation.machines,
            )
            .unwrap_or_default()
            .iter()
            .find(|(l, _)| l == "target")
            .map_or(String::new(), |(_, i)| {
                w.simulation.machines[*i].host.clone()
            }),
        )
    };
    // The folder first, with every cleanup in it.
    let mut script = format!(
        "mkdir {folder} && cd {folder} && echo {} > main",
        w.simulation.machines[main].name
    );
    for (k, p) in j.procedures.iter().enumerate() {
        let p = &threat.procedures[*p];
        if let Undo::Command = undo(p) {
            script += &format!(
                " && printf %s {} > cleanup-{k}.sh",
                crate::ssh::quote(&fill(p.cleanup.as_ref().unwrap(), k))
            );
        }
    }
    if !h.probe(&script).ok() {
        u.skipped = Some("the folder could not be written".into());
        return u;
    }
    for m in &machines[1..] {
        lab.hosts[*m].probe(&format!(
            "mkdir {folder} && echo {} > {folder}/main",
            w.simulation.machines[main].name
        ));
    }
    u.from = at(main);
    let mut sent = vec![];
    'all: for (k, p) in j.procedures.iter().enumerate() {
        let p = &threat.procedures[*p];
        let case = Case {
            undo: undo(p),
            reset_possible: machines
                .iter()
                .all(|m| lab.hosts[*m].machine.reset.is_some()),
            trusted_source: true,
            from_pull_request: from_pull_request(),
            host_key_matches: true,
            exclusion_deployed: deployed,
            all_can_take: machines.iter().all(|m| allowed[*m].0),
            alerts_allowed: machines.iter().all(|m| allowed[*m].1),
        };
        if let Some(d) = u.did.last_mut() {
            d.to = at(main);
        }
        u.did.push(Did {
            procedure: p.uuid.clone(),
            run: runs[k].clone(),
            from: at(main),
            to: at(main),
            failed: None,
        });
        for command in p
            .setup
            .iter()
            .chain(p.steps.iter().filter_map(|s| s.command.as_ref()))
        {
            let permit = {
                // The gate looks at every machine touched, and is told before the command goes out.
                let mut all: Vec<_> = machines
                    .iter()
                    .map(|m| lab.gate[*m].lock().unwrap())
                    .collect();
                let copies: Vec<c::Machine> = all
                    .iter()
                    .map(|g| c::Machine {
                        debts: g
                            .debts
                            .iter()
                            .map(|d| c::Debt {
                                unit: d.unit,
                                procedure: d.procedure,
                                reset_only: d.reset_only,
                            })
                            .collect(),
                        log: Ghost::assume_new(),
                    })
                    .collect();
                let Some(permit) = c::attack(&case, &copies, unit) else {
                    u.did.last_mut().unwrap().failed = Some("the gate refused it".into());
                    break 'all;
                };
                for g in &mut all {
                    g.record(Event::Sent {
                        unit,
                        procedure: k as u64,
                        owes: matches!(undo(p), Undo::Command | Undo::Reset),
                    });
                }
                permit
            };
            if !sent.contains(&k) {
                sent.push(k);
            }
            let s: Sent = h.attack(&permit, &folder, &fill(command, k), timeout);
            if o.die_after.as_deref() == Some(p.uuid.as_str()) {
                println!("  (the job is killed here)");
                std::process::exit(137);
            }
            if s.cut && !h.end(&folder) {
                for m in machines {
                    lab.gate[*m].lock().unwrap().record(Event::Cut {
                        unit,
                        procedure: k as u64,
                    });
                }
            }
            if !s.ok() {
                let d = u.did.last_mut().unwrap();
                d.failed = Some(format!(
                    "exit {}: {}",
                    s.code.map_or("-".into(), |c| c.to_string()),
                    s.err
                        .trim()
                        .lines()
                        .last()
                        .unwrap_or("")
                        .chars()
                        .take(120)
                        .collect::<String>()
                ));
                d.to = at(main);
                break 'all;
            }
        }
    }
    u.to = at(main);
    if let Some(d) = u.did.last_mut() {
        d.to = u.to;
    }
    // The way back, last first.
    for k in sent.into_iter().rev() {
        let p = &threat.procedures[j.procedures[k]];
        if !matches!(undo(p), Undo::Command) {
            continue;
        }
        let permit = lab.gate[main].lock().unwrap().clean(true, unit, k as u64);
        let Some(permit) = permit else { continue };
        let s = h.clean(&permit, &folder, &format!("bash ./cleanup-{k}.sh"), timeout);
        if s.ok() {
            for m in machines {
                lab.gate[*m].lock().unwrap().record(Event::Cleaned {
                    unit,
                    procedure: k as u64,
                });
            }
        } else {
            u.cleaned = false;
        }
    }
    if machines
        .iter()
        .any(|m| !lab.gate[*m].lock().unwrap().debts.is_empty())
    {
        u.cleaned = false;
        for m in machines {
            // A reset destroys the logs that have not left the machine: let them out first.
            u.lost |= !drained(w, lab, *m);
            if reset(&lab.hosts[*m]).is_ok() && take_lock(&lab.hosts[*m], me) {
                lab.gate[*m].lock().unwrap().record(Event::Reset);
            }
        }
    }
    for m in machines {
        if lab.gate[*m].lock().unwrap().debts.is_empty() {
            lab.hosts[*m].probe(&format!("rm -rf {folder}"));
        }
    }
    u
}
/// Waits until everything that the machine wrote so far has arrived, for `wait` at most.
fn drained(w: &Workspace, lab: &Lab, m: usize) -> bool {
    let mark = id();
    marker(&lab.hosts[m], &mark);
    let until = now() + duration(&w.simulation.simulation.wait).as_secs_f64();
    let query = serde_json::json!({"term": {"process.args": mark}});
    lab.hosts[m].machine.tenants.iter().all(|t| {
        let es = Elastic::new(&w.tenants[t]);
        loop {
            if es.search(&query, 1).is_ok_and(|r| !r.is_empty()) {
                return true;
            }
            if now() > until {
                return false;
            }
            std::thread::sleep(Duration::from_millis(500));
        }
    })
}
fn told(w: &Workspace, j: &Job, u: &Unit, start: f64) -> String {
    if let Some(s) = &u.skipped {
        return format!("  skipped: {s}\n");
    }
    let mut out = String::new();
    for d in &u.did {
        let p = w.threats[j.threat]
            .procedures
            .iter()
            .find(|p| p.uuid == d.procedure)
            .unwrap();
        out += &format!(
            "  +{:>4.0}s  {:<13} {:<44} {:.1}s  {}\n",
            d.from - start,
            w.simulation.machines[u.machines[0]].name,
            p.name,
            d.to - d.from,
            d.failed
                .as_ref()
                .map_or("sent".to_string(), |f| format!("FAILED ({f})"))
        );
    }
    if !u.cleaned {
        out += "          THE CLEANUP FAILED\n";
    }
    out
}
/// Seconds until the last marker of each machine was there, or `None`.
fn wait(
    w: &Workspace,
    lab: &Lab,
    es: &BTreeMap<&str, Elastic>,
    marks: &[String],
) -> Vec<Option<f64>> {
    let t = now();
    let most = duration(&w.simulation.simulation.wait).as_secs_f64();
    let mut out: Vec<Option<f64>> = vec![None; marks.len()];
    loop {
        for (i, m) in w.simulation.machines.iter().enumerate() {
            if out[i].is_none()
                && lab.usable[i].is_none()
                && m.tenants.iter().all(|t| {
                    es[t.as_str()]
                        .search(&serde_json::json!({"term": {"process.args": marks[i]}}), 1)
                        .is_ok_and(|r| !r.is_empty())
                })
            {
                out[i] = Some(now() - t);
            }
        }
        if out
            .iter()
            .zip(&lab.usable)
            .all(|(o, u)| o.is_some() || u.is_some())
            || now() - t > most
        {
            break;
        }
        std::thread::sleep(Duration::from_millis(500));
    }
    // As long again as the slowest took, but never past `wait`.
    let slowest = out.iter().flatten().copied().fold(0.0, f64::max);
    std::thread::sleep(Duration::from_secs_f64(
        slowest.max(1.0).min((most - (now() - t)).max(0.0)),
    ));
    out
}
/// What each machine says about itself, what the logs call it, and whether another machine carries the value too.
pub fn identify(w: &Workspace) {
    for m in &w.simulation.machines {
        let h = Host::new(m, "stdin");
        let own = h.probe("hostname; hostname -f; ip -o addr show scope global | awk '{print $4}' | cut -d/ -f1; id -un");
        println!("{}", m.name);
        if !own.ok() {
            println!("  {}", own.err.trim());
            continue;
        }
        let mark = id();
        marker(&h, &mark);
        let mut own: Vec<String> = own.out.lines().map(str::to_string).collect();
        own.dedup();
        for t in &m.tenants {
            let es = Elastic::new(&w.tenants[t]);
            let mut hit = None;
            for _ in 0..40 {
                if let Ok(r) = es.search(&serde_json::json!({"term": {"process.args": mark}}), 1) {
                    if let Some(x) = r.into_iter().next() {
                        hit = Some(x);
                        break;
                    }
                }
                std::thread::sleep(Duration::from_millis(500));
            }
            let Some(hit) = hit else {
                println!("  {t}: the marker did not arrive in 20s");
                continue;
            };
            for column in [
                "host.name",
                "host.hostname",
                "host.ip",
                "user.name",
                "agent.name",
            ] {
                for v in values(&hit, column) {
                    let others = es.post(&format!("/{}/_search", es.tenant.index), &serde_json::json!({"size": 0, "query": {"bool": {"filter": [{"term": {column: v}}], "must_not": [{"term": {"host.name": values(&hit, "host.name")[0]}}]}}, "aggs": {"h": {"terms": {"field": "host.name"}}}}));
                    let others: Vec<String> = others
                        .ok()
                        .map(|a| {
                            a["aggregations"]["h"]["buckets"]
                                .as_array()
                                .unwrap()
                                .iter()
                                .map(|b| b["key"].as_str().unwrap().to_string())
                                .collect()
                        })
                        .unwrap_or_default();
                    let says = own.iter().any(|o| o.eq_ignore_ascii_case(&v));
                    let verdict = if !others.is_empty() {
                        format!("NOT written: also {}", others.join(", "))
                    } else if says {
                        "written".into()
                    } else {
                        "printed only: the machine does not call itself that".into()
                    };
                    println!(
                        "  {t}  {column:<14} {v:<28} {verdict}{}",
                        if m.seen_as.iter().any(|s| s.eq_ignore_ascii_case(&v)) {
                            "  (in seen_as)"
                        } else {
                            ""
                        }
                    );
                }
            }
        }
        h.close();
    }
}

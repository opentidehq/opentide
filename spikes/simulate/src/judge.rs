//! Runs the rules' queries over the windows that their schedules would have read, and says what each result is.
use crate::config::{Rule, Workspace, duration};
use crate::contracts::{self as c, Bare, Count, Facts, Logs, Outcome, Said, Verdict, Window};
use crate::elastic::{Elastic, Read, values};
use crate::night::{Lab, Unit, claims, gap};
use crate::range;
use serde_json::{Value, json};
use std::collections::BTreeMap;

struct Target<'a> {
    rule: &'a Rule,
    unit: &'a Unit,
    runs: Vec<&'a str>,
    from: f64,
    to: f64,
}

fn time(row: &Value) -> Option<f64> {
    let e = row
        .get("events")
        .and_then(Value::as_array)
        .and_then(|e| e.last())
        .unwrap_or(row);
    values(e, "@timestamp").first().and_then(|s| parse(s))
}
/// `2026-12-24T10:00:00.123Z`, without a crate.
fn parse(s: &str) -> Option<f64> {
    let n = |a: usize, b: usize| s.get(a..b)?.parse::<i64>().ok();
    let (y, m, d) = (n(0, 4)?, n(5, 7)?, n(8, 10)?);
    let (y2, m2) = if m <= 2 { (y - 1, m + 9) } else { (y, m - 3) };
    let days = 365 * y2 + y2 / 4 - y2 / 100 + y2 / 400 + (m2 * 306 + 5) / 10 + d - 1 - 719_468;
    Some(
        (days * 86400 + n(11, 13)? * 3600 + n(14, 16)? * 60 + n(17, 19)?) as f64
            + s.get(19..)
                .and_then(|f| f.trim_end_matches('Z').parse::<f64>().ok())
                .unwrap_or(0.0),
    )
}
impl Target<'_> {
    fn tie(&self, w: &Workspace, row: &Value) -> u8 {
        let text = row.to_string();
        if self.runs.iter().any(|r| text.contains(r)) {
            2
        } else {
            u8::from(
                self.unit
                    .machines
                    .iter()
                    .any(|m| range::names(row, self.rule, &w.simulation.machines[*m])),
            )
        }
    }
    /// The matches that belong to the attack's minutes.
    fn count(&self, w: &Workspace, es: &Elastic, rows: &[Value], read: &Read) -> Count {
        let mut n = Count {
            by_run_id: 0,
            by_machine: 0,
            untied: 0,
        };
        let mut only: Option<Vec<u8>> = None;
        for r in rows {
            let tie = self.tie(w, r);
            let inside = match time(r) {
                Some(t) => t >= self.from && t <= self.to,
                // A match without a time counts when the minutes alone give one with the same tie.
                None => only
                    .get_or_insert_with(|| {
                        es.rule(
                            self.rule,
                            &Read {
                                from: self.from.max(read.from),
                                to: self.to.min(read.to),
                                ..read.clone()
                            },
                        )
                        .rows
                        .iter()
                        .map(|r| self.tie(w, r))
                        .collect()
                    })
                    .contains(&tie),
            };
            if inside {
                match tie {
                    2 => n.by_run_id += 1,
                    1 => n.by_machine += 1,
                    _ => n.untied += 1,
                }
            }
        }
        n
    }
}
pub fn judge(
    w: &Workspace,
    lab: &Lab,
    units: &[Unit],
    es: &BTreeMap<&str, Elastic>,
    arrived: &[Option<f64>],
    left: &[String],
    dirty: bool,
) -> (i32, Value) {
    let ms = &w.simulation.machines;
    let mut said = vec![];
    let mut lines: Vec<Value> = vec![];
    println!("\nResults");
    for u in units {
        let threat = &w.threats[u.threat];
        if let Some(why) = &u.skipped {
            println!("  Did not run       {}: {why}", threat.name);
            said.push(Said {
                result: Verdict::DidNotRun,
                known: false,
            });
            continue;
        }
        let mut correlated: Vec<&str> = vec![];
        for d in &u.did {
            let p = threat
                .procedures
                .iter()
                .find(|p| p.uuid == d.procedure)
                .unwrap();
            println!("  {}  ({}, {})", p.name, ms[u.machines[0]].name, d.run);
            // Traces, whatever the rules say.
            let mut missing = false;
            if d.failed.is_none() {
                for s in &p.steps {
                    for t in &s.traces {
                        let m = s.machine.as_ref().map_or(u.machines[0], |l| {
                            *u.machines[1..]
                                .iter()
                                .find(|m| ms[**m].labels.contains(l))
                                .unwrap_or(&u.machines[0])
                        });
                        let e = &es[ms[m].tenants[0].as_str()];
                        let slack = 1.0;
                        // Each machine writes by its own clock, and `d` is in the main machine's time.
                        let skew = lab.clock[m] - lab.clock[u.machines[0]];
                        let found = e.search(&json!({"bool": {"filter": [Elastic::lucene(&t.find), {"term": {"host.name": {"value": ms[m].name, "case_insensitive": true}}}, {"range": {"@timestamp": {"gte": ((d.from + skew - slack) * 1000.0) as i64, "lte": ((d.to + skew + slack) * 1000.0) as i64, "format": "epoch_millis"}}}]}}), 5);
                        let n = found.map_or(0, |f| f.len());
                        if n == 0 {
                            missing = true;
                        }
                        println!(
                            "      trace  {:<34} {}",
                            t.log,
                            if n > 0 {
                                format!("arrived on {}", ms[m].name)
                            } else {
                                format!("NOT SEEN on {}", ms[m].name)
                            }
                        );
                    }
                }
            }
            let rules = claims(w, &d.procedure);
            if rules.is_empty() {
                println!("      Not covered");
            }
            for r in rules {
                if r.correlates {
                    if correlated.contains(&r.uuid.as_str()) {
                        continue;
                    }
                    correlated.push(&r.uuid);
                }
                let i = u.machines[0];
                let t = if r.correlates {
                    Target {
                        rule: r,
                        unit: u,
                        runs: u.did.iter().map(|d| d.run.as_str()).collect(),
                        from: u.from,
                        to: u.to,
                    }
                } else {
                    Target {
                        rule: r,
                        unit: u,
                        runs: vec![&d.run],
                        from: d.from,
                        to: d.to,
                    }
                };
                // A match may carry the time of any machine that was touched.
                let skews: Vec<f64> = u
                    .machines
                    .iter()
                    .map(|m| lab.clock[*m] - lab.clock[i])
                    .collect();
                let t = Target {
                    from: t.from + skews.iter().copied().fold(0.0, f64::min),
                    to: t.to + skews.iter().copied().fold(0.0, f64::max),
                    ..t
                };
                let failed = if r.correlates {
                    u.did.iter().find_map(|d| d.failed.clone())
                } else {
                    d.failed.clone()
                };
                let e = &es[r.tenant.as_str()];
                let own: Vec<Value> = r.exclusions.iter().map(|x| Elastic::lucene(x)).collect();
                let (every, back) = (
                    duration(&r.schedule.every).as_secs_f64(),
                    duration(&r.schedule.lookback).as_secs_f64(),
                );
                // The quiet run: did the rule match this machine before anything was attacked?
                let q = e.rule(
                    r,
                    &Read {
                        from: lab.signed_in[i].min(lab.first_marker[i] - back),
                        to: lab.first_marker[i],
                        arrived_by: None,
                        without: own.clone(),
                    },
                );
                let quiet = if q.complete {
                    Some(
                        q.rows
                            .iter()
                            .any(|x| u.machines.iter().any(|m| range::names(x, r, &ms[*m]))),
                    )
                } else {
                    None
                };
                // Every window that the schedule could have read, for six start times within one interval.
                const PHASES: usize = 6;
                let others: Vec<(f64, f64)> = units
                    .iter()
                    .filter(|o| {
                        !std::ptr::eq(*o, u)
                            && o.skipped.is_none()
                            && o.did.iter().any(|d| r.implements.contains(&d.procedure))
                            && (r.wide || o.machines.iter().any(|m| u.machines.contains(m)))
                    })
                    .map(|o| (o.from, o.to))
                    .collect();
                let (mut windows, mut phases, mut error) = (vec![], 0, None);
                if failed.is_none() {
                    for ph in 0..PHASES {
                        let mut look =
                            ((t.from / every).floor() + ph as f64 / PHASES as f64) * every;
                        if look <= t.from {
                            look += every;
                        }
                        let mut hit = false;
                        while look - back <= t.to {
                            let read = Read {
                                from: look - back,
                                to: look,
                                arrived_by: None,
                                without: own.clone(),
                            };
                            let a = e.rule(r, &read);
                            if a.error.is_some() {
                                error = a.error.clone();
                            }
                            let count = t.count(w, e, &a.rows, &read);
                            let then = if a.rows.is_empty() {
                                Some(Count {
                                    by_run_id: 0,
                                    by_machine: 0,
                                    untied: 0,
                                })
                            } else {
                                let read = Read {
                                    arrived_by: Some(look),
                                    ..read
                                };
                                let b = e.rule(r, &read);
                                Some(t.count(w, e, &b.rows, &read))
                            };
                            let alone = r.judges == "event"
                                || !others
                                    .iter()
                                    .any(|(f, to)| *to >= look - back && *f <= look);
                            let win = Window {
                                complete: a.complete,
                                now: count,
                                then,
                                alone,
                            };
                            let good = |c: &Count| {
                                c.by_run_id > 0
                                    || (c.by_machine > 0 && alone && quiet == Some(false))
                            };
                            hit |= good(&win.now) && win.then.as_ref().is_some_and(good);
                            windows.push(win);
                            look += every;
                        }
                        phases += usize::from(hit);
                    }
                }
                let read = Read {
                    from: t.from - back,
                    to: t.to + 1.0,
                    arrived_by: None,
                    without: vec![],
                };
                let (b, bq) = if own.is_empty() {
                    (e.rule(r, &read), quiet)
                } else {
                    let q = e.rule(
                        r,
                        &Read {
                            from: lab.signed_in[i].min(lab.first_marker[i] - back),
                            to: lab.first_marker[i],
                            arrived_by: None,
                            without: vec![],
                        },
                    );
                    (
                        e.rule(r, &read),
                        if q.complete {
                            Some(q.rows.iter().any(|x| range::names(x, r, &ms[i])))
                        } else {
                            None
                        },
                    )
                };
                let bare = Bare {
                    complete: b.complete,
                    found: t.count(w, e, &b.rows, &read),
                    alone: r.judges == "event" || others.is_empty(),
                    quiet: bq,
                };
                let logs = if u.lost {
                    Logs::Unknown
                } else if arrived[i].is_some() {
                    Logs::Arrived
                } else {
                    match e.search(&json!({"bool": {"filter": [{"term": {"host.name": ms[i].name}}, {"range": {"@timestamp": {"gte": (t.from * 1000.0) as i64, "format": "epoch_millis"}}}]}}), 1) { Ok(r) if r.is_empty() => Logs::NoneArrived, _ => Logs::Unknown }
                };
                let facts = Facts {
                    run: if failed.is_some() {
                        c::Run::Failed
                    } else {
                        c::Run::Done
                    },
                    logs,
                    trace_missing: missing,
                    quiet,
                    windows,
                    bare,
                };
                let v = c::verdict(&facts);
                let word = match v {
                    Verdict::Caught => "Caught",
                    Verdict::TooLate => "Too late",
                    Verdict::Excluded => "Excluded",
                    Verdict::NotProven => "Not proven",
                    Verdict::Unclear => "Unclear",
                    Verdict::Missed => "Missed",
                    Verdict::TraceNotSeen => "Trace not seen",
                    Verdict::NoLogs => "No logs",
                    Verdict::DidNotRun => "Did not run",
                    Verdict::CannotCheck => "Cannot check",
                };
                let mut why = String::new();
                if v == Verdict::Caught {
                    why = format!("at {phases} of {PHASES} start times");
                    let by = facts.windows.iter().any(|w| w.now.by_run_id > 0);
                    why += if by {
                        ", by the run's id"
                    } else {
                        ", by the machine"
                    };
                }
                if v == Verdict::NotProven && quiet == Some(true) {
                    why = "it also matched before the attack".into();
                }
                if let Some(f) = &failed {
                    why = f.clone();
                }
                if let Some(x) = error {
                    why = x;
                }
                println!(
                    "      {word:<15} {}{}",
                    r.name,
                    if why.is_empty() {
                        String::new()
                    } else {
                        format!("  ({why})")
                    }
                );
                lines.push(json!({"threat": threat.uuid, "procedure": if r.correlates { Value::Null } else { json!(d.procedure) }, "rule": r.uuid, "rule_name": r.name, "tenant": r.tenant, "machine": ms[i].name, "run": d.run,
                    "result": word, "why": why, "windows": {"caught": phases, "total": PHASES}, "from": t.from, "to": t.to, "quiet": quiet, "gap": gap(r)}));
                said.push(Said {
                    result: v,
                    known: false,
                });
            }
        }
    }
    let nothing = units.iter().all(|u| u.skipped.is_some());
    let mut o = c::outcome(&said, nothing);
    // A machine that still owes a cleanup never passes. The proved contract does not know about it yet.
    if dirty && o == Outcome::Passed {
        o = Outcome::Incomplete;
    }
    let (code, word) = match o {
        Outcome::Passed => (0, "passed"),
        Outcome::Failed => (1, "simulation_failed"),
        Outcome::Incomplete => (1, "simulation_incomplete"),
    };
    println!("\n{word}");
    (
        code,
        json!({"outcome": word, "results": lines, "left_out": left}),
    )
}

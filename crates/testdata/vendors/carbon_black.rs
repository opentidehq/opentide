//! A Carbon Black Cloud organisation: watchlists, and the reports they list.
//! Each report holds query IOCs under ids its writer chooses.
//!
//! Written from the specification, `specs/platforms/carbon-black-cloud-1.0.md`
//! ("Deploy", "Pull-request staging", "Drift read-back"), and the stand-in the
//! recordings were made with, `tests/cassettes/carbon_black/tenant.py`. No
//! answer of a real console is recorded. What neither says is marked
//! *assumed*.
//!
//! - *Assumed*: a `PUT` of a report or a watchlist replaces it, keeping its id.
//! - *Assumed*, as the stand-in does it: a deleted report leaves every
//!   watchlist's `report_ids` (the specification says it is not verified).
//! - *Assumed*: two reports may have one title.
//! - *Assumed*, as the stand-in does it: the body of a `404`, which names the
//!   report (the specification says it is not verified).
//!
//! **A rule, for the model,** is a report the watchlist lists. Its id is its
//! first IOC's, which is what opentide addresses it by (the report's own id is
//! in no deployment state), and a second report of that IOC has the report's
//! id after it. [`Remote::body`] has no `timestamp`, which each write stamps.
//!
//! **Held in part.** A report no watchlist lists runs nothing and no deploy
//! reads it ("A report the watchlist does not list is one no later deploy
//! finds"), so it is not in [`Vendor::rules`]. A create whose answer is lost
//! leaves one behind.

use std::collections::BTreeMap;

use serde_json::{Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const VENDOR: &str = "Carbon Black Cloud organisation";
const ROOT: &str = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01/";
const WATCHLIST: &str = "wl-1";

/// One Carbon Black Cloud organisation, with its watchlist `opentide`.
pub struct CarbonBlack {
    watchlist: Value,
    /// The reports, by the number each was made with.
    reports: BTreeMap<u64, Value>,
    made: u64,
}

impl Default for CarbonBlack {
    fn default() -> Self {
        Self {
            watchlist: json!({"id": WATCHLIST, "name": "opentide",
                "description": "opentide detections", "timestamp": 1_790_000_000,
                "last_update": 1_790_000_000, "report_ids": [], "classifier": null,
                "alerts_enabled": true, "tags_enabled": true}),
            reports: BTreeMap::new(),
            made: 0,
        }
    }
}

fn not_found(message: &str) -> Reply {
    Reply::json(404, &json!({"error_code": "NOT_FOUND", "message": message}))
}

impl CarbonBlack {
    fn listed(&self) -> Vec<String> {
        let ids = self.watchlist["report_ids"].as_array();
        let ids = ids.into_iter().flatten().filter_map(Value::as_str);
        ids.map(str::to_owned).collect()
    }

    fn add(&mut self, mut report: Value) -> Value {
        self.made += 1;
        report["id"] = json!(format!("report-{}", self.made));
        self.reports.insert(self.made, report.clone());
        report
    }

    fn remove(&mut self, number: u64) {
        let id = json!(format!("report-{number}"));
        self.reports.remove(&number);
        if let Some(ids) = self.watchlist["report_ids"].as_array_mut() {
            ids.retain(|held| *held != id);
        }
    }

    fn report(&mut self, id: &str, asked: &Asked) -> Reply {
        let number = id.strip_prefix("report-").and_then(|it| it.parse().ok());
        let Some(number) = number.filter(|it| self.reports.contains_key(it)) else {
            return not_found(&format!("report {id} not found"));
        };
        match asked.method.as_str() {
            "GET" => Reply::json(200, &self.reports[&number]),
            "PUT" => {
                let mut report = asked.json();
                report["id"] = json!(id);
                self.reports.insert(number, report);
                Reply::json(200, &self.reports[&number])
            }
            "DELETE" => {
                self.remove(number);
                Reply {
                    status: 204,
                    body: String::new(),
                }
            }
            _ => unmodelled(VENDOR, asked),
        }
    }

    /// Each report with the id the model knows it by.
    fn named(&self) -> Vec<(String, u64)> {
        let mut named: Vec<(String, u64)> = Vec::new();
        let listed = self.listed();
        for (&number, report) in &self.reports {
            if !listed.contains(&format!("report-{number}")) {
                continue;
            }
            let ioc = report["iocs_v2"][0]["id"].as_str().unwrap_or_default();
            let taken = named.iter().any(|(id, _)| id == ioc);
            let id = if taken {
                format!("{ioc}#{number}")
            } else {
                ioc.to_owned()
            };
            named.push((id, number));
        }
        named
    }
}

impl Vendor for CarbonBlack {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let path = asked.path.strip_prefix(ROOT);
        let Some(path) = path.filter(|_| asked.query.is_empty()) else {
            unmodelled(VENDOR, asked);
        };
        let method = asked.method.as_str();
        match (method, path.split_once('/')) {
            ("GET", None) if path == "watchlists" => {
                Reply::json(200, &json!({"results": [self.watchlist]}))
            }
            ("POST", None) if path == "reports" => Reply::json(200, &self.add(asked.json())),
            ("PUT", Some(("watchlists", WATCHLIST))) => {
                let mut sent = asked.json();
                sent["id"] = json!(WATCHLIST);
                self.watchlist = sent;
                Reply::json(200, &self.watchlist)
            }
            (_, Some(("reports", id))) if !id.contains('/') => self.report(id, asked),
            _ => unmodelled(VENDOR, asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.named()
            .into_iter()
            .map(|(id, number)| {
                let mut body = self.reports[&number].clone();
                let marker = body["iocs_v2"][0]["id"].as_str().map(str::to_owned);
                let name = body["title"].as_str().unwrap_or_default().to_owned();
                if let Some(members) = body.as_object_mut() {
                    members.remove("id");
                    members.remove("timestamp");
                }
                Remote {
                    id,
                    marker,
                    name,
                    enabled: true,
                    body,
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let ioc = format!("person-{}", self.made + 1);
        let report = self.add(json!({"title": name, "description": "Made in the console",
            "severity": 3, "tags": [], "timestamp": 1_790_000_000,
            "iocs_v2": [{"id": ioc, "match_type": "query",
                "values": ["process_name:person.exe"]}]}));
        if let Some(ids) = self.watchlist["report_ids"].as_array_mut() {
            ids.push(report["id"].clone());
        }
        Some(ioc)
    }

    fn person_deletes(&mut self, id: &str) {
        let held = self.named().into_iter().find(|(held, _)| held == id);
        if let Some((_, number)) = held {
            self.remove(number);
        }
    }
}

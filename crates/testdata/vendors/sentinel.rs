//! A Microsoft Sentinel workspace: the analytics rules of ARM's `alertRules`,
//! each under the id its client gives it.
//!
//! Written from the specification, `specs/platforms/sentinel-1.0.md`
//! ("Deploy", "Not found", "Drift read-back"), and the stand-in the recordings
//! were made with, `tests/cassettes/sentinel/tenant.py`: a `PUT` replaces the
//! whole rule (`201` new, `200` held), a `DELETE` of a rule the workspace does
//! not hold is a `204`, and its `GET` is Sentinel's `NotFound`. Two rules may
//! have one display name, as that stand-in's workspace `extract` does.
//!
//! - *Assumed*: the `etag` changes with each write, and `lastModifiedUtc` is
//!   written by ARM.
//! - *Assumed*: a `PUT` without `If-Match` replaces what is held.
//!
//! **Held in part.** ARM answers durations in its own form and fills in a
//! trigger a rule did not send: nothing of the model reads those back.
//! [`Remote::body`] is the rule as sent, without `enabled`.

use serde_json::{Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const VENDOR: &str = "Microsoft Sentinel workspace";
const RULES: &str = "/providers/Microsoft.SecurityInsights/alertRules/";

struct Rule {
    id: String,
    /// What it was sent: its `kind` and `properties`.
    sent: Value,
    version: u64,
}

impl Rule {
    /// As a `GET` of *path* answers it: with the members ARM writes itself.
    fn answered(&self, path: &str) -> Value {
        let mut answer = self.sent.clone();
        answer["id"] = json!(path);
        answer["name"] = json!(self.id);
        answer["type"] = json!("Microsoft.SecurityInsights/alertRules");
        answer["etag"] = json!(format!("\"{}\"", self.version));
        answer["properties"]["lastModifiedUtc"] = json!("2026-11-02T08:15:00Z");
        answer
    }
}

/// One Microsoft Sentinel workspace.
#[derive(Default)]
pub struct Sentinel {
    rules: Vec<Rule>,
    made: u64,
    writes: u64,
}

impl Vendor for Sentinel {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let id = asked.path.split_once(RULES).map(|(_, id)| id);
        let Some(id) = id.filter(|id| !id.is_empty() && !id.contains('/')) else {
            unmodelled(VENDOR, asked);
        };
        if asked.query("api-version").is_none() || asked.query.len() != 1 {
            unmodelled(VENDOR, asked);
        }
        let position = self.rules.iter().position(|rule| rule.id == id);
        match (asked.method.as_str(), position) {
            ("GET", Some(position)) => {
                Reply::json(200, &self.rules[position].answered(&asked.path))
            }
            ("GET", None) => Reply::json(
                404,
                &json!({"error": {"code": "NotFound",
                    "message": format!("Alert rule with id '{id}' was not found.")}}),
            ),
            ("PUT", position) => {
                self.writes += 1;
                let rule = Rule {
                    id: id.to_owned(),
                    sent: asked.json(),
                    version: self.writes,
                };
                let answer = rule.answered(&asked.path);
                if let Some(position) = position {
                    self.rules[position] = rule;
                    Reply::json(200, &answer)
                } else {
                    self.rules.push(rule);
                    Reply::json(201, &answer)
                }
            }
            ("DELETE", position) => {
                if let Some(position) = position {
                    self.rules.remove(position);
                }
                Reply {
                    status: if position.is_some() { 200 } else { 204 },
                    body: String::new(),
                }
            }
            _ => unmodelled(VENDOR, asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut body = rule.sent.clone();
                let properties = body["properties"].as_object_mut();
                let enabled = properties.and_then(|it| it.remove("enabled"));
                Remote {
                    id: rule.id.clone(),
                    // It carries none: its id is all that says whose it is.
                    marker: Some(rule.id.clone()),
                    name: body["properties"]["displayName"]
                        .as_str()
                        .unwrap_or_default()
                        .to_owned(),
                    enabled: enabled == Some(json!(true)),
                    body,
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        self.made += 1;
        let id = format!("7c1f0a52-0000-4000-9000-{:012}", self.made);
        self.rules.push(Rule {
            id: id.clone(),
            sent: json!({"kind": "Scheduled", "properties": {"displayName": name,
                "enabled": true, "query": "SecurityEvent | take 1", "severity": "Low"}}),
            version: 0,
        });
        Some(id)
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

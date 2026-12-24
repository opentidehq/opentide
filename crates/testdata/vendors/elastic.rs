//! An Elastic Security space: detection rules under the `rule_id` each was
//! sent with.
//!
//! From `tests/cassettes/elastic/tenant.py` and `deploy.json`, and from the
//! specifications: `specs/platforms/elastic-1.0.md` ("Deploy", "Drift",
//! "Pull-request staging") and
//! `fixtures/drift/elastic/held/as_kibana_answers.json`.
//!
//! A replace (`PUT`) keeps nothing of the rule but Kibana's own members: a
//! member it leaves out goes back to Kibana's default.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

/// The rules' path, under the space's prefix.
const RULES: &str = "/api/detection_engine/rules";

struct Rule {
    /// Kibana's own id, a new one for each create.
    kibana_id: u64,
    revision: u64,
    /// What it was last sent.
    sent: Map<String, Value>,
}

impl Rule {
    fn text(&self, name: &str) -> &str {
        self.sent
            .get(name)
            .and_then(Value::as_str)
            .unwrap_or_default()
    }

    /// The rule as Kibana keeps it: what it was sent over Kibana's defaults.
    fn kept(&self) -> Value {
        let mut kept = json!({
            "max_signals": 100,
            "actions": [],
            "exceptions_list": [],
            "required_fields": [],
            "related_integrations": [],
            "risk_score_mapping": [],
            "severity_mapping": [],
            "threat": [],
            "tags": [],
            "author": [],
            "false_positives": [],
            "references": [],
            "setup": "",
        });
        for (name, value) in &self.sent {
            kept[name.as_str()] = value.clone();
        }
        kept
    }

    /// The rule as Kibana answers it, with the members Kibana writes itself.
    fn answered(&self) -> Value {
        let mut answer = self.kept();
        for (name, value) in [
            ("id", json!(format!("kb-{}", self.kibana_id))),
            ("created_at", json!("2026-01-01T00:00:00Z")),
            ("created_by", json!("elastic")),
            ("updated_at", json!("2026-12-01T00:00:00Z")),
            ("updated_by", json!("elastic")),
            ("revision", json!(self.revision)),
            ("version", json!(1)),
            ("immutable", json!(false)),
            ("rule_source", json!({"type": "internal"})),
        ] {
            answer[name] = value;
        }
        answer
    }
}

/// One Kibana space.
#[derive(Default)]
pub struct Elastic {
    rules: Vec<Rule>,
    made: u64,
}

impl Elastic {
    fn position(&self, rule_id: &str) -> Option<usize> {
        self.rules
            .iter()
            .position(|rule| rule.text("rule_id") == rule_id)
    }

    fn create(&mut self, sent: Map<String, Value>) -> Reply {
        let rule_id = sent["rule_id"].as_str().unwrap_or_default();
        if self.position(rule_id).is_some() {
            let message = format!("rule_id: \"{rule_id}\" already exists");
            return Reply::json(409, &json!({"message": message, "status_code": 409}));
        }
        self.made += 1;
        self.rules.push(Rule {
            kibana_id: self.made,
            revision: 0,
            sent,
        });
        let rule = self.rules.last().expect("a rule was just added");
        Reply::json(200, &rule.answered())
    }

    fn replace(&mut self, position: usize, asked: &Asked) -> Reply {
        let rule = &mut self.rules[position];
        let sent = body(asked);
        if sent.get("type") != rule.sent.get("type") {
            unmodelled("Kibana (a PUT cannot change a rule's type)", asked);
        }
        rule.sent = sent;
        rule.revision += 1;
        Reply::json(200, &rule.answered())
    }
}

fn body(asked: &Asked) -> Map<String, Value> {
    match asked.json() {
        Value::Object(body) if body.contains_key("rule_id") => body,
        _ => unmodelled("Kibana", asked),
    }
}

impl Vendor for Elastic {
    fn answer(&mut self, asked: &Asked) -> Reply {
        if !asked.path.ends_with(RULES) {
            unmodelled("Kibana", asked);
        }
        if asked.method == "POST" {
            return self.create(body(asked));
        }
        let Some(rule_id) = asked.query("rule_id") else {
            unmodelled("Kibana", asked);
        };
        let Some(position) = self.position(rule_id) else {
            let message = format!("rule_id: \"{rule_id}\" not found");
            return Reply::json(404, &json!({"message": message, "status_code": 404}));
        };
        match asked.method.as_str() {
            "GET" => Reply::json(200, &self.rules[position].answered()),
            "PUT" => self.replace(position, asked),
            "DELETE" => Reply::json(200, &self.rules.remove(position).answered()),
            _ => unmodelled("Kibana", asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let ours = rule.sent.get("tags").and_then(Value::as_array);
                let ours = ours.is_some_and(|tags| tags.contains(&"opentide".into()));
                let mut body = rule.kept();
                body.as_object_mut().expect("an object").remove("enabled");
                Remote {
                    id: rule.text("rule_id").to_owned(),
                    marker: ours.then(|| rule.text("rule_id").to_owned()),
                    name: rule.text("name").to_owned(),
                    enabled: rule.sent.get("enabled") == Some(&Value::Bool(true)),
                    body,
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let rule_id = format!("made-by-hand-{}", self.made + 1);
        let sent = json!({"rule_id": rule_id, "type": "query", "language": "kuery",
            "name": name, "description": "Made by hand.", "enabled": true,
            "severity": "low", "risk_score": 21, "query": "process.name : *",
            "index": ["logs-*"], "interval": "5m", "from": "now-6m", "to": "now"});
        self.create(sent.as_object().expect("an object").clone());
        Some(rule_id)
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.text("rule_id") != id);
    }
}

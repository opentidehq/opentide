//! An Exabeam New-Scale tenant: correlation rules under ids it gives.
//!
//! There is no recording of Exabeam. This is written from the specification,
//! `specs/platforms/exabeam-1.0.md` ("Deploy", "Name and description", "Drift
//! read-back", "Pull-request staging"), and from
//! `fixtures/drift/exabeam/held/as_exabeam_answers.json`, which is itself
//! synthetic: the member names are Exabeam's OpenAPI definition's, the values
//! invented. What neither says is marked *assumed*.
//!
//! - *Assumed*: a `DELETE` removes a rule that is enabled. Exabeam's console
//!   guide says "You can only delete rules in Disabled status"; no page says
//!   what the API answers to a `DELETE` of an enabled rule.
//! - *Assumed*: the API takes two rules of one name.
//! - *Assumed*: a `PUT` replaces the whole rule, `scheduleConfig` included.
//! - *Assumed*: the listing is one array of every rule, each with its
//!   `description` whole, and `nameContains` ignores case.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const RULES: &str = "/correlation-rules/v2/rules";
const VENDOR: &str = "Exabeam tenant";

struct Rule {
    id: String,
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

    /// The `RuleDetail` a read answers.
    fn answered(&self) -> Value {
        let mut answer = Value::Object(self.sent.clone());
        for (name, value) in [
            ("id", json!(self.id)),
            // *Assumed*: every value below; the fixture invents them too.
            ("type", json!("custom")),
            ("author", json!("api-client")),
            ("lastModifier", json!("api-client")),
            ("createdAt", json!("2026-11-02T08:15:00Z")),
            ("updatedAt", json!("2026-11-02T08:15:00Z")),
            ("lastTriggeredAt", Value::Null),
            ("timesTriggered", json!(0)),
            ("timesSuppressed", json!(0)),
            ("autoDisabled", json!(false)),
        ] {
            answer[name] = value;
        }
        answer
    }

    /// The uuid of the last line of its description, `opentide: <uuid>`.
    fn marker(&self) -> Option<String> {
        let mut lines = self.text("description").lines().rev();
        let last = lines.find(|line| !line.trim().is_empty())?;
        Some(last.trim().strip_prefix("opentide: ")?.to_owned())
    }
}

/// One Exabeam tenant.
#[derive(Default)]
pub struct Exabeam {
    rules: Vec<Rule>,
    made: u64,
}

impl Exabeam {
    fn create(&mut self, sent: Map<String, Value>) -> &Rule {
        self.made += 1;
        self.rules.push(Rule {
            id: format!("016dbc1d-a727-43df-a143-{:012x}", self.made),
            sent,
        });
        self.rules.last().expect("a rule was just added")
    }

    /// `GET` of the rules, filtered by `nameContains` when it names one.
    fn list(&self, asked: &Asked) -> Reply {
        if asked.query.iter().any(|(name, _)| name != "nameContains") {
            unmodelled(VENDOR, asked);
        }
        let wanted = asked
            .query("nameContains")
            .unwrap_or_default()
            .to_lowercase();
        let named = self
            .rules
            .iter()
            .filter(|rule| rule.text("name").to_lowercase().contains(&wanted));
        Reply::json(200, &named.map(Rule::answered).collect())
    }

    /// `GET`, `PUT` or `DELETE` of the rule *id*.
    fn one(&mut self, id: &str, asked: &Asked) -> Reply {
        let Some(position) = self.rules.iter().position(|rule| rule.id == id) else {
            // *Assumed*: the body. The specification says only that a `404`
            // for a missing rule names its id in `errors[]`.
            let message = format!("Correlation rule {id} was not found");
            let errors = json!({"errors": [{"code": "NOT_FOUND", "message": message}]});
            return Reply::json(404, &errors);
        };
        match asked.method.as_str() {
            "GET" => Reply::json(200, &self.rules[position].answered()),
            "PUT" => {
                self.rules[position].sent = body(asked);
                Reply::json(200, &self.rules[position].answered())
            }
            // *Assumed*: the answer's status and empty body.
            "DELETE" => {
                self.rules.remove(position);
                Reply {
                    status: 204,
                    body: String::new(),
                }
            }
            _ => unmodelled(VENDOR, asked),
        }
    }
}

/// The rule a write holds: a whole one.
fn body(asked: &Asked) -> Map<String, Value> {
    match asked.json() {
        Value::Object(sent)
            if ["name", "description", "enabled", "sequencesConfig"]
                .iter()
                .all(|member| sent.contains_key(*member)) =>
        {
            sent
        }
        _ => unmodelled(VENDOR, asked),
    }
}

impl Vendor for Exabeam {
    fn answer(&mut self, asked: &Asked) -> Reply {
        if asked.path == "/auth/v1/token" {
            let sent = asked.json();
            if asked.method != "POST" || sent["grant_type"] != "client_credentials" {
                unmodelled(VENDOR, asked);
            }
            // *Assumed*: every member but `access_token`.
            let token = json!({"access_token": "a-token", "token_type": "Bearer",
                "expires_in": 14400});
            return Reply::json(200, &token);
        }
        match (asked.method.as_str(), asked.path.strip_prefix(RULES)) {
            ("GET", Some("")) => self.list(asked),
            ("POST", Some("")) => Reply::json(201, &self.create(body(asked)).answered()),
            (_, Some(rest)) => match rest.strip_prefix('/') {
                Some(id) if !id.contains('/') => self.one(id, asked),
                _ => unmodelled(VENDOR, asked),
            },
            (_, None) => unmodelled(VENDOR, asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut body = rule.sent.clone();
                body.remove("enabled");
                Remote {
                    id: rule.id.clone(),
                    marker: rule.marker(),
                    name: rule.text("name").to_owned(),
                    enabled: rule.sent.get("enabled") == Some(&Value::Bool(true)),
                    body: Value::Object(body),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let sent = json!({"name": name, "description": "Made by hand.", "severity": "low",
            "enabled": true, "testMode": false, "sequencesConfig": {"sequences": [
                {"query": "user:\"a\"", "condition": {"triggerOnAnyMatch": true}}]}});
        let sent = sent.as_object().expect("an object").clone();
        Some(self.create(sent).id.clone())
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

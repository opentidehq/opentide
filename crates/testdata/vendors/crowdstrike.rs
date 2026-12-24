//! A CrowdStrike Falcon tenant: correlation rules under ids it gives.
//!
//! From `tests/cassettes/crowdstrike/tenant.py` and `deploy.json` (paths,
//! envelopes, a create's `201` token and `200` rule, a delete's `404`),
//! `specs/platforms/crowdstrike-1.0.md` in opentidehq/specifications
//! ("Deploy", "Pull-request staging", "Drift read-back"), and CrowdStrike's
//! public client and Terraform provider
//! (<https://github.com/CrowdStrike/terraform-provider-crowdstrike/blob/main/internal/correlation_rules/correlation_rule_resource.go>,
//! <https://github.com/CrowdStrike/gofalcon/blob/main/falcon/models/correlationrulesapi_rule_v1.go>):
//! a rule has a `rule_id` that stays, and an `id` that names its version and
//! changes on every `PATCH`; a read of a rule it does not hold is a `200`
//! with a `404` in `errors`. What none says is marked "assumed".
//!
//! Two of its habits that a mock tends to leave out:
//!
//! - a `PATCH` that leaves a member out keeps it, a bound of `operation`
//!   included;
//! - the `id` a read answers after an update is not the one a create answered.
//!
//! It holds the model's [`Remote`] whole. It plays no query jobs, no delete
//! that runs in the background (a rule `deleting`), no refused query and no
//! `429`.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const TOKEN: &str = "/oauth2/token";
const RULES: &str = "/correlation-rules/entities/rules/v1";
const RULE_IDS: &str = "/correlation-rules/queries/rules/v1";

struct Rule {
    stable: String,
    version: u64,
    /// Every member it holds that a write named.
    held: Map<String, Value>,
}

impl Rule {
    /// The `id` of its current version. Assumed: the first version's is the
    /// `rule_id`, as the Terraform provider keeps the create's `id` and reads,
    /// updates and deletes the rule by it ever after.
    fn id(&self) -> String {
        match self.version {
            1 => self.stable.clone(),
            version => format!("{}{version:04x}", self.stable.get(..28).unwrap_or_default()),
        }
    }

    /// The rule as a read answers it.
    fn read(&self) -> Value {
        let mut answer = json!({
            "id": self.id(),
            "rule_id": self.stable,
            "version": self.version,
            "created_on": "2026-04-01T10:00:00Z",
            "last_updated_on": "2026-04-02T10:00:00Z",
            "user_id": "api-client",
            "user_uuid": "00000000-0000-4000-8000-000000000001",
        });
        for (name, value) in &self.held {
            answer[name.as_str()] = value.clone();
        }
        answer
    }
}

/// *sent* written over *held*, member by member of `operation` too (assumed:
/// the specification says only that a field an update omits is kept). An
/// empty `tactic` or `technique` clears it (assumed: it is then not held).
fn write(held: &mut Map<String, Value>, mut sent: Map<String, Value>) {
    if let Some(Value::Object(new)) = sent.remove("operation") {
        let operation = held.entry("operation").or_insert_with(|| json!({}));
        if let Some(operation) = operation.as_object_mut() {
            operation.extend(new);
        }
    }
    held.extend(sent);
    held.retain(|name, value| !matches!(name.as_str(), "tactic" | "technique") || value != "");
}

/// One Falcon tenant.
#[derive(Default)]
pub struct Crowdstrike {
    rules: Vec<Rule>,
    /// How many rules it ever made: an id is never given twice.
    made: u64,
}

fn answered(status: u16, resources: &[Value], errors: &[Value]) -> Reply {
    Reply::json(
        status,
        &json!({"meta": {"query_time": 0.01}, "resources": resources, "errors": errors}),
    )
}

/// Assumed: the message of a `404`, which names the rule.
fn missing(id: &str) -> Value {
    json!({"code": 404, "message": format!("rule {id} not found")})
}

impl Crowdstrike {
    fn create(&mut self, sent: Map<String, Value>) -> &Rule {
        self.made += 1;
        let mut held = Map::new();
        write(&mut held, sent);
        self.rules.push(Rule {
            stable: format!("c5{:030x}", self.made),
            version: 1,
            held,
        });
        self.rules.last().expect("a rule was just added")
    }

    /// The rule *id* names: its `rule_id`. Assumed: an older version's `id`
    /// names none (no write of opentide's holds one but the first).
    fn position(&self, id: &str) -> Option<usize> {
        self.rules.iter().position(|rule| rule.stable == id)
    }

    /// `PATCH` of a list of rules, each named by `id`.
    fn update(&mut self, asked: &Asked) -> Reply {
        // Assumed: the body is a list, as `deploy.json` recorded it.
        let Value::Array(sent) = asked.json() else {
            unmodelled("Falcon tenant", asked)
        };
        let mut updated = Vec::new();
        for item in sent {
            let Value::Object(mut item) = item else {
                unmodelled("Falcon tenant", asked)
            };
            let id = item
                .remove("id")
                .and_then(|id| id.as_str().map(str::to_owned));
            let id = id.unwrap_or_default();
            let Some(position) = self.position(&id) else {
                // Assumed: a `PATCH` of a rule it does not hold.
                return answered(404, &[], &[missing(&id)]);
            };
            let rule = &mut self.rules[position];
            write(&mut rule.held, item);
            rule.version += 1;
            updated.push(rule.read());
        }
        answered(200, &updated, &[])
    }

    fn entities(&mut self, asked: &Asked) -> Reply {
        let ids = asked.query.iter().filter(|(name, _)| name == "ids");
        let ids: Vec<&str> = ids.map(|(_, id)| id.as_str()).collect();
        let mut found = Vec::new();
        let mut errors = Vec::new();
        for id in &ids {
            match self.position(id) {
                Some(position) if asked.method == "DELETE" => {
                    self.rules.remove(position);
                    found.push(Value::from(*id));
                }
                Some(position) => found.push(self.rules[position].read()),
                None => errors.push(missing(id)),
            }
        }
        let gone = asked.method == "DELETE" && found.is_empty();
        answered(if gone { 404 } else { 200 }, &found, &errors)
    }

    /// The rule ids, a page at a time.
    fn ids(&self, asked: &Asked) -> Reply {
        let number = |name: &str| {
            let text = asked.query(name)?;
            Some(text.parse::<usize>().expect("a whole number"))
        };
        // Assumed: `offset` is an index, and the page without a `limit`.
        let limit = number("limit").unwrap_or(100);
        let offset = number("offset").unwrap_or(0);
        let page = self.rules.iter().skip(offset).take(limit);
        let page: Vec<&str> = page.map(|rule| rule.stable.as_str()).collect();
        Reply::json(
            200,
            &json!({
                "meta": {"pagination": {"offset": offset, "limit": limit, "total": self.rules.len()}},
                "resources": page,
                "errors": [],
            }),
        )
    }
}

/// The uuid of the marker its `description` ends with.
fn marker(held: &Map<String, Value>) -> Option<String> {
    let description = held.get("description")?.as_str()?;
    let mut lines = description.lines().rev().map(str::trim);
    let last = lines.find(|line| !line.is_empty())?;
    last.strip_prefix("opentide: ").map(str::to_owned)
}

impl Vendor for Crowdstrike {
    fn answer(&mut self, asked: &Asked) -> Reply {
        match (asked.method.as_str(), asked.path.as_str()) {
            ("POST", TOKEN) => Reply::json(
                201,
                &json!({"access_token": "at", "token_type": "bearer", "expires_in": 1799}),
            ),
            ("GET", RULE_IDS) => self.ids(asked),
            ("GET" | "DELETE", RULES) => self.entities(asked),
            ("PATCH", RULES) => self.update(asked),
            ("POST", RULES) => {
                let Value::Object(sent) = asked.json() else {
                    unmodelled("Falcon tenant", asked)
                };
                let created = self.create(sent).read();
                answered(200, &[created], &[])
            }
            _ => unmodelled("Falcon tenant", asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut body = rule.held.clone();
                body.remove("status");
                Remote {
                    id: rule.stable.clone(),
                    marker: marker(&rule.held),
                    name: rule.held["name"].as_str().unwrap_or_default().to_owned(),
                    enabled: rule.held.get("status") == Some(&Value::from("active")),
                    body: Value::Object(body),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        // Falcon does not require names to be unique.
        let held = json!({"name": name, "description": "Made by hand.", "severity": 30,
            "search": {"filter": "#event_simpleName=DnsRequest", "lookback": "1h",
                "outcome": "detection", "trigger_mode": "summary"},
            "operation": {"schedule": {"definition": "@every 1h"}}, "status": "active"});
        let held = held.as_object().expect("an object").clone();
        Some(self.create(held).stable.clone())
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.stable != id);
    }
}

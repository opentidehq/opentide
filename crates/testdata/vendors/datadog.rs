//! A Datadog organisation: Cloud SIEM detection rules under ids it gives.
//!
//! No recording of Datadog exists in the repository. From
//! `specs/platforms/datadog-1.0.md` in opentidehq/specifications ("Deployment",
//! "Pull-request staging", "Unchanged rules", "Error bodies"), which follows
//! Datadog's reference
//! (<https://docs.datadoghq.com/api/latest/security-monitoring/>). What neither
//! says is marked "assumed".
//!
//! Two of its habits that a mock tends to leave out:
//!
//! - a `PUT` that leaves a property out keeps it: only `schedulingOptions:
//!   null` takes a schedule off a rule;
//! - a `PUT` carries the `version` read before it, and an old one is a `409`.
//!
//! It holds the model's [`Remote`] whole. It plays no default rules, no
//! third-party or anomaly method's own defaults, and no `429`.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const RULES: &str = "/api/v2/security_monitoring/rules";
/// Rules on one page of the list when the request names no `page[size]`
/// (assumed).
const PAGE: usize = 10;

struct Rule {
    id: String,
    version: u64,
    /// Every property it holds, [`canonical`].
    held: Map<String, Value>,
}

impl Rule {
    fn enabled(&self) -> bool {
        self.held.get("isEnabled") == Some(&Value::Bool(true))
    }

    /// The rule as a read answers it.
    fn read(&self) -> Value {
        let mut answer = json!({
            "id": self.id,
            "version": self.version,
            "isDefault": false,
            "isDeleted": false,
            "createdAt": 1_793_610_847_000_u64,
            "creationAuthorId": 1234,
            "defaultTags": [],
            "filters": [],
        });
        for (name, value) in &self.held {
            answer[name.as_str()] = value.clone();
        }
        answer
    }
}

/// *body* with what Datadog holds for what a write leaves out written in
/// ("Absent equals default"), so that a create and an update of one rule hold
/// the same.
fn canonical(held: &mut Map<String, Value>) {
    held.entry("groupSignalsBy").or_insert_with(|| json!([]));
    held.entry("calculatedFields").or_insert_with(|| json!([]));
    held.entry("hasExtendedTitle").or_insert(Value::Bool(false));
    held.retain(|_, value| !value.is_null());
    let queries = held.get_mut("queries").and_then(Value::as_array_mut);
    for query in queries.into_iter().flatten() {
        if let Some(query) = query.as_object_mut() {
            query
                .entry("hasOptionalGroupByFields")
                .or_insert(Value::Bool(false));
        }
    }
}

/// One Datadog organisation.
#[derive(Default)]
pub struct Datadog {
    rules: Vec<Rule>,
    /// How many rules it ever made: an id is never given twice.
    made: u64,
}

impl Datadog {
    fn create(&mut self, mut held: Map<String, Value>) -> &Rule {
        self.made += 1;
        canonical(&mut held);
        // Three groups of three, as Datadog's published ids are ("Rule id").
        self.rules.push(Rule {
            id: format!("abc-def-{:03}", self.made),
            version: 1,
            held,
        });
        self.rules.last().expect("a rule was just added")
    }

    /// The custom rules, a page at a time. The names of the paging members are
    /// the specification's, which says they are not verified against a
    /// recording.
    fn list(&self, asked: &Asked) -> Reply {
        let number = |name: &str| {
            let text = asked.query(name)?;
            Some(text.parse::<usize>().expect("a whole number"))
        };
        let size = number("page[size]").unwrap_or(PAGE);
        let start = number("page[number]").unwrap_or(0) * size;
        let page = self.rules.iter().skip(start).take(size);
        let count = self.rules.len();
        Reply::json(
            200,
            &json!({
                "data": page.map(Rule::read).collect::<Vec<_>>(),
                "meta": {"page": {"total_count": count, "total_filtered_count": count}},
            }),
        )
    }

    fn one(&mut self, method: &str, id: &str, asked: &Asked) -> Reply {
        let Some(position) = self.rules.iter().position(|rule| rule.id == id) else {
            // Assumed: the body, and that a deleted rule is a `404` rather
            // than read with `isDeleted: true` ("Drift read-back",
            // "Unverified").
            return Reply::json(404, &json!({"errors": ["Threat detection rule not found"]}));
        };
        match method {
            "GET" => Reply::json(200, &self.rules[position].read()),
            "DELETE" => {
                self.rules.remove(position);
                Reply {
                    status: 204,
                    body: String::new(),
                }
            }
            "PUT" => self.update(position, asked),
            _ => unmodelled("Datadog organisation", asked),
        }
    }

    fn update(&mut self, position: usize, asked: &Asked) -> Reply {
        let mut sent = object(asked);
        let rule = &mut self.rules[position];
        let version = sent.remove("version").and_then(|version| version.as_u64());
        // Assumed: a `PUT` without a `version` is taken.
        if version.is_some_and(|version| version != rule.version) {
            return Reply::json(409, &json!({"errors": ["ConcurrentModification"]}));
        }
        rule.held.extend(sent);
        canonical(&mut rule.held);
        rule.version += 1;
        Reply::json(200, &rule.read())
    }
}

fn object(asked: &Asked) -> Map<String, Value> {
    match asked.json() {
        Value::Object(body) => body,
        _ => unmodelled("Datadog organisation", asked),
    }
}

/// The uuid of its first `opentide_uuid:` tag ("The marker").
fn marker(held: &Map<String, Value>) -> Option<String> {
    let mut tags = held.get("tags")?.as_array()?.iter();
    let marker = tags.find_map(|tag| tag.as_str()?.trim().strip_prefix("opentide_uuid:"));
    marker.map(str::to_owned)
}

impl Vendor for Datadog {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let Some(rest) = asked.path.strip_prefix(RULES) else {
            unmodelled("Datadog organisation", asked)
        };
        match (asked.method.as_str(), rest) {
            ("GET", "") => self.list(asked),
            ("POST", "") => Reply::json(200, &self.create(object(asked)).read()),
            // It takes every rule: what it refuses is not played.
            ("POST", "/validation") => Reply {
                status: 204,
                body: String::new(),
            },
            (method, rest) => match rest.strip_prefix('/') {
                Some(id) => self.one(method, id, asked),
                None => unmodelled("Datadog organisation", asked),
            },
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut body = rule.held.clone();
                body.remove("isEnabled");
                Remote {
                    id: rule.id.clone(),
                    marker: marker(&rule.held),
                    name: rule.held["name"].as_str().unwrap_or_default().to_owned(),
                    enabled: rule.enabled(),
                    body: Value::Object(body),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        // Datadog does not require names to be unique ("Name").
        let held = json!({"name": name, "type": "log_detection", "isEnabled": true,
            "queries": [{"query": "source:hand", "aggregation": "count"}],
            "cases": [{"status": "low", "condition": "a > 0"}],
            "options": {"evaluationWindow": 300}, "message": "Made by hand.", "tags": []});
        let held = held.as_object().expect("an object").clone();
        Some(self.create(held).id.clone())
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

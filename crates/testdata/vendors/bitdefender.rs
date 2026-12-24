//! A GravityZone company: custom detection rules under ids it gives.
//!
//! No recording of GravityZone exists in the repository. From
//! `specs/platforms/bitdefender-1.0.md` in opentidehq/specifications
//! ("Deploy", "Pull-request staging", "Name and description") and
//! Bitdefender's reference of `createCustomRule`
//! (<https://www.bitdefender.com/business/support/en/77209-135332-createcustomrule.html>:
//! with `returnRuleId`, `result` is the new rule's id). What neither says is
//! marked "assumed".
//!
//! Three of its habits that a mock tends to leave out:
//!
//! - a failed call is a `200` with an `error` member;
//! - an update keeps the stored value of every parameter it is not sent;
//! - a name is a company's once.
//!
//! It holds the model's [`Remote`] whole. It plays no exclusion rule, no
//! change of a rule's kind and no `429`, nor its limit of calls a minute.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const INCIDENTS: &str = "/api/v1.0/jsonrpc/incidents";

struct Rule {
    id: String,
    /// Every parameter it holds.
    held: Map<String, Value>,
}

/// One GravityZone company.
#[derive(Default)]
pub struct Bitdefender {
    rules: Vec<Rule>,
    /// How many rules it ever made: an id is never given twice.
    made: u64,
}

/// An `error` of *code*; assumed: the messages.
fn refused(code: i64, details: &str) -> Value {
    json!({"error": {"code": code, "message": "Error", "data": {"details": details}}})
}

/// *sent* written over *held*. Assumed: `settings` is kept member by member.
fn write(held: &mut Map<String, Value>, mut sent: Map<String, Value>) {
    if let Some(Value::Object(new)) = sent.remove("settings") {
        let settings = held.entry("settings").or_insert_with(|| json!({}));
        if let Some(settings) = settings.as_object_mut() {
            settings.extend(new);
        }
    }
    held.extend(sent);
}

impl Bitdefender {
    fn taken(&self, name: Option<&Value>, but: Option<&str>) -> bool {
        self.rules
            .iter()
            .any(|rule| Some(rule.id.as_str()) != but && rule.held.get("name") == name)
    }

    fn create(&mut self, mut sent: Map<String, Value>) -> Value {
        if self.taken(sent.get("name"), None) {
            // Assumed: the code and the words of this refusal, which the
            // specification says are not verified.
            return refused(-32000, "A custom rule with this name already exists.");
        }
        let wants_id = sent.remove("returnRuleId") == Some(Value::Bool(true));
        self.made += 1;
        let id = format!("bd{:022x}", self.made);
        // Assumed: a rule with no targets reads with `{}`, and one with no
        // alert filter with `[]`, as an update that clears them sends them.
        let mut held = Map::new();
        held.insert("targets".into(), json!({}));
        held.insert("settings".into(), json!({"filters": []}));
        write(&mut held, sent);
        self.rules.push(Rule {
            id: id.clone(),
            held,
        });
        json!({"result": if wants_id { Value::from(id) } else { Value::Bool(true) }})
    }

    fn change(&mut self, method: &str, mut sent: Map<String, Value>) -> Value {
        let id = sent.remove("ruleId");
        let id = id.as_ref().and_then(Value::as_str).unwrap_or_default();
        let Some(position) = self.rules.iter().position(|rule| rule.id == id) else {
            return refused(-32002, "Resource not found.");
        };
        if method == "deleteCustomRule" {
            self.rules.remove(position);
        } else {
            // Assumed: an update to a taken name is refused as a create is.
            if sent.contains_key("name") && self.taken(sent.get("name"), Some(id)) {
                return refused(-32000, "A custom rule with this name already exists.");
            }
            write(&mut self.rules[position].held, sent);
        }
        // Assumed: what an update and a delete answer.
        json!({"result": true})
    }

    /// One page of the company's custom rules. Assumed, as the specification
    /// says: the envelope.
    fn list(&self, sent: &Map<String, Value>) -> Value {
        let number = |name: &str, or: u64| sent.get(name).and_then(Value::as_u64).unwrap_or(or);
        let page = number("page", 1);
        let size = number("perPage", 30).max(1);
        let skip = usize::try_from((page - 1) * size).unwrap_or(usize::MAX);
        let take = usize::try_from(size).unwrap_or(usize::MAX);
        let items = self.rules.iter().skip(skip).take(take).map(|rule| {
            let mut item = Value::Object(rule.held.clone());
            item["id"] = Value::from(rule.id.clone());
            item
        });
        let total = self.rules.len() as u64;
        json!({"result": {"items": items.collect::<Vec<_>>(), "page": page, "perPage": size,
            "pagesCount": total.div_ceil(size), "total": total}})
    }
}

/// The uuid of its first `opentide:<uuid>` tag.
fn marker(held: &Map<String, Value>) -> Option<String> {
    let mut tags = held.get("tags")?.as_array()?.iter();
    let marker = tags.find_map(|tag| tag.as_str()?.trim().strip_prefix("opentide:"));
    marker.map(str::to_owned)
}

impl Vendor for Bitdefender {
    fn answer(&mut self, asked: &Asked) -> Reply {
        if asked.method != "POST" || asked.path != INCIDENTS {
            unmodelled("GravityZone company", asked)
        }
        let request = asked.json();
        let Some(Value::Object(sent)) = request.get("params").cloned() else {
            unmodelled("GravityZone company", asked)
        };
        let mut answer = match request["method"].as_str() {
            Some("getCustomRulesList") => self.list(&sent),
            Some("createCustomRule") => self.create(sent),
            Some(method @ ("updateCustomRule" | "deleteCustomRule")) => self.change(method, sent),
            _ => unmodelled("GravityZone company", asked),
        };
        answer["jsonrpc"] = json!("2.0");
        answer["id"] = request["id"].clone();
        Reply::json(200, &answer)
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut body = rule.held.clone();
                let settings = body.get_mut("settings").and_then(Value::as_object_mut);
                let status = settings.and_then(|settings| settings.remove("status"));
                Remote {
                    id: rule.id.clone(),
                    marker: marker(&rule.held),
                    name: rule.held["name"].as_str().unwrap_or_default().to_owned(),
                    enabled: status == Some(json!(1)),
                    body: Value::Object(body),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let sent = json!({"type": 1, "subtype": 0, "name": name, "description": "Made by hand.",
            "tags": [], "settings": {"status": 1, "severity": 1, "target": "process",
            "criteriaList": [{"field": "Process.Name", "relation": "is", "value": "hand.exe"}]},
            "returnRuleId": true});
        let sent = sent.as_object().expect("an object").clone();
        let made = self.create(sent);
        made.get("result")?.as_str().map(str::to_owned)
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

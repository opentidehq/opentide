//! A Microsoft Defender tenant: Graph beta's custom detection rules, each
//! under the id its client gives it.
//!
//! Written from the specification, `specs/platforms/microsoft-defender-1.0.md`
//! ("Deploy", "Stored rule comparison"), its
//! `fixtures/platforms/microsoft-defender/`, and the stand-in the recordings
//! were made with, `tests/cassettes/defender/tenant.py`. A display name and an
//! alert title are each held by one rule at most, turned off or not. What none
//! says is marked *assumed*.
//!
//! - *Assumed*: a `PATCH` changes the members it sends, object by object; a
//!   list or a value it sends replaces the held one.
//! - *Assumed*: the body of a `404`, which names the id.
//!
//! **Held in part.** Graph writes a duration of 24 hours as `P1D` and fills in
//! a lookback a rule did not send: no rule of the model has either.
//! [`Remote::body`] holds no empty value, which an update sends for an unset
//! key and a create leaves out.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const VENDOR: &str = "Microsoft Defender tenant";
const RULES: &str = "/beta/security/rules/detectionRules";
/// What Graph says of a `409`.
const TAKEN: &str = "A detection rule with this name, title, or rule ID already exists.";

/// The directory (tenant) id of the tenant called *name*. An id, not a domain:
/// two domains may be one directory, and opentide takes them so.
pub fn directory(name: &str) -> String {
    let mut bytes = [0_u8; 16];
    for (at, byte) in bytes.iter_mut().zip(name.bytes()) {
        *at = byte;
    }
    let number = u128::from_be_bytes(bytes);
    let part = |shift: u32, width: u32| (number >> shift) & ((1 << width) - 1);
    format!(
        "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
        part(96, 32),
        part(80, 16),
        part(64, 16),
        part(48, 16),
        part(0, 48)
    )
}

struct Rule {
    id: String,
    /// What it was sent, without the id.
    sent: Value,
}

impl Rule {
    fn name(&self) -> &str {
        self.sent["displayName"].as_str().unwrap_or_default()
    }

    fn title(sent: &Value) -> &Value {
        &sent["detectionAction"]["alertTemplate"]["title"]
    }

    /// As a `GET` answers it: with the members Graph writes itself.
    fn answered(&self) -> Value {
        let mut answer = self.sent.clone();
        answer["id"] = json!(self.id);
        answer["createdBy"] = json!("opentide-deploy");
        answer["createdDateTime"] = json!("2026-11-02T08:15:00Z");
        answer["lastModifiedBy"] = json!("opentide-deploy");
        answer["lastModifiedDateTime"] = json!("2026-11-02T08:15:00Z");
        answer["schedule"]["nextRunDateTime"] = json!("2026-11-02T09:15:00Z");
        answer
    }
}

/// One Microsoft Defender tenant.
#[derive(Default)]
pub struct MicrosoftDefender {
    rules: Vec<Rule>,
    made: u64,
}

fn error(code: u16, message: &str) -> Reply {
    Reply::json(
        code,
        &json!({"error": {"code": code.to_string(), "message": message}}),
    )
}

fn not_found(id: &str) -> Reply {
    error(404, &format!("Detection rule {id} was not found."))
}

fn merge(held: &mut Value, sent: Value) {
    match (held, sent) {
        (Value::Object(held), Value::Object(sent)) => {
            for (name, value) in sent {
                merge(held.entry(name).or_insert(Value::Null), value);
            }
        }
        (held, sent) => *held = sent,
    }
}

/// *value* without its empty members: `None` when nothing is left.
fn filled(value: &Value) -> Option<Value> {
    match value {
        Value::Object(object) => {
            let members = object.iter();
            let members = members.filter_map(|(name, it)| Some((name.clone(), filled(it)?)));
            let members: Map<String, Value> = members.collect();
            (!members.is_empty()).then_some(Value::Object(members))
        }
        Value::Array(list) if list.is_empty() => None,
        Value::String(text) if text.is_empty() => None,
        Value::Null | Value::Bool(false) => None,
        other => Some(other.clone()),
    }
}

impl MicrosoftDefender {
    /// Whether a rule other than *id* holds the display name or alert title of
    /// *sent*.
    fn holds(&self, id: &str, sent: &Value) -> bool {
        let mut others = self.rules.iter().filter(|rule| rule.id != id);
        others.any(|rule| {
            rule.sent["displayName"] == sent["displayName"]
                || Rule::title(&rule.sent) == Rule::title(sent)
        })
    }

    fn create(&mut self, asked: &Asked) -> Reply {
        let mut sent = asked.json();
        let Some(Value::String(id)) = sent.as_object_mut().and_then(|it| it.remove("id")) else {
            unmodelled(VENDOR, asked);
        };
        if self.rules.iter().any(|rule| rule.id == id) || self.holds(&id, &sent) {
            return error(409, TAKEN);
        }
        self.rules.push(Rule { id, sent });
        let rule = self.rules.last().expect("a rule was just added");
        Reply::json(201, &rule.answered())
    }

    fn one(&mut self, id: &str, asked: &Asked) -> Reply {
        let Some(position) = self.rules.iter().position(|rule| rule.id == id) else {
            return not_found(id);
        };
        match asked.method.as_str() {
            "GET" => Reply::json(200, &self.rules[position].answered()),
            "PATCH" => {
                let mut sent = self.rules[position].sent.clone();
                merge(&mut sent, asked.json());
                if self.holds(id, &sent) {
                    return error(409, TAKEN);
                }
                self.rules[position].sent = sent;
                Reply::json(200, &self.rules[position].answered())
            }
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

impl Vendor for MicrosoftDefender {
    fn answer(&mut self, asked: &Asked) -> Reply {
        if !asked.query.is_empty() {
            unmodelled(VENDOR, asked);
        }
        match (asked.method.as_str(), asked.path.strip_prefix(RULES)) {
            ("POST", Some("")) => self.create(asked),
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
                let status = body.as_object_mut().and_then(|it| it.remove("status"));
                Remote {
                    id: rule.id.clone(),
                    marker: rule.id.strip_prefix("opentide-").map(str::to_owned),
                    name: rule.name().to_owned(),
                    enabled: status == Some(json!("enabled")),
                    body: filled(&body).unwrap_or_default(),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let sent = json!({"displayName": name, "status": "enabled",
            "queryCondition": {"queryText": "DeviceEvents | take 1"},
            "schedule": {"frequency": "PT24H"},
            "detectionAction": {"alertTemplate": {"title": name, "severity": "low"}}});
        if self.holds("", &sent) {
            return None;
        }
        self.made += 1;
        let id = format!("7c1f0a52-0000-4000-9000-{:012}", self.made);
        self.rules.push(Rule {
            id: id.clone(),
            sent,
        });
        Some(id)
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

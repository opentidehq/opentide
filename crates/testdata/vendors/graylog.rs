//! A Graylog 7.2 server: event definitions under ids it gives.
//!
//! From `tests/cassettes/graylog/tenant.py` and `deploy.json`, and from the
//! specifications: `specs/platforms/graylog-1.0.md` ("Deploy", "Drift",
//! "Pull-request staging") and
//! `fixtures/drift/graylog/held/recorded_filter_after_deploy.json`.
//!
//! Three of the server's habits that a mock tends to leave out:
//!
//! - a `DELETE` of an id it does not hold answers `204`, as if it had;
//! - a create's answer never says whether the definition is scheduled;
//! - the listing counts its elements under `pagination.total`: the `total`
//!   beside it is `0`.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const DEFINITIONS: &str = "/api/events/definitions";
const VENDOR: &str = "Graylog server";

struct Definition {
    id: String,
    /// Whether it runs: the `schedule` its last write asked for.
    scheduled: bool,
    /// What it was last sent.
    sent: Map<String, Value>,
}

impl Definition {
    /// The definition as a read answers it.
    fn answered(&self) -> Value {
        let state = if self.scheduled {
            "ENABLED"
        } else {
            "DISABLED"
        };
        let mut answer = Value::Object(self.sent.clone());
        for (name, value) in [
            ("id", json!(self.id)),
            ("updated_at", json!("2026-12-15T10:15:11.250Z")),
            ("matched_at", Value::Null),
            ("scheduler", Value::Null),
            (
                "storage",
                json!([{"type": "persist-to-streams-v1",
                "streams": ["000000000000000000000002"]}]),
            ),
            ("state", json!(state)),
        ] {
            answer[name] = value;
        }
        answer
    }

    /// The uuid of its tag `opentide.<uuid>`.
    fn marker(&self) -> Option<String> {
        let mut tags = self.sent.get("tags")?.as_array()?.iter();
        tags.find_map(|tag| Some(tag.as_str()?.strip_prefix("opentide.")?.to_owned()))
    }
}

/// One Graylog server.
#[derive(Default)]
pub struct Graylog {
    definitions: Vec<Definition>,
    made: u64,
}

impl Graylog {
    fn create(&mut self, sent: Map<String, Value>, scheduled: bool) -> &Definition {
        self.made += 1;
        self.definitions.push(Definition {
            id: format!("65f1c0de{:016x}", self.made),
            scheduled,
            sent,
        });
        self.definitions
            .last()
            .expect("a definition was just added")
    }

    /// `GET …/paginated`: a page of the definitions, from page 1.
    fn list(&self, asked: &Asked) -> Reply {
        let number = |name: &str| {
            asked
                .query(name)
                .and_then(|text| text.parse::<usize>().ok())
        };
        let (Some(page), Some(size)) = (number("page"), number("per_page")) else {
            unmodelled(VENDOR, asked);
        };
        let elements = self.definitions.iter().skip((page - 1) * size).take(size);
        let elements: Vec<Value> = elements.map(Definition::answered).collect();
        let pagination = json!({"total": self.definitions.len(), "count": elements.len(),
            "page": page, "per_page": size});
        Reply::json(
            200,
            &json!({"query": "", "pagination": pagination, "total": 0,
                "sort": "title", "order": "asc", "elements": elements}),
        )
    }

    /// `GET`, `PUT` or `DELETE` of the definition *id*.
    fn one(&mut self, id: &str, asked: &Asked) -> Reply {
        let held = self.definitions.iter().position(|held| held.id == id);
        match (asked.method.as_str(), held) {
            ("DELETE", held) => {
                held.map(|position| self.definitions.remove(position));
                Reply {
                    status: 204,
                    body: String::new(),
                }
            }
            ("GET", Some(position)) => Reply::json(200, &self.definitions[position].answered()),
            ("PUT", Some(position)) => {
                let definition = &mut self.definitions[position];
                definition.scheduled = scheduled(asked);
                definition.sent = body(asked, &asked.json());
                Reply::json(200, &definition.answered())
            }
            ("GET" | "PUT", None) => {
                let message = format!("Event definition <{id}> doesn't exist");
                Reply::json(404, &json!({"type": "ApiError", "message": message}))
            }
            _ => unmodelled(VENDOR, asked),
        }
    }
}

/// Whether a write's `schedule` asks for the definition to run.
fn scheduled(asked: &Asked) -> bool {
    match asked.query("schedule") {
        Some("true") => true,
        Some("false") => false,
        _ => unmodelled(VENDOR, asked),
    }
}

/// The definition a write holds, without the id its path names.
fn body(asked: &Asked, definition: &Value) -> Map<String, Value> {
    let Value::Object(mut sent) = definition.clone() else {
        unmodelled(VENDOR, asked);
    };
    sent.remove("id");
    sent
}

impl Vendor for Graylog {
    fn answer(&mut self, asked: &Asked) -> Reply {
        match (asked.method.as_str(), asked.path.as_str()) {
            ("GET", "/api/") => Reply::json(
                200,
                &json!({"facility": "graylog-server", "hostname": "graylog",
                    "version": "7.2.2+94adc86", "is_processing": true}),
            ),
            ("POST", "/api/search/validate") => {
                Reply::json(200, &json!({"status": "OK", "explanations": []}))
            }
            ("POST", DEFINITIONS) => {
                let sent = body(asked, &asked.json()["entity"]);
                let made = self.create(sent.clone(), scheduled(asked));
                let mut answer = Value::Object(sent);
                answer["id"] = json!(made.id);
                Reply::json(201, &answer)
            }
            (_, path) => {
                let one = path.strip_prefix(DEFINITIONS);
                match one.and_then(|one| one.strip_prefix('/')) {
                    Some("paginated") => self.list(asked),
                    Some(id) => self.one(id, asked),
                    None => unmodelled(VENDOR, asked),
                }
            }
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.definitions
            .iter()
            .map(|definition| Remote {
                id: definition.id.clone(),
                marker: definition.marker(),
                name: definition.sent["title"]
                    .as_str()
                    .unwrap_or_default()
                    .to_owned(),
                enabled: definition.scheduled,
                body: Value::Object(definition.sent.clone()),
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let sent = json!({"_scope": "DEFAULT", "title": name, "description": "Made by hand.",
            "priority": 2, "alert": true, "tags": [], "tactics_techniques": [],
            "config": {"type": "aggregation-v1", "query": "source:web", "streams": []},
            "field_spec": {}, "key_spec": [], "notifications": [],
            "notification_settings": {"grace_period_ms": 0, "backlog_size": 0}});
        let sent = sent.as_object().expect("an object").clone();
        Some(self.create(sent, true).id.clone())
    }

    fn person_deletes(&mut self, id: &str) {
        self.definitions.retain(|definition| definition.id != id);
    }
}

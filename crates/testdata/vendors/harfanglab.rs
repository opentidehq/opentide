//! A HarfangLab tenant: Sigma rules at the id their own text names, and YARA
//! files under ids the console gives.
//!
//! From `tests/cassettes/harfanglab/tenant.py` and `deploy.json` (paths, the
//! `PUT`'s `404` `{"detail": "Not found."}`, a delete's `204`) and
//! `specs/platforms/harfanglab-1.0.md` in opentidehq/specifications ("Sigma
//! rules", "YARA files", "The write's answer"): a create answers a `status`
//! list whose entry holds the id, an update the rule echoed back; a YARA
//! file's id is the source's id, `-` and the file's name, and stays when a
//! `PUT` renames it; a second file of one name in one source is refused `400`;
//! a create ignores `enabled: false`; the list pages as Django REST
//! Framework's (`count`, `next`, `results`; unverified there). What none says
//! is marked "assumed".
//!
//! A YARA file has no `enabled` a deploy writes. Assumed (the specification
//! calls it "unconfirmed"): a rule is off when its `global_state` is
//! `disabled`, and a Sigma rule also when an update set `enabled` to `false`.
//!
//! It holds the model's [`Remote`] whole, and says in `body["kind"]` which of
//! the two a rule is. It plays no refused compile, no telemetry and no doctor
//! reads, and answers the list in one page.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const SIGMA: &str = "/api/data/threat_intelligence/SigmaRule/";
const YARA: &str = "/api/data/threat_intelligence/YaraFile/";
/// The source a person keeps their own files in, which no tenant setup names.
const THEIRS: &str = "src-person";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Sigma,
    Yara,
}

struct Held {
    kind: Kind,
    id: String,
    /// Every member a write named, `id` aside.
    members: Map<String, Value>,
}

impl Held {
    fn text(&self, member: &str) -> &str {
        let value = self.members.get(member).and_then(Value::as_str);
        value.unwrap_or_default()
    }

    fn enabled(&self) -> bool {
        self.text("global_state") != "disabled"
            && self.members.get("enabled") != Some(&Value::Bool(false))
    }

    /// The rule as a read answers it.
    fn read(&self) -> Value {
        let mut answer = Value::Object(self.members.clone());
        answer["id"] = json!(self.id);
        answer["last_update"] = json!("2026-04-02T10:00:00Z");
        // Assumed: a YARA file's read says so ("Drift read-back", unverified).
        if self.kind == Kind::Yara {
            answer["enabled"] = json!(self.enabled());
        }
        answer
    }
}

/// The value after *start* on a line of *content*, without its quotes.
fn said<'a>(content: &'a str, start: &str) -> Option<&'a str> {
    let mut lines = content.lines().map(str::trim);
    let value = lines.find_map(|line| line.strip_prefix(start))?;
    Some(value.trim().trim_matches(['"', '\'']))
}

/// One HarfangLab tenant.
#[derive(Default)]
pub struct Harfanglab {
    rules: Vec<Held>,
}

impl Harfanglab {
    fn find(&self, kind: Kind, id: &str) -> Option<usize> {
        let mut rules = self.rules.iter();
        rules.position(|rule| rule.kind == kind && rule.id == id)
    }

    fn create(&mut self, kind: Kind, mut members: Map<String, Value>) -> Reply {
        let id = members.remove("id");
        if members.get("enabled") == Some(&Value::Bool(false)) {
            members.remove("enabled");
        }
        let held = Held {
            kind,
            id: String::new(),
            members,
        };
        let id = match kind {
            // Assumed: the id is the one the Sigma document names (the body
            // of a create carries no `id` of its own).
            Kind::Sigma => said(held.text("content"), "id:")
                .map(str::to_owned)
                .or_else(|| id.and_then(|id| id.as_str().map(str::to_owned)))
                .expect("a Sigma rule names its id"),
            // The id sent is ignored.
            Kind::Yara => format!("{}-{}", held.text("source_id"), held.text("name")),
        };
        if self.find(kind, &id).is_some() {
            // Recorded for a YARA name; assumed for a Sigma id.
            let why = json!({"name": ["a rule with this name already exists in this source"]});
            return Reply::json(400, &why);
        }
        let held = Held {
            id: id.clone(),
            ..held
        };
        self.rules.push(held);
        Reply::json(200, &json!({"status": [{"status": true, "id": id}]}))
    }
}

fn not_found() -> Reply {
    Reply::json(404, &json!({"detail": "Not found."}))
}

/// The rule's id a path names after *endpoint*, decoded.
fn id_in(path: &str, endpoint: &str) -> Option<String> {
    let segment = path.strip_prefix(endpoint)?.strip_suffix('/')?;
    let decoded = percent_encoding::percent_decode_str(segment);
    Some(decoded.decode_utf8_lossy().into_owned())
}

fn members(asked: &Asked) -> Map<String, Value> {
    let Value::Object(members) = asked.json() else {
        panic!("a rule is an object: {asked}")
    };
    members
}

impl Vendor for Harfanglab {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let (kind, endpoint) = if asked.path.starts_with(SIGMA) {
            (Kind::Sigma, SIGMA)
        } else if asked.path.starts_with(YARA) {
            (Kind::Yara, YARA)
        } else {
            unmodelled("HarfangLab", asked)
        };
        let method = asked.method.as_str();
        if asked.path == endpoint {
            return match method {
                "POST" => self.create(kind, members(asked)),
                "GET" if kind == Kind::Yara && asked.query.is_empty() => {
                    let files = self.rules.iter().filter(|rule| rule.kind == Kind::Yara);
                    let files: Vec<Value> = files.map(Held::read).collect();
                    Reply::json(
                        200,
                        &json!({"count": files.len(), "next": null, "results": files}),
                    )
                }
                _ => unmodelled("HarfangLab", asked),
            };
        }
        let Some(id) = id_in(&asked.path, endpoint) else {
            unmodelled("HarfangLab", asked)
        };
        let at = self.find(kind, &id);
        match (method, at) {
            ("GET" | "PUT" | "DELETE", None) => not_found(),
            ("GET", Some(at)) => Reply::json(200, &self.rules[at].read()),
            ("PUT", Some(at)) => {
                // Assumed: a member a write leaves out is kept.
                let mut sent = members(asked);
                sent.remove("id");
                let rule = &mut self.rules[at];
                rule.members.extend(sent);
                Reply::json(200, &rule.read())
            }
            ("DELETE", Some(at)) => {
                self.rules.remove(at);
                Reply {
                    status: 204,
                    body: String::new(),
                }
            }
            _ => unmodelled("HarfangLab", asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        let held = self.rules.iter().map(|rule| {
            let content = rule.text("content");
            let marker = match rule.kind {
                Kind::Sigma => said(content, "id:"),
                Kind::Yara => said(content, "id ="),
            };
            let mut body = rule.members.clone();
            body.remove("name");
            body.remove("enabled");
            let kind = match rule.kind {
                Kind::Sigma => "sigma",
                Kind::Yara => "yara",
            };
            body.insert("kind".to_owned(), json!(kind));
            Remote {
                id: rule.id.clone(),
                marker: marker.map(str::to_owned),
                name: rule.text("name").to_owned(),
                enabled: rule.enabled(),
                body: Value::Object(body),
            }
        });
        held.collect()
    }

    /// A YARA file in a source of the person's own.
    fn person_creates(&mut self, name: &str) -> Option<String> {
        let mut members = Map::new();
        members.insert("name".to_owned(), json!(name));
        members.insert("source_id".to_owned(), json!(THEIRS));
        members.insert(
            "content".to_owned(),
            json!("rule by_hand { condition: true }"),
        );
        let id = format!("{THEIRS}-{name}");
        if self.find(Kind::Yara, &id).is_some() {
            return None;
        }
        self.rules.push(Held {
            kind: Kind::Yara,
            id: id.clone(),
            members,
        });
        Some(id)
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

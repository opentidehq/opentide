//! A Google SecOps instance: YARA-L rules under ids it gives, each with a
//! deployment that says whether it runs.
//!
//! There is no recording of Google SecOps. This is written from the
//! specification, `specs/platforms/google-secops-1.0.md`, from
//! `fixtures/drift/google_secops/held/as_google_answers.json`, which is
//! synthetic, and from Google's reference of the API v1
//! (docs.cloud.google.com/chronicle/docs/reference/rest/): `rules/delete`
//! ("will only succeed if the rule has no associated retrohunts" or
//! detections, and the deployment goes with it) and `RuleDeployment`
//! (`archived` only when not enabled, clears `alerting`, and freezes
//! `enabled`, `alerting` and `runFrequency`). What none says is marked
//! *assumed*.
//!
//! - *Assumed*: two rules may have one name, and no rule here has detections
//!   or retrohunts.
//! - *Assumed*: a new rule is off, does not alert, and runs `LIVE`.
//!
//! **Held in part.** A deploy writes `opentide_version` into the rule's text,
//! and the model tells no tenant the version: [`Remote::body`] holds the text
//! without that line.

use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const VENDOR: &str = "Google SecOps instance";
/// What every path begins with, before the instance's id.
const INSTANCES: &str = "/v1/projects/acme/locations/eu/instances/";
/// The rules made by every instance: Google's ids are random UUIDs, so two
/// instances never give the same one.
static MADE: AtomicU64 = AtomicU64::new(0);

struct Rule {
    id: String,
    text: String,
    scope: Option<String>,
    /// How often it was written: its etag and revision.
    revision: u64,
    enabled: bool,
    alerting: bool,
    archived: bool,
    frequency: String,
    schedule: Option<Value>,
}

impl Rule {
    fn name(&self) -> String {
        format!("projects/acme/locations/eu/instances/i/rules/{}", self.id)
    }

    /// The name after `rule` in its text.
    fn title(&self) -> &str {
        let after = self.text.strip_prefix("rule ").unwrap_or_default();
        after.split([' ', '{']).next().unwrap_or_default()
    }

    /// The `opentide_uuid` of its `meta:` section.
    fn marker(&self) -> Option<String> {
        let mut lines = self.text.lines().map(str::trim);
        let value = lines.find_map(|line| line.strip_prefix("opentide_uuid = \""))?;
        Some(value.strip_suffix('"')?.to_owned())
    }

    fn answered(&self) -> Value {
        let mut answer = json!({
            "name": self.name(),
            "revisionId": format!("v_{}", self.revision),
            "displayName": self.title(),
            "text": self.text,
            "compilationState": "SUCCEEDED",
            "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"],
            "etag": format!("etag-{}", self.revision),
        });
        if let Some(scope) = &self.scope {
            answer["scope"] = json!(scope);
        }
        answer
    }

    /// Its `RuleDeployment`: as protobuf's JSON, a `false` is left out.
    fn deployment(&self) -> Value {
        let mut answer = json!({
            "name": format!("{}/deployment", self.name()),
            "executionState": "DEFAULT",
            "runFrequency": self.frequency,
        });
        let flags = [
            ("enabled", self.enabled),
            ("alerting", self.alerting),
            ("archived", self.archived),
        ];
        for (name, set) in flags {
            if set {
                answer[name] = json!(true);
            }
        }
        if let Some(schedule) = &self.schedule {
            answer["scheduleCustomizations"] = schedule.clone();
        }
        answer
    }
}

/// One Google SecOps instance.
#[derive(Default)]
pub struct GoogleSecops {
    rules: Vec<Rule>,
}

/// Google's error envelope.
fn error(code: u16, status: &str, message: &str) -> Reply {
    let error = json!({"error": {"code": code, "status": status, "message": message}});
    Reply::json(code, &error)
}

fn object(asked: &Asked) -> Map<String, Value> {
    match asked.json() {
        Value::Object(sent) => sent,
        _ => unmodelled(VENDOR, asked),
    }
}

impl GoogleSecops {
    fn create(&mut self, text: String, scope: Option<String>) -> &Rule {
        let made = MADE.fetch_add(1, Ordering::Relaxed);
        self.rules.push(Rule {
            id: format!("ru_016dbc1d-a727-43df-a143-{made:012x}"),
            text,
            scope,
            revision: 1,
            enabled: false,
            alerting: false,
            archived: false,
            frequency: "LIVE".to_owned(),
            schedule: None,
        });
        self.rules.last().expect("a rule was just added")
    }

    /// `GET rules`, every one on one page.
    fn list(&self, asked: &Asked) -> Reply {
        let known = |name: &str| matches!(name, "view" | "pageSize");
        if asked.query.iter().any(|(name, _)| !known(name)) {
            unmodelled(VENDOR, asked);
        }
        if self.rules.is_empty() {
            return Reply::json(200, &json!({}));
        }
        let rules: Vec<Value> = self.rules.iter().map(Rule::answered).collect();
        Reply::json(200, &json!({"rules": rules}))
    }

    /// A call on the rule *id*, or on its deployment when *below* says so.
    fn one(&mut self, id: &str, below: Option<&str>, asked: &Asked) -> Reply {
        let Some(position) = self.rules.iter().position(|rule| rule.id == id) else {
            // *Assumed*: the message. It names the id.
            return error(404, "NOT_FOUND", &format!("rule {id} not found"));
        };
        let rule = &mut self.rules[position];
        let mask = asked.query("updateMask").unwrap_or_default();
        match (asked.method.as_str(), below) {
            ("GET", None) => Reply::json(200, &rule.answered()),
            ("GET", Some("deployment")) => Reply::json(200, &rule.deployment()),
            ("PATCH", None) => {
                let sent = object(asked);
                if sent["etag"] != format!("etag-{}", rule.revision) {
                    return error(409, "ABORTED", "etag mismatch");
                }
                match (mask, sent.get(mask).and_then(Value::as_str)) {
                    ("text", Some(text)) => text.clone_into(&mut rule.text),
                    ("scope", scope) => {
                        rule.scope = scope.filter(|s| !s.is_empty()).map(str::to_owned);
                    }
                    _ => unmodelled(VENDOR, asked),
                }
                rule.revision += 1;
                Reply::json(200, &rule.answered())
            }
            ("PATCH", Some("deployment")) => {
                let sent = object(asked);
                let fields: Vec<&str> = mask.split(',').collect();
                if rule.archived && fields != ["archived"] {
                    return error(400, "FAILED_PRECONDITION", "the rule is archived");
                }
                for field in fields {
                    let on = sent.get(field) == Some(&Value::Bool(true));
                    match field {
                        "enabled" => rule.enabled = on,
                        "alerting" => rule.alerting = on,
                        "archived" if on && rule.enabled => {
                            return error(400, "FAILED_PRECONDITION", "the rule is enabled");
                        }
                        "archived" => {
                            rule.archived = on;
                            rule.alerting &= !on;
                        }
                        "runFrequency" => match sent[field].as_str() {
                            Some(given) => given.clone_into(&mut rule.frequency),
                            None => unmodelled(VENDOR, asked),
                        },
                        "scheduleCustomizations" => rule.schedule = sent.get(field).cloned(),
                        _ => unmodelled(VENDOR, asked),
                    }
                }
                Reply::json(200, &rule.deployment())
            }
            ("DELETE", None) if asked.query.is_empty() => {
                self.rules.remove(position);
                Reply::json(200, &json!({}))
            }
            _ => unmodelled(VENDOR, asked),
        }
    }
}

impl Vendor for GoogleSecops {
    fn answer(&mut self, asked: &Asked) -> Reply {
        // The instance's id, then `:verifyRuleText` or `/rules`.
        let path = asked.path.strip_prefix(INSTANCES);
        let at = path.and_then(|path| path.find([':', '/']));
        let (Some(path), Some(at)) = (path, at) else {
            unmodelled(VENDOR, asked);
        };
        let rest = path.get(at..).unwrap_or_default();
        match (asked.method.as_str(), rest) {
            ("POST", ":verifyRuleText") if object(asked).contains_key("ruleText") => {
                let verified = json!({"success": true,
                    "allowedRunFrequencies": ["LIVE", "HOURLY", "DAILY"]});
                Reply::json(200, &verified)
            }
            ("GET", "/rules") => self.list(asked),
            ("POST", "/rules") => {
                let sent = object(asked);
                let Some(text) = sent.get("text").and_then(Value::as_str) else {
                    unmodelled(VENDOR, asked);
                };
                let scope = sent.get("scope").and_then(Value::as_str);
                let made = self.create(text.to_owned(), scope.map(str::to_owned));
                Reply::json(200, &made.answered())
            }
            _ => {
                let Some(path) = rest.strip_prefix("/rules/") else {
                    unmodelled(VENDOR, asked);
                };
                let (id, below) = match path.split_once('/') {
                    Some((id, below)) => (id, Some(below)),
                    None => (path, None),
                };
                self.one(id, below, asked)
            }
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let lines = rule.text.split('\n');
                let lines = lines.filter(|line| !line.trim().starts_with("opentide_version ="));
                Remote {
                    id: rule.id.clone(),
                    marker: rule.marker(),
                    name: rule.title().to_owned(),
                    enabled: rule.enabled,
                    body: json!({
                        "text": lines.collect::<Vec<_>>().join("\n"),
                        "scope": rule.scope,
                        "alerting": rule.alerting,
                        "archived": rule.archived,
                        "runFrequency": rule.frequency,
                        "scheduleCustomizations": rule.schedule,
                    }),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let name = name.to_lowercase().replace(' ', "_");
        let text = format!(
            "rule {name} {{\n  meta:\n    author = \"a person\"\n\n  events:\n    \
             $e.metadata.event_type = \"PROCESS_LAUNCH\"\n\n  condition:\n    $e\n}}\n"
        );
        let id = self.create(text, None).id.clone();
        let rule = self.rules.last_mut().expect("a rule was just added");
        (rule.enabled, rule.alerting) = (true, true);
        Some(id)
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id != id);
    }
}

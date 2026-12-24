//! A Sysdig Secure account: Falco rules under ids it gives, and the runtime
//! policies that run them.
//!
//! From `tests/cassettes/sysdig/tenant.py` and `deploy.json`, and from the
//! specifications: `specs/platforms/sysdig-1.1.md` ("Requests", "Replacement",
//! "Write safety", "Error bodies"), what a live tenant answered
//! (`rfcs/0028-sysdig-live-tenant-corrections.md`, V1 to V12) and
//! `fixtures/drift/sysdig/held/`.
//!
//! Seven of Sysdig's habits that a mock tends to leave out:
//!
//! - an update keeps the rule's name, whatever name was sent, and answers
//!   `200` (V3);
//! - an update that sends another `version` than the rule's is dropped, and
//!   answers `200` too (V2); a policy's is taken all the same (V10);
//! - a policy holds its rules by name alone, so a tuning, which has its base
//!   rule's name, is in none of its own (V7);
//! - a rule a policy holds is not deleted (V5), and a policy takes no name no
//!   rule has (V12);
//! - only a rule that is no tuning needs a name of its own (V4);
//! - a `syscall` rule is answered without its `source`, and a priority in
//!   upper case;
//! - Sysdig's own rules share the listings with the account's, and their
//!   names (a tuning is listed beside its base).
//!
//! What no recording says is not modelled: a create under a taken name, and
//! a tuning of a rule that is not there.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const RULES: &str = "/api/secure/rules";
const POLICIES: &str = "/api/v2/policies";
const VENDOR: &str = "Sysdig account";
/// The policy a person puts a rule of their own in: the one the tenant's
/// setup names, as opentide's rules are in.
const CONFIGURED: u64 = 7;

/// A Falco rule, or a tuning of one.
struct Rule {
    id: u64,
    version: u64,
    /// Whether Sysdig wrote it.
    managed: bool,
    /// Its `name`, `description`, `tags` and `details`, as they were sent.
    sent: Map<String, Value>,
}

impl Rule {
    fn name(&self) -> &str {
        self.sent["name"].as_str().unwrap_or_default()
    }

    /// Whether it tunes the rule of its name (`details.append`).
    fn tunes(&self) -> bool {
        self.sent["details"]["append"] == true
    }

    /// The rule as a read answers it.
    fn answered(&self) -> Value {
        let mut answer = Value::Object(self.sent.clone());
        answer["id"] = json!(self.id);
        answer["version"] = json!(self.version);
        answer["origin"] = json!(if self.managed { "Sysdig" } else { "Secure UI" });
        answer["createdOn"] = json!(1_700_000_000_000_u64);
        answer["modifiedOn"] = json!(1_700_000_100_000_u64);
        let details = &mut answer["details"];
        details["description"] = json!("");
        details["condition"]["components"] = json!([{"type": "filter"}]);
        if details["source"] == "syscall" {
            details.as_object_mut().expect("details").remove("source");
        }
        if let Some(priority) = details["priority"].as_str() {
            details["priority"] = json!(priority.to_uppercase());
        }
        answer
    }

    /// The uuid of its tag `opentide_uuid:<uuid>`.
    fn marker(&self) -> Option<String> {
        let mut tags = self.sent["tags"].as_array()?.iter();
        tags.find_map(|tag| Some(tag.as_str()?.strip_prefix("opentide_uuid:")?.to_owned()))
    }
}

/// One Sysdig Secure account.
pub struct Sysdig {
    rules: Vec<Rule>,
    /// The policies, as a read answers them.
    policies: Vec<Value>,
    next: u64,
}

impl Sysdig {
    /// An account that has Sysdig's own rules of *names*, and three policies:
    /// Sysdig's own, which holds those rules, the tenant's, which holds every
    /// second one, and one of another team, which holds none.
    pub fn with_default_rules(names: &[String]) -> Self {
        let policy = |id: u64, name: &str, template: u64, held: &[String]| {
            json!({
                "id": id, "name": name, "type": "falco", "version": 1, "enabled": true,
                "isDefault": template != 0, "templateId": template, "ruleNames": held,
                "rules": held.iter().map(|name| entry(name)).collect::<Vec<_>>(),
            })
        };
        let shared: Vec<String> = names.iter().step_by(2).cloned().collect();
        let policies = vec![
            policy(3, "Sysdig Runtime Threat Detection", 12, names),
            policy(CONFIGURED, "opentide managed detections", 0, &shared),
            policy(8, "Ünïcode policy", 0, &[]),
        ];
        let mut account = Self {
            rules: Vec::new(),
            policies,
            next: 11,
        };
        for name in names {
            account.add(by_hand(name, "spawned_process"), true);
        }
        account.next = account.next.max(42);
        account
    }

    fn add(&mut self, sent: Map<String, Value>, managed: bool) -> &Rule {
        self.rules.push(Rule {
            id: self.next,
            version: 1,
            managed,
            sent,
        });
        self.next += 1;
        self.rules.last().expect("a rule was just added")
    }

    /// The ids of the policies that hold a rule of *name*.
    fn holders(&self, name: &str) -> Vec<&Value> {
        let holds = |policy: &&Value| names(policy).contains(&name);
        let policies = self.policies.iter().filter(holds);
        policies.map(|policy| &policy["id"]).collect()
    }

    /// Whether a rule that is no tuning has *name*.
    fn taken(&self, name: &str) -> bool {
        let mut rules = self.rules.iter();
        rules.any(|rule| rule.name() == name && !rule.tunes())
    }

    /// `POST` of a rule. A tuning needs the rule it tunes, any other a name
    /// no other has.
    fn create(&mut self, asked: &Asked) -> Reply {
        let sent = body(asked);
        let name = sent["name"].as_str().unwrap_or_default();
        if self.taken(name) != (sent["details"]["append"] == true) {
            unmodelled(VENDOR, asked);
        }
        Reply::json(201, &self.add(sent, false).answered())
    }

    /// `GET …/groups?name=`: every rule of the name, tunings among them.
    fn named(&self, asked: &Asked) -> Reply {
        let Some(name) = asked.query("name") else {
            unmodelled(VENDOR, asked);
        };
        let rules = self.rules.iter().filter(|rule| rule.name() == name);
        Reply::json(200, &rules.map(Rule::answered).collect())
    }

    /// `GET`, `PUT` or `DELETE` of the rule *id*.
    fn rule(&mut self, id: &str, asked: &Asked) -> Reply {
        let mut rules = self.rules.iter();
        let Some(position) = rules.position(|rule| rule.id.to_string() == id) else {
            return refused(404, "not found");
        };
        let rule = &mut self.rules[position];
        if rule.managed && !asked.reads() {
            unmodelled(VENDOR, asked);
        }
        match asked.method.as_str() {
            "GET" => {}
            "PUT" => {
                let Some(version) = asked.json()["version"].as_u64() else {
                    return refused(400, "The field 'version' must not be null");
                };
                if version == rule.version {
                    let name = rule.sent["name"].clone();
                    rule.sent = body(asked);
                    rule.sent.insert("name".to_owned(), name);
                    rule.version += 1;
                }
            }
            "DELETE" => {
                let (name, tunes) = (rule.name().to_owned(), rule.tunes());
                if !tunes && !self.holders(&name).is_empty() {
                    return refused(400, "Rule is still being used by policies");
                }
                self.rules.remove(position);
                return Reply {
                    status: 204,
                    body: String::new(),
                };
            }
            _ => unmodelled(VENDOR, asked),
        }
        Reply::json(200, &self.rules[position].answered())
    }

    /// `GET` or `PUT` of the policy *id*.
    fn policy(&mut self, id: &str, asked: &Asked) -> Reply {
        let number: Option<u64> = id.parse().ok();
        let mut policies = self.policies.iter();
        let Some(position) = policies.position(|policy| policy["id"] == json!(number)) else {
            return refused(404, "not found");
        };
        match asked.method.as_str() {
            "GET" => {}
            "PUT" => {
                let mut sent = asked.json();
                if sent["version"].is_null() {
                    let refusal = "The field 'version' must not be null when updating a policy";
                    return refused(400, refusal);
                }
                if names(&sent).iter().any(|name| !self.taken(name)) {
                    return refused(400, "Policy refers to a rule that does not exist");
                }
                let held = &mut self.policies[position];
                if held["templateId"] != 0 {
                    unmodelled(VENDOR, asked);
                }
                sent["version"] = json!(held["version"].as_u64().map(|version| version + 1));
                *held = sent;
            }
            _ => unmodelled(VENDOR, asked),
        }
        Reply::json(200, &self.policies[position])
    }
}

/// The names of the rules *policy* holds.
fn names(policy: &Value) -> Vec<&str> {
    let names = policy["ruleNames"].as_array().into_iter().flatten();
    names.filter_map(Value::as_str).collect()
}

/// The entry of the rule *name* in a policy's `rules`.
fn entry(name: &str) -> Value {
    json!({"ruleName": name, "enabled": true})
}

/// The rule a write holds, without the id its path names and its version.
fn body(asked: &Asked) -> Map<String, Value> {
    let sent = asked.json();
    let details = &sent["details"];
    if details["ruleType"] != "FALCO" || !details["append"].is_boolean() {
        unmodelled(VENDOR, asked);
    }
    let kept = ["name", "description", "tags", "details"];
    let kept = kept.map(|member| (member.to_owned(), sent[member].clone()));
    kept.into_iter().collect()
}

/// A rule nobody deployed.
fn by_hand(name: &str, condition: &str) -> Map<String, Value> {
    let rule = json!({"name": name, "description": "Made by hand.", "tags": ["web"],
        "details": {"ruleType": "FALCO", "append": false, "source": "syscall",
            "condition": {"condition": condition, "components": []},
            "output": name, "priority": "warning"}});
    rule.as_object().expect("an object").clone()
}

fn refused(status: u16, message: &str) -> Reply {
    Reply::json(status, &json!({"message": message}))
}

impl Vendor for Sysdig {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let path = asked.path.as_str();
        let one = |folder: &str| path.strip_prefix(folder)?.strip_prefix('/');
        match (asked.method.as_str(), path) {
            ("GET", POLICIES) => Reply::json(200, &json!(self.policies)),
            ("POST", RULES) => self.create(asked),
            _ => match (one(RULES), one(POLICIES)) {
                (Some("groups"), _) if asked.reads() => self.named(asked),
                (Some(id), _) => self.rule(id, asked),
                (_, Some(id)) => self.policy(id, asked),
                _ => unmodelled(VENDOR, asked),
            },
        }
    }

    /// A rule runs while a policy holds it, so the policies are part of what
    /// it is. A tuning runs with the rule it tunes, in that one's policies.
    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut body = rule.sent.clone();
                body.remove("name");
                let mut runs = true;
                if !rule.tunes() {
                    let policies = self.holders(rule.name());
                    runs = !policies.is_empty();
                    body.insert("policies".to_owned(), json!(policies));
                }
                Remote {
                    id: rule.id.to_string(),
                    marker: rule.marker(),
                    name: rule.name().to_owned(),
                    enabled: runs,
                    body: Value::Object(body),
                }
            })
            .collect()
    }

    /// The person's rule runs, in the policy opentide's rules are in.
    fn person_creates(&mut self, name: &str) -> Option<String> {
        if self.taken(name) {
            return None;
        }
        let policies = self.policies.iter_mut();
        for policy in policies.filter(|policy| policy["id"] == CONFIGURED) {
            for (list, held) in [("ruleNames", json!(name)), ("rules", entry(name))] {
                policy[list].as_array_mut().expect("a list").push(held);
            }
        }
        let made = self.add(by_hand(name, "proc.name = web"), false);
        Some(made.id.to_string())
    }

    /// A policy lets go of a rule before a person can delete it.
    fn person_deletes(&mut self, id: &str) {
        let mut rules = self.rules.iter();
        let Some(position) = rules.position(|rule| rule.id.to_string() == id) else {
            return;
        };
        let rule = self.rules.remove(position);
        if rule.tunes() {
            return;
        }
        for policy in &mut self.policies {
            for (list, named) in [("ruleNames", ""), ("rules", "/ruleName")] {
                let held = policy[list].as_array_mut().expect("a list");
                held.retain(|held| held.pointer(named) != Some(&json!(rule.name())));
            }
        }
    }
}

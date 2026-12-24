//! A SentinelOne console: STAR rules under ids it gives.
//!
//! From `tests/cassettes/sentinel_one/tenant.py` and `deploy.json`, and from
//! the specifications: `specs/platforms/sentinel-one-1.0.md` ("Deployment",
//! "Drift read-back", "Pull-request staging") and
//! `fixtures/drift/sentinel_one/held/as_console_answers.json`.
//!
//! Two of the console's habits that a mock tends to leave out:
//!
//! - a `DELETE` of a rule that is `Active` answers `200` with `affected: 1`
//!   and only disables it: a second `DELETE` removes it;
//! - a `DELETE` whose filter names a rule it does not hold is a `400`, not a
//!   `404`.

use serde_json::{Map, Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const RULES: &str = "/web/api/v2.1/cloud-detection/rules";
/// Rules on one page of the listing when the request names no `limit`.
const PAGE: usize = 10;
/// The members of a `data` the console takes, which a read answers `null`
/// when the rule has none.
const OPTIONAL: [&str; 5] = [
    "coolOffSettings",
    "correlationParams",
    "expiration",
    "s1ql",
    "treatAsThreat",
];

struct Rule {
    id: u64,
    site: String,
    /// The `data` it was last sent.
    data: Map<String, Value>,
}

impl Rule {
    fn active(&self) -> bool {
        self.data.get("status") == Some(&Value::from("Active"))
    }

    /// The rule as a read lists it.
    fn listed(&self) -> Value {
        let mut answer = json!({
            "id": self.id.to_string(),
            "accountId": "1900000000000000010",
            "accountName": "Account",
            "siteId": self.site,
            "siteName": "Site",
            "groupId": null,
            "groupName": null,
            "scope": "site",
            "createdAt": "2026-11-02T09:14:07.123456Z",
            "updatedAt": "2026-11-02T09:14:07.123456Z",
            "creator": "opentide",
            "creatorId": "1900000000000000555",
            "generatedAlerts": 0,
            "lastAlertTime": null,
        });
        for name in OPTIONAL {
            answer[name] = Value::Null;
        }
        for (name, value) in &self.data {
            answer[name.as_str()] = value.clone();
        }
        answer
    }
}

/// One site of a SentinelOne console.
#[derive(Default)]
pub struct SentinelOne {
    rules: Vec<Rule>,
    /// How many rules it ever made: an id is never given twice.
    made: u64,
}

impl SentinelOne {
    fn create(&mut self, site: String, data: Map<String, Value>) -> &Rule {
        self.made += 1;
        self.rules.push(Rule {
            id: 1_900_000_000_000_000_000 + self.made,
            site,
            data,
        });
        self.rules.last().expect("a rule was just added")
    }

    fn position(&self, id: u64) -> Option<usize> {
        self.rules.iter().position(|rule| rule.id == id)
    }

    /// `GET`: the rules of `ids`, or those of the sites of `siteIds`, a page
    /// at a time. The cursor is the number of rules already answered.
    fn list(&self, asked: &Asked) -> Reply {
        let named = |name: &str, value: &str| {
            asked
                .query(name)
                .is_none_or(|wanted| wanted.split(',').any(|wanted| wanted == value))
        };
        let found: Vec<Value> = self
            .rules
            .iter()
            .filter(|rule| named("ids", &rule.id.to_string()) && named("siteIds", &rule.site))
            .map(Rule::listed)
            .collect();
        let number = |name: &str| asked.query(name).map(|text| text.parse::<usize>());
        let start = number("cursor").map_or(0, |cursor| cursor.expect("a cursor it gave"));
        let size = number("limit").map_or(PAGE, |limit| limit.expect("a whole number"));
        let end = found.len().min(start + size);
        let next = (end < found.len()).then(|| end.to_string());
        Reply::json(
            200,
            &json!({
                "data": found[start..end],
                "pagination": {"totalItems": found.len(), "nextCursor": next},
            }),
        )
    }

    /// `PUT` at an id: the rule's `data` replaced whole.
    fn replace(&mut self, id: &str, asked: &Asked) -> Reply {
        let held = id.parse().ok().and_then(|id| self.position(id));
        let Some(position) = held else {
            return refused(404, "Not Found", &format!("Rule {id} not found"));
        };
        let rule = &mut self.rules[position];
        (rule.site, rule.data) = sent(asked);
        Reply::json(200, &json!({"data": rule.listed()}))
    }

    /// `DELETE` with a filter of ids: an `Active` rule is only disabled.
    fn delete(&mut self, asked: &Asked) -> Reply {
        let body = asked.json();
        let ids: Vec<u64> = body["filter"]["ids"]
            .as_array()
            .and_then(|ids| ids.iter().map(Value::as_u64).collect())
            .unwrap_or_else(|| unmodelled("SentinelOne console", asked));
        for id in &ids {
            let Some(position) = self.position(*id) else {
                let detail = format!("Could not find rule with id: {id}");
                return refused(400, "Invalid user input", &detail);
            };
            if self.rules[position].active() {
                let data = &mut self.rules[position].data;
                data.insert("status".into(), "Disabled".into());
            } else {
                self.rules.remove(position);
            }
        }
        Reply::json(200, &json!({"data": {"affected": ids.len()}}))
    }
}

/// The site and the `data` a create or an update names.
fn sent(asked: &Asked) -> (String, Map<String, Value>) {
    let body = asked.json();
    match (&body["filter"]["siteIds"][0], &body["data"]) {
        (Value::String(site), Value::Object(data)) => (site.clone(), data.clone()),
        _ => unmodelled("SentinelOne console", asked),
    }
}

fn refused(status: u16, title: &str, detail: &str) -> Reply {
    let error = json!({"code": u32::from(status) * 10_000, "title": title, "detail": detail});
    Reply::json(status, &json!({"errors": [error]}))
}

/// The uuid on the last line of a rule's description, `opentide: <uuid>`.
fn marker(data: &Map<String, Value>) -> Option<String> {
    let text = data.get("description")?.as_str()?;
    let last = text.lines().map(str::trim).rfind(|line| !line.is_empty())?;
    Some(last.strip_prefix("opentide: ")?.to_owned())
}

impl Vendor for SentinelOne {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let rule = asked.path.strip_prefix(RULES);
        match (asked.method.as_str(), rule) {
            ("GET", Some("")) => self.list(asked),
            ("POST", Some("")) => {
                let (site, data) = sent(asked);
                Reply::json(200, &json!({"data": self.create(site, data).listed()}))
            }
            ("DELETE", Some("")) => self.delete(asked),
            ("PUT", Some(rule)) => match rule.strip_prefix('/') {
                Some(id) => self.replace(id, asked),
                None => unmodelled("SentinelOne console", asked),
            },
            _ => unmodelled("SentinelOne console", asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.rules
            .iter()
            .map(|rule| {
                let mut data = rule.data.clone();
                data.remove("status");
                Remote {
                    id: rule.id.to_string(),
                    marker: marker(&rule.data),
                    name: rule.data["name"].as_str().unwrap_or_default().to_owned(),
                    enabled: rule.active(),
                    body: json!({"site": rule.site, "data": data}),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        let data = json!({"name": name, "description": "Made by hand.", "status": "Active",
            "severity": "Low", "queryType": "events", "queryLang": "2.0",
            "expirationMode": "Permanent", "s1ql": "event.type = 'Process Creation'"});
        let data = data.as_object().expect("an object").clone();
        Some(self.create("77".to_owned(), data).id.to_string())
    }

    fn person_deletes(&mut self, id: &str) {
        self.rules.retain(|rule| rule.id.to_string() != id);
    }
}

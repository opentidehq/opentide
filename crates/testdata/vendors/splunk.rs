//! A Splunk app: saved searches under their names.
//!
//! From `tests/cassettes/splunk/tenant.py` and `deploy.json`, from the feed
//! `crates/opentide-cli/tests/deploy_splunk_rename.rs` answers, and from the
//! specifications: `specs/platforms/splunk-1.0.md` ("Deploy", "Drift") and
//! `fixtures/drift/splunk/held/as_splunk_answers.json`.
//!
//! Four of splunkd's habits that a mock tends to leave out:
//!
//! - a boolean is kept as `1` or `0`, whichever word was sent;
//! - a `POST` to a saved search changes only the settings it names: one it
//!   leaves out keeps its value;
//! - a create takes a name and a search, so a new saved search is there
//!   before its description says whose it is;
//! - it checks a write against the settings it already holds: an empty
//!   `alert.suppress.period` is refused while `alert.suppress` is on, so
//!   throttling is turned off first ("Order of an update", #3840).
//!
//! The `409` for a name that is taken is splunkd's own wording: no recording
//! holds one.

use std::collections::BTreeMap;

use serde_json::{Value, json};

use super::{Asked, Remote, Reply, Vendor, unmodelled};

const SEARCHES: &str = "/servicesNS/nobody/search/saved/searches";
const VENDOR: &str = "Splunk app";

/// A saved search's settings, by key.
type Settings = BTreeMap<String, String>;

/// What splunkd answers for a setting nobody sent, of those the block sets.
const DEFAULTS: [(&str, &str); 5] = [
    ("actions", ""),
    ("alert.suppress", "0"),
    ("alert.suppress.period", ""),
    ("disabled", "0"),
    ("is_scheduled", "0"),
];

/// Why an empty `alert.suppress.period` is refused while `alert.suppress`
/// is on.
const NO_PERIOD: &str = "Error while validating alert.suppress.period: suppression relative \
                         time cannot be the empty string";

/// The settings a write sends, each value as splunkd keeps it.
fn sent(asked: &Asked) -> Settings {
    let kept = |value: String| match value.as_str() {
        "t" | "T" | "true" | "True" | "TRUE" | "yes" | "Yes" | "YES" => "1".to_owned(),
        "f" | "F" | "false" | "False" | "FALSE" | "no" | "No" | "NO" => "0".to_owned(),
        _ => value,
    };
    let form = asked.form().into_iter();
    form.map(|(key, value)| (key, kept(value))).collect()
}

/// One app of a Splunk server.
#[derive(Default)]
pub struct Splunk {
    /// The saved searches, in the order they were made.
    searches: Vec<(String, Settings)>,
}

impl Splunk {
    fn held(&mut self, name: &str) -> Option<&mut Settings> {
        let mut searches = self.searches.iter_mut();
        searches
            .find(|(held, _)| held == name)
            .map(|(_, settings)| settings)
    }

    /// `POST` to the collection.
    fn create(&mut self, asked: &Asked) -> Reply {
        let mut settings = sent(asked);
        let (Some(name), true) = (settings.remove("name"), settings.contains_key("search")) else {
            unmodelled(VENDOR, asked);
        };
        if self.held(&name).is_some() {
            return message(
                409,
                &format!(
                    "Unable to create saved search with name '{name}'. A saved search with that \
                     name already exists."
                ),
            );
        }
        let defaults = DEFAULTS.map(|(key, value)| (key.to_owned(), value.to_owned()));
        let settings: Settings = defaults.into_iter().chain(settings).collect();
        self.searches.push((name.clone(), settings.clone()));
        feed(201, &[(&name, &settings)])
    }

    /// `GET` of the collection: those with a field that holds `search`.
    fn list(&self, asked: &Asked) -> Reply {
        if asked.query("count") != Some("0") {
            unmodelled(VENDOR, asked);
        }
        let wanted = asked.query("search").unwrap_or_default();
        let searches = self.searches.iter();
        let found: Vec<(&str, &Settings)> = searches
            .filter(|(name, settings)| {
                name.contains(wanted) || settings.values().any(|value| value.contains(wanted))
            })
            .map(|(name, settings)| (name.as_str(), settings))
            .collect();
        feed(200, &found)
    }

    /// `GET`, `POST` or `DELETE` of the saved search *name*.
    fn one(&mut self, name: &str, asked: &Asked) -> Reply {
        let Some(settings) = self.held(name) else {
            return message(404, &format!("Could not find object id={name}"));
        };
        match asked.method.as_str() {
            "GET" if asked.query("output_mode") == Some("json") => {
                let entry = json!({"name": name, "content": settings, "acl": acl()});
                Reply::json(200, &json!({"entry": [entry]}))
            }
            "GET" => feed(200, &[(name, settings)]),
            "POST" => {
                let mut changed = settings.clone();
                changed.extend(sent(asked));
                let is =
                    |key: &str, value: &str| changed.get(key).is_some_and(|held| held == value);
                if is("alert.suppress", "1") && is("alert.suppress.period", "") {
                    return message(400, NO_PERIOD);
                }
                *settings = changed;
                feed(200, &[(name, settings)])
            }
            "DELETE" => {
                self.searches.retain(|(held, _)| held != name);
                feed(200, &[])
            }
            _ => unmodelled(VENDOR, asked),
        }
    }
}

fn acl() -> Value {
    json!({"app": "search", "owner": "nobody", "sharing": "app"})
}

/// *status* with an Atom feed of *searches*.
fn feed(status: u16, searches: &[(&str, &Settings)]) -> Reply {
    let mut entries = String::new();
    for (name, settings) in searches {
        let key = |(key, value): (&String, &String)| {
            format!("<s:key name=\"{key}\">{}</s:key>", escaped(value))
        };
        let keys: String = settings.iter().map(key).collect();
        let path = percent_encoding::utf8_percent_encode(name, percent_encoding::NON_ALPHANUMERIC);
        let name = escaped(name);
        entries.push_str(&format!(
            "<entry><title>{name}</title><link href=\"{SEARCHES}/{path}\" rel=\"alternate\"/>\
             <content type=\"text/xml\"><s:dict>{keys}<s:key name=\"eai:acl\"><s:dict>\
             <s:key name=\"app\">search</s:key><s:key name=\"owner\">nobody</s:key>\
             <s:key name=\"sharing\">app</s:key></s:dict></s:key></s:dict></content></entry>"
        ));
    }
    Reply {
        status,
        body: format!(
            "<feed xmlns=\"http://www.w3.org/2005/Atom\" \
             xmlns:s=\"http://dev.splunk.com/ns/rest\">{entries}</feed>"
        ),
    }
}

/// *status* with splunkd's message *text*.
fn message(status: u16, text: &str) -> Reply {
    let text = escaped(text);
    Reply {
        status,
        body: format!("<response><messages><msg type=\"ERROR\">{text}</msg></messages></response>"),
    }
}

fn escaped(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;")
}

/// The uuid on the last line of a description, `opentide rule <uuid>`.
fn marker(settings: &Settings) -> Option<String> {
    let last = settings.get("description")?.lines().last()?;
    Some(last.strip_prefix("opentide rule ")?.to_owned())
}

impl Vendor for Splunk {
    fn answer(&mut self, asked: &Asked) -> Reply {
        let path = asked.path.trim_end_matches('/').replace('+', " ");
        let path = percent_encoding::percent_decode_str(&path).decode_utf8_lossy();
        match (asked.method.as_str(), path.strip_prefix(SEARCHES)) {
            ("GET", Some("")) => self.list(asked),
            ("POST", Some("")) => self.create(asked),
            (_, Some(name)) => match name.strip_prefix('/') {
                Some(name) => self.one(name, asked),
                None => unmodelled(VENDOR, asked),
            },
            _ => unmodelled(VENDOR, asked),
        }
    }

    fn rules(&self) -> Vec<Remote> {
        self.searches
            .iter()
            .map(|(name, settings)| {
                let mut body = settings.clone();
                let disabled = body.remove("disabled");
                Remote {
                    id: name.clone(),
                    marker: marker(settings),
                    name: name.clone(),
                    enabled: disabled.is_none_or(|disabled| disabled == "0"),
                    body: json!(body),
                }
            })
            .collect()
    }

    fn person_creates(&mut self, name: &str) -> Option<String> {
        if self.held(name).is_some() {
            return None;
        }
        let settings = [("search", "index=web"), ("description", "Made by hand.")];
        let settings = settings.map(|(key, value)| (key.to_owned(), value.to_owned()));
        self.searches.push((name.to_owned(), settings.into()));
        Some(name.to_owned())
    }

    fn person_deletes(&mut self, id: &str) {
        self.searches.retain(|(name, _)| name != id);
    }
}

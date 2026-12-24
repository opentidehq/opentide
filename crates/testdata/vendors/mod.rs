//! Vendors in memory: tenants that remember what they were sent.
//!
//! A mock answers what a test tells it to. A vendor here keeps rules, as the
//! real one does: what a deploy created is there for the next deploy to
//! find, change, lose or duplicate. `crates/opentide-cli/tests/deploy_model.rs`
//! runs whole histories of deploys against them.
//!
//! **Where the answers come from.** Each vendor is written from the stand-in
//! its recordings were made with (`tests/cassettes/<platform>/tenant.py`),
//! the recordings (`tests/cassettes/<platform>/deploy.json`), and the
//! platform's page and `fixtures/drift/<platform>/held/` in
//! opentidehq/specifications: never from what the connector reads. A vendor
//! that answered what the connector asks for would agree with its mistakes
//! (#4447 passed its mock and failed on every real tenant).
//!
//! **A request a vendor does not model is a panic** that shows the request
//! ([`unmodelled`]), never a guess.
//!
//! To add a platform: a file here that implements [`Vendor`], then a row in
//! `crates/opentide-cli/tests/deploy_model/platforms.rs`.
//!
//! This folder is no crate: a test takes it in with
//! `#[path = "../../testdata/vendors/mod.rs"] mod vendors;`, and its crate
//! needs `serde_json`, `url` and `percent-encoding`.

pub mod bitdefender;
pub mod carbon_black;
pub mod crowdstrike;
pub mod datadog;
pub mod elastic;
pub mod exabeam;
pub mod google_secops;
pub mod graylog;
pub mod harfanglab;
pub mod microsoft_defender;
pub mod sentinel;
pub mod sentinel_one;
pub mod splunk;
pub mod sysdig;

use std::collections::BTreeMap;

use serde_json::Value;

/// A request as it reached a tenant.
#[derive(Clone, Debug)]
pub struct Asked {
    /// `GET`, `POST`, `PUT` or `DELETE`.
    pub method: String,
    /// Its path, percent-encoded as it was sent.
    pub path: String,
    /// Its query, decoded, in order.
    pub query: Vec<(String, String)>,
    /// Its body, empty when it had none.
    pub body: String,
}

impl Asked {
    /// The value of the query's *name*.
    pub fn query(&self, name: &str) -> Option<&str> {
        self.query
            .iter()
            .find(|(key, _)| key == name)
            .map(|(_, value)| value.as_str())
    }

    /// Its body as JSON.
    ///
    /// # Panics
    ///
    /// The body is not JSON: a vendor would refuse it, and a test wants to
    /// see it.
    pub fn json(&self) -> Value {
        serde_json::from_str(&self.body).unwrap_or_else(|error| panic!("{error} in {self}"))
    }

    /// Its body as an HTML form's fields.
    pub fn form(&self) -> BTreeMap<String, String> {
        let fields = url::form_urlencoded::parse(self.body.as_bytes());
        fields.into_owned().collect()
    }

    /// Whether it changes no rule: it reads (a JSON-RPC listing is a `POST`),
    /// or it is CrowdStrike's sign-in.
    pub fn reads(&self) -> bool {
        self.method == "GET"
            || self.path == "/oauth2/token"
            || self.body.contains("\"getCustomRulesList\"")
    }
}

impl std::fmt::Display for Asked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {}", self.method, self.path)?;
        for (index, (name, value)) in self.query.iter().enumerate() {
            let mark = if index == 0 { '?' } else { '&' };
            write!(f, "{mark}{name}={value}")?;
        }
        if !self.body.is_empty() {
            write!(f, " {}", self.body)?;
        }
        Ok(())
    }
}

/// A tenant's answer.
#[derive(Clone, Debug)]
pub struct Reply {
    /// Its HTTP status.
    pub status: u16,
    /// Its body.
    pub body: String,
}

impl Reply {
    /// *status* with *body* as JSON.
    pub fn json(status: u16, body: &Value) -> Self {
        Self {
            status,
            body: body.to_string(),
        }
    }
}

/// A rule as a tenant holds it.
#[derive(Clone, Debug, PartialEq)]
pub struct Remote {
    /// What the vendor addresses it by.
    pub id: String,
    /// The uuid of the opentide rule whose marker it carries.
    pub marker: Option<String>,
    /// Its name.
    pub name: String,
    /// Whether it runs.
    pub enabled: bool,
    /// Every member a person or a deploy wrote, without those the vendor
    /// writes itself (ids, dates, counters) and the one `enabled` reads: two
    /// tenants that were given the same rule hold equal bodies, whether it
    /// runs or not.
    pub body: Value,
}

impl std::fmt::Display for Remote {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let runs = if self.enabled { "on" } else { "off" };
        let marker = self.marker.as_deref().unwrap_or("no marker");
        write!(
            f,
            "{} {:?} ({runs}, {marker}) {}",
            self.id, self.name, self.body
        )
    }
}

/// One tenant of a vendor, with its rules.
pub trait Vendor: Send {
    /// Takes *asked*, changes the rules it holds, and answers.
    ///
    /// # Panics
    ///
    /// It does not model *asked*.
    fn answer(&mut self, asked: &Asked) -> Reply;

    /// Every rule it holds, in the order they were made.
    fn rules(&self) -> Vec<Remote>;

    /// A person makes a rule named *name* in the vendor's console: its id, or
    /// `None` when the vendor keeps names unique and this one is taken. It
    /// carries no marker of opentide's.
    fn person_creates(&mut self, name: &str) -> Option<String>;

    /// A person deletes the rule *id* in the vendor's console.
    fn person_deletes(&mut self, id: &str);
}

/// Refuses to guess what *vendor* answers to *asked*.
///
/// # Panics
///
/// Always.
pub fn unmodelled(vendor: &str, asked: &Asked) -> ! {
    panic!("the {vendor} of crates/testdata/vendors does not model this request: {asked}")
}

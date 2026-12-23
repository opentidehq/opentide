//! What the model needs to know of each platform. A row here and a vendor in
//! `crates/testdata/vendors/` add a platform to it.

use super::rules::Rule;
use super::vendors::Vendor;
use super::vendors::elastic::Elastic;
use super::vendors::graylog::Graylog;
use super::vendors::sentinel_one::SentinelOne;
use super::vendors::splunk::Splunk;

/// A platform of the model.
pub struct Platform {
    /// Its id, as `--platform` takes it.
    pub id: &'static str,
    /// The `[tenants.setup]` of a tenant at *host*.
    pub setup: fn(host: &str) -> String,
    /// The variables the setup names, with their values.
    pub secrets: &'static [(&'static str, &'static str)],
    /// The members of a rule's platform block after its `status`, each line
    /// indented by four spaces.
    pub block: fn(&Rule) -> String,
    /// A tenant that holds nothing.
    pub empty: fn() -> Box<dyn Vendor>,
    /// Where the default branch's copy of a rule is on a tenant.
    pub address: Address,
    /// Whether a deploy leaves a rule alone that the tenant already holds as
    /// it would send it (docs/cli/deploy.md, "Unchanged rules").
    pub compares: bool,
}

impl Platform {
    /// The file of *rule*.
    pub fn yaml(&self, rule: &Rule) -> String {
        rule.yaml(self.id, &(self.block)(rule))
    }
}

/// How opentide finds a rule it deployed.
#[derive(Clone, Copy)]
pub enum Address {
    /// By the id the vendor gave it, which deployment state records.
    Recorded,
    /// By an id opentide derives from the rule's file.
    Derived(fn(&Rule) -> String),
}

/// SentinelOne: the console gives each rule its id.
pub const SENTINEL_ONE: Platform = Platform {
    id: "sentinel_one",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\naccount_id = 4242\nsite_id = 77\napi_token \
             = \"$S1_API_TOKEN\"\n"
        )
    },
    secrets: &[("S1_API_TOKEN", "token")],
    block: |rule| {
        let cool_off = if rule.optional {
            "      cool_off: 30m\n"
        } else {
            ""
        };
        format!(
            "    condition:\n      type: Single Event\n      single_event:\n        query: \
             src.process.name = 'tool-{}.exe'\n{cool_off}    response:\n      treat_as_threat: \
             Malicious\n      network_quarantine: false\n",
            rule.query
        )
    },
    empty: || Box::<SentinelOne>::default(),
    address: Address::Recorded,
    compares: false,
};

/// Elastic Security: a rule is at its uuid.
pub const ELASTIC: Platform = Platform {
    id: "elastic",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\nelasticsearch_url = \
             \"https://{host}\"\napi_key = \"$ELASTIC_API_KEY\"\nspace = \"soc\"\nindex = \
             [\"logs-*\"]\n"
        )
    },
    secrets: &[("ELASTIC_API_KEY", "key")],
    block: |rule| {
        let max_alerts = if rule.optional {
            "      max_alerts: 50\n"
        } else {
            ""
        };
        format!(
            "    schema: platform::elastic::1.0\n    type: query\n    language: kuery\n    \
             query: 'process.name: \"tool-{}.exe\"'\n    scheduling:\n      \
             interval: 5m\n      lookback: 1m\n{max_alerts}",
            rule.query
        )
    },
    empty: || Box::<Elastic>::default(),
    address: Address::Derived(|rule| rule.letter.uuid()),
    compares: true,
};

/// Splunk: a saved search is at its name, which is its rule's.
pub const SPLUNK: Platform = Platform {
    id: "splunk",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"{host}\"\nport = 8089\napp = \"search\"\ntoken = \"$SPLUNK_TOKEN\"\n"
        )
    },
    secrets: &[("SPLUNK_TOKEN", "token")],
    block: |rule| {
        let throttling = if rule.optional {
            "    trigger:\n      throttling:\n        duration: 1h\n"
        } else {
            ""
        };
        format!(
            "    query: index=main tool={}\n    scheduling:\n      schedule:\n        \
             cron: \"0 * * * *\"\n{throttling}",
            rule.query
        )
    },
    empty: || Box::<Splunk>::default(),
    address: Address::Derived(Rule::title),
    compares: true,
};

/// Graylog: the server gives each definition its id.
pub const GRAYLOG: Platform = Platform {
    id: "graylog",
    setup: |host| {
        format!("ssl = true\nurl = \"https://{host}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = []\n")
    },
    secrets: &[("GRAYLOG_TOKEN", "token")],
    block: |rule| {
        let summary = if rule.optional {
            "    summary: A process ran\n"
        } else {
            ""
        };
        format!(
            "    query: process_name:tool{}.exe\n    schedule:\n      window: 5m\n      every: \
             5m\n{summary}",
            rule.query
        )
    },
    empty: || Box::<Graylog>::default(),
    address: Address::Recorded,
    compares: false,
};

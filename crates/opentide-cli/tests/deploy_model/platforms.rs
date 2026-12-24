//! What the model needs to know of each platform. A row here and a vendor in
//! `crates/testdata/vendors/` add a platform to it.

use serde_json::json;

use super::rules::{Letter, Rule, title};
use super::vendors::elastic::Elastic;
use super::vendors::graylog::Graylog;
use super::vendors::sentinel_one::SentinelOne;
use super::vendors::splunk::Splunk;
use super::vendors::sysdig::Sysdig;
use super::vendors::{Remote, Vendor};

/// A platform of the model.
pub struct Platform {
    /// Its id, as `--platform` takes it.
    pub id: &'static str,
    /// The `[tenants.setup]` of a tenant at *host*.
    pub setup: fn(host: &str) -> String,
    /// The variables the setup names, with their values.
    pub secrets: &'static [(&'static str, &'static str)],
    /// The query of a rule whose query is this number.
    pub query: fn(u32) -> String,
    /// The members of a rule's platform block after its `status`, with this
    /// query, each line indented by four spaces.
    pub block: fn(&Rule, &str) -> String,
    /// The name a tenant holds a rule under.
    pub name: fn(&Rule) -> String,
    /// What a production job that turns a rule off leaves of the copy that
    /// ran: `None` when it can only delete it.
    pub turned_off: fn(Remote) -> Option<Remote>,
    /// A tenant that holds none of opentide's rules.
    pub empty: fn() -> Box<dyn Vendor>,
    /// Where the default branch's copy of a rule is on a tenant.
    pub address: Address,
    /// Whether a deploy leaves a rule alone that the tenant already holds as
    /// it would send it (docs/cli/deploy.md, "Unchanged rules").
    pub compares: bool,
    /// Whether a rule keeps its name and its kind on a tenant for good. A new
    /// one is then another rule, which takes the first one's place, and a rule
    /// no state names is looked for under the name its file has
    /// (docs/cli/deploy.md, "Rules found by their marker").
    pub keeps_names: bool,
    /// Trouble may meet any of this many first requests of a job.
    pub requests: u8,
}

impl Platform {
    /// The file of *rule*.
    pub fn yaml(&self, rule: &Rule) -> String {
        rule.yaml(self.id, &(self.block)(rule, &(self.query)(rule.query)))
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

/// The copy that ran, turned off.
fn turned_off(copy: Remote) -> Option<Remote> {
    Some(Remote {
        enabled: false,
        ..copy
    })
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
    query: |number| format!("src.process.name = 'tool-{number}.exe'"),
    block: |rule, query| {
        let cool_off = if rule.optional {
            "      cool_off: 30m\n"
        } else {
            ""
        };
        format!(
            "    condition:\n      type: Single Event\n      single_event:\n        query: \
             {query}\n{cool_off}    response:\n      treat_as_threat: \
             Malicious\n      network_quarantine: false\n"
        )
    },
    name: Rule::title,
    turned_off,
    empty: || Box::<SentinelOne>::default(),
    address: Address::Recorded,
    compares: false,
    keeps_names: false,
    requests: 6,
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
    query: |number| format!("process.name: \"tool-{number}.exe\""),
    block: |rule, query| {
        let max_alerts = if rule.optional {
            "      max_alerts: 50\n"
        } else {
            ""
        };
        format!(
            "    schema: platform::elastic::1.0\n    type: query\n    language: kuery\n    \
             query: '{query}'\n    scheduling:\n      \
             interval: 5m\n      lookback: 1m\n{max_alerts}"
        )
    },
    name: Rule::title,
    turned_off,
    empty: || Box::<Elastic>::default(),
    address: Address::Derived(|rule| rule.letter.uuid()),
    compares: true,
    keeps_names: false,
    requests: 6,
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
    query: |number| format!("index=main tool={number}"),
    block: |rule, query| {
        let throttling = if rule.optional {
            "    trigger:\n      throttling:\n        duration: 1h\n"
        } else {
            ""
        };
        format!(
            "    query: {query}\n    scheduling:\n      schedule:\n        \
             cron: \"0 * * * *\"\n{throttling}"
        )
    },
    name: Rule::title,
    turned_off,
    empty: || Box::<Splunk>::default(),
    address: Address::Derived(Rule::title),
    compares: true,
    keeps_names: false,
    requests: 6,
};

/// Graylog: the server gives each definition its id.
pub const GRAYLOG: Platform = Platform {
    id: "graylog",
    setup: |host| {
        format!("ssl = true\nurl = \"https://{host}\"\ntoken = \"$GRAYLOG_TOKEN\"\nstreams = []\n")
    },
    secrets: &[("GRAYLOG_TOKEN", "token")],
    query: |number| format!("process_name:tool{number}.exe"),
    block: |rule, query| {
        let summary = if rule.optional {
            "    summary: A process ran\n"
        } else {
            ""
        };
        format!(
            "    query: {query}\n    schedule:\n      window: 5m\n      every: \
             5m\n{summary}"
        )
    },
    name: Rule::title,
    turned_off,
    empty: || Box::<Graylog>::default(),
    address: Address::Recorded,
    compares: false,
    keeps_names: false,
    requests: 6,
};

/// Sysdig: the account gives each rule its id, and a rule runs while a policy
/// holds it. `toggle field` makes the block a tuning of one of Sysdig's own
/// rules (`append_to_rule`), or a rule of its own again, and an edit adds an
/// exception and a policy of the block's own, or takes both out.
pub const SYSDIG: Platform = Platform {
    id: "sysdig",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\napi_token = \
             \"$SYSDIG_SECURE_API_TOKEN\"\n[[tenants.setup.policies]]\nid = 7\nname = \
             \"opentide managed detections\"\n"
        )
    },
    secrets: &[("SYSDIG_SECURE_API_TOKEN", "token")],
    query: |number| format!("proc.name = tool{number}"),
    block: |rule, query| {
        let edited = rule.query % 2 == 0;
        let (mut block, policies) = if tunes(rule) {
            let base = base(&rule.title());
            let block = format!("    append_to_rule: {base}\n    condition: and not {query}\n");
            (block, "")
        } else {
            let block = format!("    condition: spawned_process and {query}\n");
            (block, "    policies: [8]\n")
        };
        if edited {
            block.push_str(policies);
            block.push_str(
                "    exceptions:\n    - name: backups\n      fields: proc.pname\n      \
                 values: [backup]\n",
            );
        }
        block
    },
    name: |rule| {
        if tunes(rule) {
            base(&rule.title())
        } else {
            rule.title()
        }
    },
    // It leaves its policies, and its tags say it is no longer stable; a
    // tuning joins none, and is deleted (sysdig-1.1, "Disable" and "Tags").
    turned_off: |mut copy| {
        if is_tuning(&copy) {
            return None;
        }
        copy.enabled = false;
        copy.body["policies"] = json!([]);
        for tag in copy.body["tags"].as_array_mut()? {
            if tag == "maturity_stable" {
                *tag = json!("maturity_sandbox");
            }
        }
        Some(copy)
    },
    empty: || {
        let letters = Letter::ALL.into_iter();
        let titles = letters.flat_map(|letter| (1..=3).map(move |number| title(letter, number)));
        let bases: Vec<String> = titles.map(|title| base(&title)).collect();
        Box::new(Sysdig::with_default_rules(&bases))
    },
    address: Address::Recorded,
    compares: true,
    keeps_names: true,
    requests: 14,
};

/// Whether *rule*'s Sysdig block is a tuning.
fn tunes(rule: &Rule) -> bool {
    !rule.optional
}

/// The rule of Sysdig's own that the rule named *title* tunes.
fn base(title: &str) -> String {
    format!("Default {title}")
}

/// Whether *copy* tunes the rule of its name.
fn is_tuning(copy: &Remote) -> bool {
    copy.body["details"]["append"] == true
}

/// The rule *copy* is a copy of: the one whose marker it carries. A Sysdig
/// tuning carries none ("A tuning carries no marker", sysdig-1.1), so it is
/// the rule's that tunes what it tunes: no other rule of a history does, and
/// no person.
pub fn owner(copy: &Remote) -> Option<Letter> {
    if let Some(marker) = &copy.marker {
        return Letter::of(marker);
    }
    let tuned = copy.name.strip_prefix("Default ")?;
    let mut letters = Letter::ALL.into_iter().filter(|_| is_tuning(copy));
    letters.find(|letter| (1..=3).any(|number| title(*letter, number) == tuned))
}

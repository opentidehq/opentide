//! What the model needs to know of each platform. A row here and a vendor in
//! `crates/testdata/vendors/` add a platform to it.

use std::sync::Arc;
use std::time::Duration;

use opentide_connectors::connector::Registry;
use opentide_connectors::pace::Pacer;
use serde_json::json;

use super::pipeline::Layout;
use super::rules::{Letter, Rule, title};
use super::vendors::bitdefender::Bitdefender;
use super::vendors::carbon_black::CarbonBlack;
use super::vendors::crowdstrike::Crowdstrike;
use super::vendors::datadog::Datadog;
use super::vendors::elastic::Elastic;
use super::vendors::exabeam::Exabeam;
use super::vendors::google_secops::GoogleSecops;
use super::vendors::graylog::Graylog;
use super::vendors::harfanglab::Harfanglab;
use super::vendors::microsoft_defender::{MicrosoftDefender, directory};
use super::vendors::sentinel::Sentinel;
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
    /// Whether a production job that turns a rule off sends the switch alone,
    /// so that the copy keeps what it held, and not what the rule's file says
    /// now: datadog-1.0, "Deployment" (`DISABLEMENT`) and "Drift read-back"
    /// ("A rule held disabled is in sync whatever else it holds").
    pub turns_off_in_place: bool,
    /// A tenant that holds none of opentide's rules.
    pub empty: fn() -> Box<dyn Vendor>,
    /// Where the default branch's copy of a rule is on a tenant.
    pub address: Address,
    /// Whether a deploy leaves a rule alone that the tenant already holds as
    /// it would send it (docs/cli/deploy-results.md, "Unchanged rules").
    pub compares: bool,
    /// Whether a rule keeps its name and its kind on a tenant for good. A new
    /// one is then another rule, which takes the first one's place, and a rule
    /// no state names is looked for under the name its file has
    /// (docs/cli/deploy-cleanup.md, "Rules found by their marker").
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
    /// Some of its rules by a derived id, and the others by the id the vendor
    /// gave: `None` for those.
    Mixed(fn(&Rule) -> Option<String>),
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
    turns_off_in_place: false,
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
    turns_off_in_place: false,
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
    turns_off_in_place: false,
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
    turns_off_in_place: false,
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
    turns_off_in_place: false,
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

/// Datadog: the organisation gives each rule its id, and its tag marks it.
/// The optional field is a schedule, which only an explicit `null` takes off a
/// rule.
pub const DATADOG: Platform = Platform {
    id: "datadog",
    setup: |host| {
        format!(
            "api_url = \"https://{host}\"\napi_key = \"$DD_API_KEY\"\napp_key = \
             \"$DD_APP_KEY\"\n"
        )
    },
    secrets: &[("DD_API_KEY", "key"), ("DD_APP_KEY", "key")],
    query: |number| format!("source:okta @process.name:tool{number}.exe"),
    block: |rule, query| {
        let schedule = if rule.optional {
            "    schedule:\n      rrule: FREQ=HOURLY;INTERVAL=1\n      timezone: Europe/Paris\n"
        } else {
            ""
        };
        format!(
            "    queries:\n    - name: a\n      query: '{query}'\n    detection:\n      \
             method: threshold\n      window: 5m\n    cases:\n    - condition: a > 0\n\
             {schedule}"
        )
    },
    name: Rule::title,
    turned_off,
    turns_off_in_place: true,
    empty: || Box::<Datadog>::default(),
    address: Address::Recorded,
    compares: true,
    keeps_names: false,
    requests: 6,
};

/// CrowdStrike: Falcon gives each rule its id, and the description's last
/// line marks it. The optional field is a stop bound, which only a delete and
/// a create take off a rule.
pub const CROWDSTRIKE: Platform = Platform {
    id: "crowdstrike",
    setup: |host| {
        let (api, customer) = match host.split('.').next() {
            Some("production") => ("US-1", "aaaa"),
            Some("staging") => ("US-2", "bbbb"),
            _ => ("EU-1", "cccc"),
        };
        format!(
            "api = \"{api}\"\ncustomer_id = \"{customer}-42\"\nclient_id = \
             \"$CROWDSTRIKE_CLIENT_ID\"\nclient_secret = \"$CROWDSTRIKE_CLIENT_SECRET\"\n"
        )
    },
    secrets: &[
        ("CROWDSTRIKE_CLIENT_ID", "id"),
        ("CROWDSTRIKE_CLIENT_SECRET", "secret"),
    ],
    query: |number| format!("#event_simpleName=ProcessRollup2 FileName=tool{number}.exe"),
    block: |rule, query| {
        let end = if rule.optional {
            "      end: \"2030-01-01T00:00:00Z\"\n"
        } else {
            ""
        };
        format!(
            "    schema: platform::crowdstrike::1.0\n    query: '{query}'\n    details:\n      \
             trigger: summary\n      outcome: detection\n    schedule:\n      frequency: 1h\n      \
             lookback: 2h\n{end}"
        )
    },
    name: Rule::title,
    turned_off,
    turns_off_in_place: false,
    empty: || Box::<Crowdstrike>::default(),
    address: Address::Recorded,
    compares: true,
    keeps_names: false,
    requests: 6,
};

/// Whether a production job replaces *copy* by deleting it and then creating
/// it again, so that for a moment neither runs: a CrowdStrike `stop_on` to
/// take off (docs/cli/deploy.md, "the rule is deleted (`DELETE ?ids=`) and
/// created again").
pub fn deletes_first(platform: &Platform, copy: &Remote, expected: &Remote) -> bool {
    platform.id == CROWDSTRIKE.id && without_kept(platform, copy, expected) != *copy
}

/// *copy* without what a run that cannot persist state leaves on the copy
/// production runs: a CrowdStrike `stop_on` the block no longer sets, which
/// only a delete and a create take off (docs/cli/deploy.md, "A `stop_on` the
/// tenant holds").
pub fn without_kept(platform: &Platform, copy: &Remote, expected: &Remote) -> Remote {
    let mut copy = copy.clone();
    if platform.id == CROWDSTRIKE.id
        && expected.body["operation"].get("stop_on").is_none()
        && let Some(operation) = copy.body["operation"].as_object_mut()
    {
        operation.remove("stop_on");
    }
    copy
}

/// GravityZone: the company gives each rule its id, and its tag marks it. The
/// optional field is the alert filter, which only an explicit `[]` takes off.
pub const BITDEFENDER: Platform = Platform {
    id: "bitdefender",
    setup: |host| {
        format!("ssl = true\nurl = \"https://{host}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n")
    },
    secrets: &[("GRAVITYZONE_API_KEY", "key")],
    query: |number| format!("*tool{number}.exe*"),
    block: |rule, query| {
        let alert = if rule.optional {
            "      alert: Suspicious\n"
        } else {
            ""
        };
        format!(
            "    schema: platform::bitdefender::1.0\n    detection:\n      target: process\n      \
             criteria:\n      - field: Process.CommandLine\n        contains: '{query}'\n{alert}"
        )
    },
    name: Rule::title,
    turned_off,
    turns_off_in_place: false,
    empty: || Box::<Bitdefender>::default(),
    address: Address::Recorded,
    compares: false,
    keeps_names: false,
    requests: 6,
};

/// Whether a job that got no answer to a create may find the rule it made and
/// say it adopted it: bitdefender-1.0, "A create gets no answer" ("the first
/// create succeeded, and the rule is adopted").
pub fn adopts_its_own_create(platform: &Platform) -> bool {
    platform.id == BITDEFENDER.id
}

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

/// Exabeam: the tenant gives each rule its id.
pub const EXABEAM: Platform = Platform {
    id: "exabeam",
    setup: |host| {
        format!(
            "ssl = true\nregion = \"eu\"\napi_url = \"https://{host}\"\nclient_id = \
             \"$EXABEAM_CLIENT_ID\"\nclient_secret = \"$EXABEAM_CLIENT_SECRET\"\n"
        )
    },
    secrets: &[
        ("EXABEAM_CLIENT_ID", "id"),
        ("EXABEAM_CLIENT_SECRET", "secret"),
    ],
    query: |number| format!("user:\"tool-{number}\""),
    block: |rule, query| {
        let suppression = if rule.optional {
            "    suppression:\n      for: 1h\n"
        } else {
            ""
        };
        format!(
            "    schema: platform::exabeam::1.0\n    sequences:\n      - query: \
             '{query}'\n{suppression}"
        )
    },
    name: Rule::title,
    turned_off,
    empty: || Box::<Exabeam>::default(),
    address: Address::Recorded,
    compares: false,
    keeps_names: false,
    turns_off_in_place: false,
    requests: 6,
};

/// Google SecOps: the instance gives each rule its id. A rule to remove is
/// deleted, not archived as is the default.
pub const GOOGLE_SECOPS: Platform = Platform {
    id: "google_secops",
    setup: |host| {
        format!(
            "ssl = true\nendpoint = \"https://{host}\"\nproject = \"acme\"\nlocation = \
             \"eu\"\ninstance = \"{}\"\ndeletion = \"delete\"\n",
            // An instance of its own: the connector knows a backend by it.
            host.trim_end_matches(".invalid")
        )
    },
    // No tenant names a key: the token is the metadata server's, which the
    // wire answers itself.
    secrets: &[],
    query: |number| format!("$e.principal.process.file.full_path = \"tool{number}.exe\""),
    block: |rule, query| {
        let outcome = if rule.optional {
            "    outcome: |\n      $risk_score = 70\n"
        } else {
            ""
        };
        format!("    events: |\n      {query}\n    condition: |\n      $e\n{outcome}")
    },
    name: |rule| rule.title().to_lowercase().replace(' ', "_"),
    turned_off: |mut copy| {
        copy.enabled = false;
        copy.body["alerting"] = json!(false);
        Some(copy)
    },
    turns_off_in_place: false,
    empty: || Box::<GoogleSecops>::default(),
    address: Address::Recorded,
    compares: true,
    keeps_names: false,
    requests: 8,
};

/// Microsoft Defender: a rule is at `opentide-` and its uuid. The tenant's id
/// is made of its host's name, by which the wire knows whom Graph is asked for.
pub const MICROSOFT_DEFENDER: Platform = Platform {
    id: "microsoft_defender",
    setup: |host| {
        format!(
            "ssl = true\ntenant_id = \"{}\"\nclient_id = \"$MDE_CLIENT_ID\"\nclient_secret \
             = \"$MDE_CLIENT_SECRET\"\n",
            directory(host.trim_end_matches(".invalid"))
        )
    },
    secrets: &[("MDE_CLIENT_ID", "id"), ("MDE_CLIENT_SECRET", "secret")],
    query: |number| format!("DeviceProcessEvents | where FileName == \"tool{number}.exe\""),
    block: |rule, query| {
        let alert = if rule.optional {
            "    alert:\n      recommendation: Look at the process\n"
        } else {
            ""
        };
        format!(
            "    query: {query}\n    schedule:\n      frequency: 1H\n      lookback: \
             4H\n{alert}"
        )
    },
    name: Rule::title,
    turned_off,
    turns_off_in_place: false,
    empty: || Box::<MicrosoftDefender>::default(),
    address: Address::Derived(|rule| format!("opentide-{}", rule.letter.uuid())),
    compares: true,
    keeps_names: false,
    requests: 6,
};

/// HarfangLab: a rule is a Sigma rule at its uuid, or a YARA file under an id
/// the console gives (harfanglab-1.0, "Sigma rules", "YARA files"). `toggle
/// field` makes the block the other kind.
pub const HARFANGLAB: Platform = Platform {
    id: "harfanglab",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n\
             sigma_source_id = \"src-sigma\"\nyara_source_id = \"src-yara\"\n"
        )
    },
    secrets: &[("HARFANGLAB_API_TOKEN", "token")],
    query: |number| format!("tool{number}.exe"),
    block: |rule, query| {
        if is_sigma(rule) {
            format!(
                "    schema: platform::harfanglab::1.0\n    sigma:\n      logsource:\n        \
                 category: process_creation\n        product: windows\n      selections:\n        \
                 - name: selection\n          field: Image\n          value: {query}\n          \
                 modifiers: [endswith]\n      condition: selection\n"
            )
        } else {
            format!(
                "    schema: platform::harfanglab::1.0\n    yara:\n      meta:\n        \
                 context: [file]\n        os: Windows\n      strings: |\n        \
                 $a = \"{query}\" ascii\n      condition: |\n        $a\n"
            )
        }
    },
    name: Rule::title,
    // "Written disabled" ("Deploy").
    turned_off: |mut copy| {
        copy.enabled = false;
        copy.body["global_state"] = json!("disabled");
        copy.body["block_on_agent"] = json!(false);
        copy.body["quarantine_on_agent"] = json!(false);
        Some(copy)
    },
    turns_off_in_place: false,
    empty: || Box::<Harfanglab>::default(),
    address: Address::Mixed(|rule| is_sigma(rule).then(|| rule.letter.uuid())),
    compares: false,
    keeps_names: false,
    requests: 6,
};

/// Whether *copy* is of the other kind than *rule*'s block: a change of kind
/// leaves such a copy on a tenant, "not retired automatically; it is removed
/// by hand" (harfanglab-1.0, "A change of kind"; "Deploy MUST NOT delete the
/// rule of the other kind"). Never, on any other platform.
pub fn of_the_other_kind(platform: &Platform, copy: &Remote, rule: &Rule) -> bool {
    let kind = if is_sigma(rule) { "sigma" } else { "yara" };
    platform.id == HARFANGLAB.id && copy.body["kind"] != kind
}

/// Whether *rule*'s HarfangLab block is a Sigma rule.
fn is_sigma(rule: &Rule) -> bool {
    rule.optional
}

impl Platform {
    /// Whether a production job makes a `DISABLED` rule on a tenant that has
    /// no copy of it, where the address is derived. Microsoft Defender does
    /// not: "On a `404` that is the rule's not-found, no create"
    /// (microsoft-defender-1.0, "Deploy").
    pub fn creates_disabled(&self) -> bool {
        self.id != MICROSOFT_DEFENDER.id
    }

    /// Whether a rule to disable that no tenant holds stays unmade: where the
    /// tenant gives the id, and on Defender. A HarfangLab Sigma rule is at its
    /// uuid and "is created or updated" (harfanglab-1.0, "Deploy").
    pub fn disables_only_what_is_there(&self, rule: &Rule) -> bool {
        match self.address {
            Address::Recorded => true,
            Address::Derived(_) => !self.creates_disabled(),
            Address::Mixed(address) => address(rule).is_none(),
        }
    }
}

/// The connectors a job of *platform* runs with. Exabeam's paces the whole
/// process at 100 requests a real minute, and Bitdefender's at 5 creates and
/// deletes, which the histories of a run share: theirs are not paced.
pub fn registry(platform: &Platform, env: &opentide_connectors::Environment) -> Registry {
    let pacer = Arc::new(Pacer::new(1_000_000, Duration::from_secs(1)));
    let mut registry = Registry::new();
    let _ = if platform.id == EXABEAM.id {
        registry.register(Box::new(opentide_connectors::exabeam::Exabeam::with_pacer(
            pacer,
        )))
    } else if platform.id == BITDEFENDER.id {
        registry.register(Box::new(
            opentide_connectors::bitdefender::Bitdefender::with_pacer(pacer),
        ))
    } else {
        return opentide_connectors::builtin_with(env);
    };
    registry
}

/// Carbon Black Cloud: a rule is the report that holds its uuid as its IOC.
pub const CARBON_BLACK_CLOUD: Platform = Platform {
    id: "carbon_black_cloud",
    setup: |host| {
        format!(
            "ssl = true\nurl = \"https://{host}\"\norg_key = \"ORGKEY01\"\ntoken = \
             \"$CBC_TOKEN\"\nwatchlist = \"opentide\"\n"
        )
    },
    secrets: &[("CBC_TOKEN", "token")],
    query: |number| format!("process_name:tool{number}.exe"),
    block: |rule, query| {
        let tags = if rule.optional {
            "    tags:\n      - windows\n"
        } else {
            ""
        };
        format!("    query: {query}\n{tags}")
    },
    name: Rule::title,
    // A disable deletes the report (carbon-black-cloud-1.0, "Deploy").
    turned_off: |_| None,
    turns_off_in_place: false,
    empty: || Box::<CarbonBlack>::default(),
    address: Address::Derived(|rule| rule.letter.uuid()),
    compares: true,
    keeps_names: false,
    requests: 8,
};

impl Platform {
    /// Whether a production job leaves the rule of a deleted file on the
    /// tenant, and no state names it: "Retiring deleted rules", Carbon Black
    /// Cloud, "Not supported: the row is `skipped`; the report is removed from
    /// the watchlist by hand" (opentidehq/specifications, deployment.md).
    pub fn leaves_deleted_rules(&self) -> bool {
        self.id == CARBON_BLACK_CLOUD.id
    }

    /// Whether a pull request that renames production's rule, on a tenant
    /// production uses, writes nothing and its row is `skipped`: "When there is
    /// none and another report holds the rule's IOC, it writes nothing"
    /// (docs/cli/deploy.md, Carbon Black Cloud).
    pub fn skips_a_renamed_preview(&self) -> bool {
        self.id == CARBON_BLACK_CLOUD.id
    }

    /// The layouts a workspace of this platform can have. Two entries for one
    /// Carbon Black Cloud organization and watchlist are refused:
    /// `carbon_black_tenant_watchlist_shared`, "Deploy MUST refuse the rule on
    /// both tenants" (carbon-black-cloud-1.0, "Requirements").
    pub fn layouts(&self) -> impl Iterator<Item = Layout> {
        let one_watchlist = self.id == CARBON_BLACK_CLOUD.id;
        let layouts = Layout::ALL.into_iter();
        layouts.filter(move |layout| !(one_watchlist && *layout == Layout::TwoNames))
    }
}

/// Microsoft Sentinel: an analytics rule is at its uuid. A tenant's directory
/// and workspace are made of its host's name, by which the wire knows whom ARM
/// is asked for.
pub const SENTINEL: Platform = Platform {
    id: "sentinel",
    setup: |host| {
        let name = host.trim_end_matches(".invalid");
        format!(
            "ssl = true\nazure_tenant_id = \"{}\"\nazure_client_id = \
             \"$AZURE_CLIENT_ID\"\nazure_client_secret = \
             \"$AZURE_CLIENT_SECRET\"\nazure_subscription_id = \"sub-1\"\nresource_group \
             = \"soc\"\nworkspace_name = \"{name}\"\n",
            directory(name)
        )
    },
    secrets: &[("AZURE_CLIENT_ID", "id"), ("AZURE_CLIENT_SECRET", "secret")],
    query: |number| format!("SecurityEvent | where Process == \"tool{number}.exe\""),
    block: |rule, query| {
        let title = if rule.optional {
            "      title: A process ran\n"
        } else {
            ""
        };
        format!(
            "    query: {query}\n    scheduling:\n      frequency: PT1H\n      lookback: \
             PT2H\n    alert:\n      suppression: false\n{title}    grouping:\n      event: \
             SingleAlert\n      alert:\n        enabled: false\n"
        )
    },
    name: Rule::title,
    turned_off,
    turns_off_in_place: false,
    empty: || Box::<Sentinel>::default(),
    address: Address::Derived(|rule| rule.letter.uuid()),
    compares: true,
    keeps_names: false,
    requests: 6,
};

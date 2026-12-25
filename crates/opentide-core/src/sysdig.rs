//! Sysdig Secure's event sources: the Falco dialects a Sysdig tenant runs,
//! and the runtime policy type each source's rules join (#3446).
//!
//! One table for every crate that needs it: opentide-schema's `SysdigConfig`
//! refuses a `source` that is not here (`sysdig_source_unknown`), or that only
//! Sysdig may write (`sysdig_source_managed_only`); opentide-compile derives a
//! rule's default output from it; the deployer joins a rule to a policy of
//! [`policy_type`]; opentide-analysis tells a Sysdig source the Falco engine
//! has no field catalogue for from one Sysdig does not run.
//!
//! Provenance (read on a Sysdig Secure SaaS tenant, EU3, 10 December 2026):
//!
//! - the sources are those Sysdig's own published rules use, read from
//!   `GET /api/secure/rules/summaries` and `GET /api/secure/rules/groups`
//!   (each rule's `details.source`; a syscall rule carries none);
//! - the policy types are the tenant's runtime policies' (#3459's live
//!   review): the `falco` type holds `syscall` and `observation` rules,
//!   every other source sits in the type of its own name, and
//!   `awscloudtrail_stateful` and `malware` are types with no rule source of
//!   their own;
//! - `aws_cloudtrail`, the upstream Falco plugin's name, is accepted by
//!   `POST /api/secure/rules` but is never validated nor run, is hidden from
//!   the summaries, and cannot join an `awscloudtrail` policy (`400 refers
//!   to a rule that does not exist`): [`ALIASES`] names what to write instead;
//! - a custom rule of `source: observation` is refused (`400 Rules with a
//!   source=observation can not be created in or modified by individual
//!   updates`): only Sysdig-managed policies hold them.

/// One event source a Sysdig tenant runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Source {
    /// The name a rule's `source` holds (`awscloudtrail`).
    pub name: &'static str,
    /// The runtime policy type the source's rules join (`falco` for
    /// `syscall`).
    pub policy_type: &'static str,
    /// Whether a custom rule may name it: `false` for a source only
    /// Sysdig-managed policies hold.
    pub custom_rules: bool,
    /// The fields written after the rule's name when a block sets no
    /// `output`, each a field the tenant's field reference
    /// (`GET /api/settings/falco/filters?eventSource=<name>`) lists for the
    /// source. Empty: the rule's name alone, as 0.23.0 deployed every source
    /// but `syscall`, `k8s_audit` and CloudTrail.
    pub output_fields: &'static str,
}

/// The source of a Sysdig block that names none.
pub const DEFAULT_SOURCE: &str = "syscall";

/// Every event source a Sysdig tenant runs, in the order Sysdig's published
/// rules use them most.
pub const SOURCES: [Source; 11] = [
    Source {
        name: "syscall",
        policy_type: "falco",
        custom_rules: true,
        output_fields: " | evt_type=%evt.type user=%user.name user_uid=%user.uid \
                         process=%proc.name proc_exepath=%proc.exepath parent=%proc.pname \
                         command=%proc.cmdline terminal=%proc.tty container_id=%container.id \
                         container_name=%container.name image=%container.image.repository",
    },
    Source {
        name: "awscloudtrail",
        policy_type: "awscloudtrail",
        custom_rules: true,
        output_fields: " | user=%ct.user region=%ct.region event=%ct.name source_ip=%ct.srcip \
                         account=%ct.user.accountid",
    },
    Source {
        name: "azure_platformlogs",
        policy_type: "azure_platformlogs",
        custom_rules: true,
        output_fields: "",
    },
    Source {
        name: "gcp_auditlog",
        policy_type: "gcp_auditlog",
        custom_rules: true,
        output_fields: "",
    },
    Source {
        name: "k8s_audit",
        policy_type: "k8s_audit",
        custom_rules: true,
        output_fields: " | user=%ka.user.name verb=%ka.verb uri=%ka.uri \
                         resource=%ka.target.resource namespace=%ka.target.namespace \
                         name=%ka.target.name response=%ka.response.code",
    },
    Source {
        name: "windows",
        policy_type: "windows",
        custom_rules: true,
        output_fields: "",
    },
    Source {
        name: "observation",
        policy_type: "falco",
        custom_rules: false,
        output_fields: "",
    },
    Source {
        name: "okta",
        policy_type: "okta",
        custom_rules: true,
        output_fields: "",
    },
    Source {
        name: "azure_entra",
        policy_type: "azure_entra",
        custom_rules: true,
        output_fields: "",
    },
    Source {
        name: "github",
        policy_type: "github",
        custom_rules: true,
        output_fields: "",
    },
    Source {
        name: "guardduty",
        policy_type: "guardduty",
        custom_rules: true,
        output_fields: "",
    },
];

/// Sysdig's runtime policy types: each source's [`Source::policy_type`], and
/// `awscloudtrail_stateful` and `malware`, which a tenant has but which hold
/// no custom Falco rule. A rule joins only a [`TARGET_POLICY_TYPES`] one.
pub const POLICY_TYPES: [&str; 12] = [
    "falco",
    "awscloudtrail",
    "awscloudtrail_stateful",
    "azure_platformlogs",
    "azure_entra",
    "gcp_auditlog",
    "github",
    "guardduty",
    "k8s_audit",
    "malware",
    "okta",
    "windows",
];

/// The policy types a custom rule may join (sysdig-1.1): [`POLICY_TYPES`]
/// less `awscloudtrail_stateful` and `malware`.
pub const TARGET_POLICY_TYPES: [&str; 10] = [
    "falco",
    "awscloudtrail",
    "azure_platformlogs",
    "azure_entra",
    "gcp_auditlog",
    "github",
    "guardduty",
    "k8s_audit",
    "okta",
    "windows",
];

/// Whether a custom rule may join a policy of `policy_type`.
pub fn is_target(policy_type: &str) -> bool {
    TARGET_POLICY_TYPES.contains(&policy_type)
}

/// Names Sysdig accepts but does not run, and the source to write instead:
/// `aws_cloudtrail` is the upstream Falco plugin's name for `awscloudtrail`.
pub const ALIASES: [(&str, &str); 1] = [("aws_cloudtrail", "awscloudtrail")];

/// The source called `name`, exactly as written.
pub fn source(name: &str) -> Option<&'static Source> {
    SOURCES.iter().find(|source| source.name == name)
}

/// The policy type a rule of `source` joins: `falco` for `syscall` and
/// `observation`, the source's own name for the others; `None` for a name
/// Sysdig does not run.
pub fn policy_type(source: &str) -> Option<&'static str> {
    self::source(source).map(|source| source.policy_type)
}

/// The source to write instead of `name`, when `name` is one of [`ALIASES`].
pub fn alias(name: &str) -> Option<&'static str> {
    ALIASES
        .iter()
        .find(|(alias, _)| *alias == name)
        .map(|(_, source)| *source)
}

/// What a block's `source` is to Sysdig.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// A source a custom rule may name.
    Custom(&'static Source),
    /// A source only Sysdig-managed policies hold.
    ManagedOnly(&'static Source),
    /// Not a source Sysdig runs; `suggestion` is the one to write instead
    /// when the name is an alias or a near miss of one.
    Unknown {
        /// The source the name most likely means.
        suggestion: Option<&'static str>,
    },
}

/// The [`Verdict`] on `name`: exact names only (Sysdig compares them as
/// written). An unknown name's suggestion is its alias's target, else the
/// source it is a near miss of ([`crate::suggest::closest`]).
pub fn judge(name: &str) -> Verdict {
    match source(name) {
        Some(source) if source.custom_rules => Verdict::Custom(source),
        Some(source) => Verdict::ManagedOnly(source),
        None => Verdict::Unknown {
            suggestion: alias(name).or_else(|| {
                crate::suggest::closest(
                    name,
                    SOURCES
                        .iter()
                        .filter(|source| source.custom_rules)
                        .map(|source| source.name),
                )
            }),
        },
    }
}

/// What a Sysdig tenant defines, by name, as its committed snapshot holds it
/// (`opentide sync sysdig`, sysdig-1.1 "Tenant snapshot"): what a rule
/// deployed to the tenant can name (opentidehq/opentide#3493, part c).
/// With a snapshot, a bare name resolves against the rule's block and this
/// only: the bundled Falco defaults are not consulted (sysdig-1.1 1.7).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TenantNames {
    /// The macros, by name, with their conditions.
    pub macros: std::collections::BTreeMap<String, String>,
    /// The lists, by name, with their items in the tenant's order.
    pub lists: std::collections::BTreeMap<String, Vec<String>>,
    /// The rules' names.
    pub rules: std::collections::BTreeSet<String>,
    /// Each macro's own entries, by name, in ascending id: empty for a
    /// snapshot taken before `entries` was recorded, whose joined `macros`
    /// text is all there is.
    pub macro_entries: std::collections::BTreeMap<String, Vec<SnapshotEntry>>,
    /// Each list's own entries, by name, as [`Self::macro_entries`].
    pub list_entries: std::collections::BTreeMap<String, Vec<SnapshotEntry>>,
    /// The entries deploy recorded for the tenant
    /// (`.opentide/states/sysdig-falco/<tenant>.json`): their ids say which
    /// of the snapshot's entries the file's own entries already account for.
    pub recorded: Vec<RecordedEntry>,
}

/// One entry of a macro or list in a tenant's snapshot.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SnapshotEntry {
    /// Sysdig's id.
    pub id: i64,
    /// Whether the entry appends.
    pub append: bool,
    /// A macro entry's condition.
    pub condition: String,
    /// A list entry's items.
    pub items: Vec<String>,
}

/// One entry of a tenant's Falco state file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedEntry {
    /// Macro or list.
    pub kind: DefinitionKind,
    /// The name.
    pub name: String,
    /// Whether it appends.
    pub append: bool,
    /// Sysdig's id.
    pub id: i64,
}

/// Every snapshotted tenant's [`TenantNames`], by tenant name.
pub type Tenants = std::collections::BTreeMap<String, std::sync::Arc<TenantNames>>;

/// Every snapshotted tenant's policy types (`opentide sync sysdig`): each
/// policy id to its type, by tenant name.
pub type PolicyTypes = std::collections::BTreeMap<String, std::collections::BTreeMap<i64, String>>;

/// The event source of each rule in every snapshotted tenant (`opentide sync
/// sysdig`): each rule's name to its source, by tenant name.
pub type RuleSources =
    std::collections::BTreeMap<String, std::collections::BTreeMap<String, String>>;

/// Whether a tenant policy of type `held` is one a rule of `source` joins
/// (sysdig-1.1, Policy resolution): `held` is the policy type of the
/// source (`syscall` joins `falco`, any other source its own name). A source
/// Sysdig does not run joins none.
#[must_use]
pub fn joins(source: &str, held: &str) -> bool {
    policy_type(source) == Some(held)
}

/// Whether a Falco definition of the workspace is a macro or a list.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefinitionKind {
    /// A macro.
    Macro,
    /// A list.
    List,
}

/// A `[[macros]]` or `[[lists]]` entry of the workspace's
/// `platforms/sysdig.toml` as name resolution reads it (sysdig-1.1 1.13; opentidehq/opentide#3493):
/// a rule's bare name resolves, for each tenant the rule deploys to, against
/// the block, then that tenant's entries, then its snapshot (the bundled
/// defaults only without one). Disabled entries are not read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Definition {
    /// A macro or a list.
    pub kind: DefinitionKind,
    /// The macro's or list's name.
    pub name: String,
    /// The entry appends to the definition of that name.
    pub append: bool,
    /// A macro's condition, lines joined with single spaces; empty for a
    /// list.
    pub condition: String,
    /// A list's items; empty for a macro.
    pub items: Vec<String>,
    /// The tenants it is for: at least one.
    pub tenants: Vec<String>,
    /// The file, workspace-relative, for messages and hover.
    pub path: String,
}

/// What a Sysdig rule's names resolve against in the workspace beside the
/// snapshots: the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, and the Sysdig tenants the
/// workspace configures (`platforms/sysdig.toml`), which a rule that names no
/// `tenants` reaches.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FalcoWorkspace {
    /// The definitions, in workspace order (sorted by file path): appends to
    /// a name are joined in this order.
    pub definitions: std::sync::Arc<[Definition]>,
    /// The configured Sysdig tenants' names, in the configuration's order.
    pub tenants: Vec<String>,
}

impl Definition {
    /// The entry is for `tenant`.
    #[must_use]
    pub fn deploys_to(&self, tenant: &str) -> bool {
        self.tenants.iter().any(|t| t == tenant)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An entry is for the tenants it names, and for no other.
    #[test]
    fn a_definition_is_for_the_tenants_it_names() {
        let entry = Definition {
            kind: DefinitionKind::List,
            name: "l".to_owned(),
            append: false,
            condition: String::new(),
            items: Vec::new(),
            tenants: vec!["eu3".to_owned(), "us2".to_owned()],
            path: "f".to_owned(),
        };
        assert!(entry.deploys_to("eu3") && entry.deploys_to("us2"));
        assert!(!entry.deploys_to("ap1") && !entry.deploys_to(""));
    }

    #[test]
    fn every_source_joins_a_policy_type_and_names_are_unique() {
        for source in &SOURCES {
            assert!(
                POLICY_TYPES.contains(&source.policy_type),
                "{}",
                source.name
            );
            assert!(
                crate::falco::source_ok(source.name),
                "{} is a Falco source name",
                source.name
            );
            assert_eq!(
                SOURCES.iter().filter(|s| s.name == source.name).count(),
                1,
                "{}",
                source.name
            );
        }
        for (alias, target) in ALIASES {
            assert!(self::source(alias).is_none(), "{alias} is no source");
            assert!(self::source(target).is_some(), "{target} is one");
        }
    }

    #[test]
    fn a_rule_joins_a_policy_of_its_sources_type_only() {
        assert!(joins("syscall", "falco"));
        assert!(!joins("syscall", "awscloudtrail"));
        assert!(joins("awscloudtrail", "awscloudtrail"));
        assert!(!joins("awscloudtrail", "falco"));
        assert!(!joins("aws_cloudtrail", "aws_cloudtrail"), "no such source");
        assert!(!joins("syscall", ""));
    }

    #[test]
    fn policy_types_follow_the_tenant() {
        assert_eq!(policy_type("syscall"), Some("falco"));
        assert_eq!(policy_type("observation"), Some("falco"));
        assert_eq!(policy_type("awscloudtrail"), Some("awscloudtrail"));
        assert_eq!(policy_type("windows"), Some("windows"));
        assert_eq!(policy_type("azure_entra"), Some("azure_entra"));
        assert_eq!(policy_type("aws_cloudtrail"), None);
        assert_eq!(policy_type("awscloudtrail_stateful"), None, "a type only");
        assert_eq!(policy_type("malware"), None, "a type only");
        assert_eq!(policy_type("Syscall"), None, "compared as written");
    }

    #[test]
    fn target_policy_types_are_the_sources_and_no_other() {
        for source in &SOURCES {
            assert!(is_target(source.policy_type), "{}", source.name);
        }
        assert!(!is_target("awscloudtrail_stateful"));
        assert!(!is_target("malware"));
        assert!(!is_target("aws_cloudtrail"));
        for policy_type in TARGET_POLICY_TYPES {
            assert!(POLICY_TYPES.contains(&policy_type), "{policy_type}");
            assert!(
                SOURCES.iter().any(|s| s.policy_type == policy_type),
                "{policy_type} holds a source's rules"
            );
        }
        assert_eq!(POLICY_TYPES.len(), TARGET_POLICY_TYPES.len() + 2);
    }

    #[test]
    fn alias_names_the_source_to_write() {
        assert_eq!(alias("aws_cloudtrail"), Some("awscloudtrail"));
        assert_eq!(alias("awscloudtrail"), None);
        assert_eq!(alias("k8s_audit"), None);
    }

    #[test]
    fn judge_tells_custom_managed_and_unknown_apart() {
        assert_eq!(judge("syscall"), Verdict::Custom(&SOURCES[0]));
        assert!(matches!(judge("guardduty"), Verdict::Custom(s) if s.name == "guardduty"));
        assert!(matches!(judge("observation"), Verdict::ManagedOnly(s) if s.name == "observation"));
        assert_eq!(
            judge("aws_cloudtrail"),
            Verdict::Unknown {
                suggestion: Some("awscloudtrail")
            }
        );
        assert_eq!(
            judge("gcp_auditlogs"),
            Verdict::Unknown {
                suggestion: Some("gcp_auditlog")
            },
            "a near miss"
        );
        assert_eq!(
            judge("observatio"),
            Verdict::Unknown { suggestion: None },
            "never suggests a source no custom rule may name"
        );
        assert_eq!(judge("my_plugin"), Verdict::Unknown { suggestion: None });
    }

    #[test]
    fn output_fields_are_empty_or_a_field_list() {
        for source in &SOURCES {
            let fields = source.output_fields;
            assert!(
                fields.is_empty() || (fields.starts_with(" | ") && !fields.contains("  ")),
                "{}: {fields:?}",
                source.name
            );
            assert_eq!(
                fields.is_empty(),
                !matches!(source.name, "syscall" | "k8s_audit" | "awscloudtrail"),
                "{}",
                source.name
            );
        }
        assert!(
            source("awscloudtrail").is_some_and(|s| s.output_fields.contains("%ct.user.accountid")),
            "the fields 0.23.0 wrote for CloudTrail"
        );
    }
}

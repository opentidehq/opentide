//! The wrapper classes of `opentide._native.models`: one row of `py_model!` for
//! each model of `opentide-schema`, and the types that are values, not classes.
//!
//! Written by `cargo xtask codegen` from the models' derive (ADR 0018); do not
//! edit. `cargo xtask codegen --check` fails when it is stale.
#![allow(
    clippy::doc_markdown,
    clippy::needless_pass_by_value,
    clippy::trivially_copy_pass_by_ref,
    clippy::used_underscore_binding,
    missing_docs,
    reason = "generated: the rows are data, their getters one line"
)]

use std::collections::BTreeMap;

use indexmap::IndexMap;
use opentide_schema as schema;
use pyo3::prelude::*;
#[cfg(feature = "stubs")]
use pyo3::type_hint_union;

#[cfg(feature = "stubs")]
use super::lift::hint;
use super::lift::plain;
use super::methods::py_model;

plain! {
    schema::objects::metadata::Version => type_hint_union!(hint::STR, hint::INT),
    schema::objects::platform::bitdefender::CriterionValue => type_hint_union!(hint::STR, hint::INT),
    schema::objects::platform::bitdefender::ScanType => hint::STR,
    schema::objects::platform::bitdefender::Severity => hint::STR,
    schema::objects::platform::datadog::DatadogMethod => hint::STR,
    schema::objects::platform::datadog::DatadogSeverity => hint::STR,
    schema::objects::platform::datadog::DatadogSource => hint::STR,
    schema::objects::platform::elastic::EqualsOperator => hint::STR,
    schema::objects::platform::elastic::ExceptionListType => hint::STR,
    schema::objects::platform::elastic::FieldType => hint::STR,
    schema::objects::platform::elastic::JobId => type_hint_union!(hint::STR, hint::STRS),
    schema::objects::platform::elastic::KibanaSeverity => hint::STR,
    schema::objects::platform::elastic::MappingType => hint::STR,
    schema::objects::platform::elastic::MissingFieldsStrategy => hint::STR,
    schema::objects::platform::elastic::NamespaceType => hint::STR,
    schema::objects::platform::elastic::QueryLanguage => hint::STR,
    schema::objects::platform::elastic::RuleType => hint::STR,
    schema::objects::platform::exabeam::ExabeamDays => type_hint_union!(hint::STRS, hint::INTS),
    schema::objects::platform::exabeam::ExabeamEvery => hint::STR,
    schema::objects::platform::exabeam::ExabeamFunction => hint::STR,
    schema::objects::platform::exabeam::ExabeamOperator => hint::STR,
    schema::objects::platform::exabeam::ExabeamOutcome => hint::STR,
    schema::objects::platform::exabeam::ExabeamSeverity => hint::STR,
    schema::objects::platform::exabeam::ExabeamValue => type_hint_union!(hint::INT, hint::FLOAT, hint::SCALARS),
    schema::objects::platform::exclusion::Condition => hint::DICT,
    schema::objects::platform::google_secops::MatchDirection => hint::STR,
    schema::objects::platform::google_secops::MatchType => hint::STR,
    schema::objects::platform::google_secops::RunFrequency => hint::STR,
    schema::objects::platform::google_secops::Severity => hint::STR,
    schema::objects::platform::graylog::StringOrList => type_hint_union!(hint::STR, hint::STRS),
    schema::objects::platform::harfanglab::HarfangLabYaraOs => type_hint_union!(hint::STR, hint::STRS),
    schema::objects::platform::harfanglab::HarfangLabYaraScore => type_hint_union!(hint::STR, hint::INT),
    schema::objects::platform::harfanglab::SelectionValue => type_hint_union!(hint::STR, hint::SELECTION_ITEMS, hint::BOOL, hint::INT, hint::FLOAT, hint::NONE),
    schema::objects::platform::microsoft_defender::DefenderGrouping => hint::STR,
    schema::objects::platform::microsoft_defender::DefenderIsolationType => hint::STR,
    schema::objects::platform::rapid7::Rapid7Action => hint::STR,
    schema::objects::platform::rapid7::Rapid7Priority => hint::STR,
    schema::objects::platform::sentinel::SentinelTechnique => hint::STR,
    schema::objects::platform::sentinel::Suppression => type_hint_union!(hint::STR, hint::BOOL),
    schema::objects::platform::sentinel_one::ConditionType => hint::STR,
    schema::objects::platform::sentinel_one::TreatAsThreat => type_hint_union!(hint::BOOL, hint::STR),
    schema::objects::platform::splunk::SavedSearchValue => type_hint_union!(hint::STR, hint::INT, hint::FLOAT, hint::BOOL),
    schema::objects::platform::sysdig::ListItem => type_hint_union!(hint::STR, hint::INT, hint::FLOAT),
    schema::objects::platform::sysdig::OneOrMany => type_hint_union!(hint::STR, hint::STRS),
    schema::objects::threat::Killchain => type_hint_union!(hint::STR, hint::STRS),
}

py_model! {
    Organisation = schema::objects::metadata::Organisation, "Organisation", "The owning organisation of an object (`Organisation`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        uuid: String = "Organisation UUID. Sharing uses it as the default publishing organisation.",
        name: String = "Organisation display name.",
    }
}

py_model! {
    ObjectMetadata = schema::objects::metadata::ObjectMetadata, "ObjectMetadata", "The metadata of every Tide object (`ObjectMetadata`).";
    identifier = ;
    schema_alias = schema_id: String;
    rule = ;
    fields {
        uuid: String = "Globally unique object identifier.",
        schema_id: String = "Schema identifier, for example `rule::1.0`. Selects the revision schema that validates this\nobject.",
        version: schema::objects::metadata::Version = "Business version of this instance.",
        created: String = "Creation date.",
        modified: String = "Last modification date.",
        tlp: String = "Traffic Light Protocol classification.",
        author: Option<String> = "Primary author.",
        contributors: Option<Vec<String>> = "Additional contributors.",
        organisation: Option<schema::objects::metadata::Organisation> = "Owning organisation.",
    }
}

py_model! {
    RuleMetadata = schema::objects::metadata::RuleMetadata, "RuleMetadata", "``rule::1.1`` metadata: optional ISO 8601 ``reviewed`` instant.";
    identifier = ;
    schema_alias = schema_id: String;
    rule = ;
    fields {
        uuid: String = "Globally unique object identifier.",
        schema_id: String = "Schema identifier, for example `rule::1.0`. Selects the revision schema that validates this\nobject.",
        version: schema::objects::metadata::Version = "Business version of this instance.",
        created: String = "Creation date.",
        modified: String = "Last modification date.",
        tlp: String = "Traffic Light Protocol classification.",
        author: Option<String> = "Primary author.",
        contributors: Option<Vec<String>> = "Additional contributors.",
        organisation: Option<schema::objects::metadata::Organisation> = "Owning organisation.",
        reviewed: Option<String> = "Last human review of this rule, as an ISO 8601 date or datetime. Omitted means no recorded\nreview.",
    }
}

py_model! {
    ObjectReferences = schema::objects::metadata::ObjectReferences, "ObjectReferences", "External and internal references (`ObjectReferences`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        public: Option<BTreeMap<i64,String>> = "Public reference IDs to URLs (YAML int keys coerced on load).",
        internal: Option<IndexMap<String,String>> = "Internal reference keys to URLs.",
        reports: Option<Vec<String>> = "Report links.",
    }
}

py_model! {
    SignalData = schema::objects::objective::SignalData, "SignalData", "A signal's data availability and requirements (`SignalData`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        availability: String = "Data availability level.",
        requirements: String = "Data source requirements.",
        logsources: Option<Vec<String>> = "Log source names from the workspace `visibility.toml`.",
    }
}

py_model! {
    ExternalDetector = schema::objects::objective::ExternalDetector, "ExternalDetector", "An external detector reference (`ExternalDetector`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Detector name.",
        technology: String = "Technology identifier.",
        description: String = "Detector description.",
        link: Option<String> = "Reference URL.",
    }
}

py_model! {
    DetectionExample = schema::objects::objective::DetectionExample, "DetectionExample", "An example query (`DetectionExample`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        description: String = "Example description.",
        link: String = "Example URL.",
        language: Option<String> = "Query language.",
        query: Option<String> = "Example query text.",
    }
}

py_model! {
    DetectionSignal = schema::objects::objective::DetectionSignal, "DetectionSignal", "Nested detection signal within a detection objective.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Signal name.",
        uuid: String = "Signal UUID.",
        description: String = "Signal description.",
        severity: String = "Alert severity vocabulary (`alert_severity::1.0`).",
        data: schema::objects::objective::SignalData = "Data availability and requirements.",
        methodology: String = "Detection methodology vocabulary.",
        entities: Vec<String> = "Signal entity vocabulary values, stage-scoped (`signal.entities::1.0`; e.g. `Host::Process`,\n`Cloud::Account`).",
        effort: Option<i64> = "Implementation effort of the signal, a score from `1` (lowest) to `10` (highest). Values\nSHOULD be within that range. Not a vocabulary term.",
        detectors: Option<Vec<schema::objects::objective::ExternalDetector>> = "External detector references.",
        examples: Option<Vec<schema::objects::objective::DetectionExample>> = "Example queries.",
        parent: Option<String> = "Parent signal UUID.",
    }
}

py_model! {
    ObjectiveComposition = schema::objects::objective::ObjectiveComposition, "ObjectiveComposition", "How an objective's signals compose (`ObjectiveComposition`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        strategy: String = "Detection composition strategy vocabulary.",
        description: String = "How signals compose.",
    }
}

py_model! {
    SignalBinding = schema::objects::objective::SignalBinding, "SignalBinding", "A binding: a signal entry that reuses a signal another objective defines\n(`SignalBinding`, `objective::1.1`).\n\nIt has no name, description, severity or data of its own: those are the\ndefinition's. The value is any string here; the model's checks hold it to a\nUUIDv4.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        reuse: String = "Signal UUID of a definition in the workspace library",
    }
}

py_model! {
    ObjectiveBody = schema::objects::objective::ObjectiveBody, "ObjectiveBody", "The detection objective body (`ObjectiveBody`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        priority: String = "Priority level.",
        r#type: String = "Detection type vocabulary.",
        description: String = "Objective narrative.",
        signals: Vec<schema::objects::objective::DetectionSignal> = "Detection signals. At least one.",
        composition: schema::objects::objective::ObjectiveComposition = "Composition strategy and description.",
        investment: Option<String> = "Investment level.",
        threats: Option<Vec<String>> = "Threat vector UUIDs.",
        mitre_attack: Option<Vec<String>> = "ATT&CK technique ids (`att&ck::1.2`).",
    }
}

py_model! {
    ObjectiveBodyV1_1 = schema::objects::objective::ObjectiveBodyV1_1, "ObjectiveBody_v1_1", "The detection objective body of `objective::1.1` (`ObjectiveBody_v1_1`): `signals` entries\nare definitions or bindings.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        priority: String = "Priority level.",
        r#type: String = "Detection type vocabulary.",
        description: String = "Objective narrative.",
        signals: Vec<schema::objects::objective::SignalEntry> = "Detection signals: definitions and bindings (`reuse`), in composition order. At least\none.",
        composition: schema::objects::objective::ObjectiveComposition = "Composition strategy and description.",
        investment: Option<String> = "Investment level.",
        threats: Option<Vec<String>> = "Threat vector UUIDs.",
        mitre_attack: Option<Vec<String>> = "ATT&CK technique ids (`att&ck::1.2`).",
    }
}

py_model! {
    ObjectiveV1_0 = schema::objects::objective::ObjectiveV1_0, "DetectionObjective", "Code-first detection objective model.";
    identifier = schema::objects::objective::ObjectiveV1_0::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Objective display name.",
        metadata: schema::objects::metadata::ObjectMetadata = "Object metadata: identifier, schema, version, dates and TLP.",
        objective: schema::objects::objective::ObjectiveBody = "Detection objective body.",
        references: Option<schema::objects::metadata::ObjectReferences> = "External and internal references.",
    }
}

py_model! {
    ObjectiveV1_1 = schema::objects::objective::ObjectiveV1_1, "DetectionObjective_v1_1", "Detection objective schema `objective::1.1`: `objective.signals` entries are definitions\nor bindings.";
    identifier = schema::objects::objective::ObjectiveV1_1::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Objective display name.",
        metadata: schema::objects::metadata::ObjectMetadata = "Object metadata: identifier, schema, version, dates and TLP.",
        objective: schema::objects::objective::ObjectiveBodyV1_1 = "Detection objective body.",
        references: Option<schema::objects::metadata::ObjectReferences> = "External and internal references.",
    }
}

py_model! {
    ResponseSearch = schema::objects::response::ResponseSearch, "ResponseSearch", "One supplemental hunt search (`ResponseSearch`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        purpose: String = "Why this search is run.",
        system: String = "Target platform or system.",
        language: Option<String> = "Query language, for a `system` with more than one. Omitted with `system: elastic`: unknown.",
        query: String = "Query text.",
    }
}

py_model! {
    ResponseProcedure = schema::objects::response::ResponseProcedure, "ResponseProcedure", "The analysis and containment procedure (`ResponseProcedure`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        analysis: String = "Analysis steps narrative.",
        searches: Option<Vec<schema::objects::response::ResponseSearch>> = "Supplemental hunt searches.",
        containment: Option<String> = "Containment guidance.",
    }
}

py_model! {
    RuleResponse = schema::objects::response::RuleResponse, "RuleResponse", "A rule's alert and response configuration (`RuleResponse`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        alert_severity: String = "Alert severity vocabulary.",
        playbook: Option<String> = "Playbook identifier or URL.",
        responders: Option<String> = "Alert-handling team. Free text, not a vocabulary: teams are configured per organisation in\n`deployment.toml`.",
        procedure: Option<schema::objects::response::ResponseProcedure> = "Analysis and containment procedure.",
    }
}

py_model! {
    RuleConfigurations = schema::objects::rule::RuleConfigurations, "RuleConfigurations", "Dynamically composed rule platform configurations.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        sentinel: Option<schema::objects::platform::sentinel::SentinelConfig> = "Microsoft Sentinel analytics rule (`platform::sentinel::1.0`).",
        microsoft_defender: Option<schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig> = "Microsoft Defender custom detection (`platform::microsoft_defender::1.0`).",
        splunk: Option<schema::objects::platform::splunk::SplunkConfig> = "Splunk saved search (`platform::splunk::1.0`).",
        sentinel_one: Option<schema::objects::platform::sentinel_one::SentinelOneConfig> = "SentinelOne STAR rule (`platform::sentinel_one::1.0`).",
        crowdstrike: Option<schema::objects::platform::crowdstrike::CrowdstrikeConfig> = "CrowdStrike Falcon correlation rule (`platform::crowdstrike::1.0`).",
        harfanglab: Option<schema::objects::platform::harfanglab::HarfangLabConfig> = "HarfangLab Sigma or YARA rule (`platform::harfanglab::1.0`).",
        carbon_black_cloud: Option<schema::objects::platform::carbon_black::CarbonBlackConfig> = "Carbon Black Cloud watchlist report (`platform::carbon_black_cloud::1.0`).",
        elastic: Option<schema::objects::platform::elastic::ElasticConfig> = "Elastic Security detection rule (`platform::elastic::1.0`).",
        sysdig: Option<schema::objects::platform::sysdig::SysdigConfig> = "Sysdig Secure or Falco rule (`platform::sysdig::1.1`; a block that\ndeclares `platform::sysdig::1.0` is read under 1.1's rules).",
        bitdefender: Option<schema::objects::platform::bitdefender::BitdefenderConfig> = "Bitdefender GravityZone custom detection rule (`platform::bitdefender::1.0`).",
        graylog: Option<schema::objects::platform::graylog::GraylogConfig> = "Graylog event definition (`platform::graylog::1.0`).",
        exabeam: Option<schema::objects::platform::exabeam::ExabeamConfig> = "Exabeam New-Scale SIEM correlation rule (`platform::exabeam::1.0`).",
        google_secops: Option<schema::objects::platform::google_secops::GoogleSecopsConfig> = "Google Security Operations YARA-L 2.0 detection rule (`platform::google_secops::1.0`).",
        datadog: Option<schema::objects::platform::datadog::DatadogConfig> = "Datadog Cloud SIEM detection rule (`platform::datadog::1.0`).",
        rapid7: Option<schema::objects::platform::rapid7::Rapid7Config> = "Rapid7 SIEM custom detection rule (`platform::rapid7::1.0`, beta).",
    }
}

py_model! {
    RuleV1_0 = schema::objects::rule::RuleV1_0, "DetectionRule", "Code-first detection rule with registry-backed delegation helpers.";
    identifier = schema::objects::rule::RuleV1_0::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = RuleConfigurations;
    fields {
        name: String = "Rule display name.",
        metadata: schema::objects::metadata::ObjectMetadata = "Object metadata: identifier, schema, version, dates and TLP.",
        description: String = "Rule narrative (multiline YAML encouraged).",
        status: Option<String> = "Read by no command: a rule deploys by each platform block's `status`\n(`platform_statuses`), the value promotion moves. Left out, it stays unset.",
        severity: Option<String> = "`alert_severity::1.0`. Deploy sends `response.alert_severity`\n(`alert_severity`); this is shown only when the rule has no `response`.",
        techniques: Vec<String> = "MITRE ATT&CK technique ids (`att&ck::1.2`).",
        platforms: IndexMap<String,IndexMap<String,schema::objects::any::Any>> = "Legacy flat platform dict (prefer `configurations`).",
        references: Option<schema::objects::metadata::ObjectReferences> = "External and internal references.",
        detection_model: Option<String> = "UUID of the objective, or of a signal defined under an objective, that this rule implements\n(`objective::1.0` or `objective::1.1`).",
        response: Option<schema::objects::response::RuleResponse> = "Alert and response configuration.",
        configurations: Option<schema::objects::rule::RuleConfigurations> = "Typed per-platform configuration blocks.",
        file: Option<String> = "Path of the file the rule was loaded from. Set by the loader, not written by authors.",
    }
}

py_model! {
    RuleV1_1 = schema::objects::rule::RuleV1_1, "DetectionRule_v1_1", "Detection rule schema ``rule::1.1`` with optional ``metadata.reviewed``.";
    identifier = schema::objects::rule::RuleV1_1::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = RuleConfigurations;
    fields {
        name: String = "Rule display name.",
        metadata: schema::objects::metadata::RuleMetadata = "Object metadata: identifier, schema, version, dates and TLP. This revision adds optional\n`reviewed`.",
        description: String = "Rule narrative (multiline YAML encouraged).",
        status: Option<String> = "Read by no command: a rule deploys by each platform block's `status`\n(`platform_statuses`), the value promotion moves. Left out, it stays unset.",
        severity: Option<String> = "`alert_severity::1.0`. Deploy sends `response.alert_severity`\n(`alert_severity`); this is shown only when the rule has no `response`.",
        techniques: Vec<String> = "MITRE ATT&CK technique ids (`att&ck::1.2`).",
        platforms: IndexMap<String,IndexMap<String,schema::objects::any::Any>> = "Legacy flat platform dict (prefer `configurations`).",
        references: Option<schema::objects::metadata::ObjectReferences> = "External and internal references.",
        detection_model: Option<String> = "UUID of the objective, or of a signal defined under an objective, that this rule implements\n(`objective::1.0` or `objective::1.1`).",
        response: Option<schema::objects::response::RuleResponse> = "Alert and response configuration.",
        configurations: Option<schema::objects::rule::RuleConfigurations> = "Typed per-platform configuration blocks.",
        file: Option<String> = "Path of the file the rule was loaded from. Set by the loader, not written by authors.",
    }
}

py_model! {
    ThreatActor = schema::objects::threat::ThreatActor, "ThreatActor", "One attributed actor on a threat vector (the ``actors`` vocabulary).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Scoped `actors::1.0` value: `att&ck::<id>` or `misp::<id>`.",
        sighting: Option<String> = "Optional sighting note or date.",
        references: Option<Vec<String>> = "Optional actor reference URLs.",
    }
}

py_model! {
    ThreatBody = schema::objects::threat::ThreatBody, "ThreatBody", "The threat assessment body (`ThreatBody`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        description: String = "Narrative description.",
        severity: String = "Threat severity vocabulary (`severity::1.0`).",
        impact: Vec<String> = "Impact vocabulary names (`impact::1.0`); non-empty.",
        leverage: Vec<String> = "Leverage vocabulary names (`leverage::1.0`); non-empty.",
        viability: String = "Viability vocabulary (`viability::1.0`).",
        terrain: String = "Explanatory narrative about where/how the threat operates.",
        surface: Vec<String> = "Threat surface vocabulary values (`surface::1.0`).",
        mitre_attack: Vec<String> = "MITRE ATT&CK technique ids (`att&ck::1.2`).",
        actors: Option<Vec<schema::objects::threat::ThreatActor>> = "Threat actors attributed to this vector.",
        killchain: Option<schema::objects::threat::Killchain> = "Kill chain stage(s).",
        chaining: Option<Vec<IndexMap<String,String>>> = "Vector chaining relationships.",
        cve: Option<Vec<String>> = "CVE identifiers the threat exploits (`CVE-2024-3400`).",
    }
}

py_model! {
    ThreatVectorV1_0 = schema::objects::threat::ThreatVectorV1_0, "ThreatVector", "Code-first threat vector model (replaces raw TVM dict entries).";
    identifier = schema::objects::threat::ThreatVectorV1_0::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Threat vector display name.",
        criticality: String = "Criticality vocabulary value.",
        metadata: schema::objects::metadata::ObjectMetadata = "Object metadata: identifier, schema, version, dates and TLP.",
        threat: schema::objects::threat::ThreatBody = "Threat assessment body.",
        references: Option<schema::objects::metadata::ObjectReferences> = "External and internal references.",
    }
}

py_model! {
    ThreatVectorV1_1 = schema::objects::threat::ThreatVectorV1_1, "ThreatVector_v1_1", "Threat vector schema `threat::1.1`: the same object as `threat::1.0`, whose\n`threat.chaining` relations are `chaining_relations::2.0` (`sequence::precedes`; the\nmisspelling `preceeds` is removed).";
    identifier = schema::objects::threat::ThreatVectorV1_1::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Threat vector display name.",
        criticality: String = "Criticality vocabulary value.",
        metadata: schema::objects::metadata::ObjectMetadata = "Object metadata: identifier, schema, version, dates and TLP.",
        threat: schema::objects::threat::ThreatBody = "Threat assessment body.",
        references: Option<schema::objects::metadata::ObjectReferences> = "External and internal references.",
    }
}

py_model! {
    BitdefenderCriterion = schema::objects::platform::bitdefender::BitdefenderCriterion, "BitdefenderCriterion", "One criterion (`BitdefenderCriterion`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "API field name (`Process.CommandLine`) from the criteria catalogue for the `target`.",
        is_: Option<schema::objects::platform::bitdefender::CriterionValue> = "Exact match. Sent as `relation: \"is\"`.",
        contains: Option<String> = "Substring, with `*` and `?` wildcards. Sent as `relation: \"contains\"`.",
        any_: Option<Vec<schema::objects::platform::bitdefender::CriterionValue>> = "Any of the values. Sent as `relation: \"any\"`.",
    }
}

py_model! {
    BitdefenderDetection = schema::objects::platform::bitdefender::BitdefenderDetection, "BitdefenderDetection", "A Basic detection rule's criteria (`BitdefenderDetection`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        target: String = "A GravityZone detection target, as the API spells it: `process`, `file`, `connection`,\n`registry`, `user connection`, `email`, `application`, `key vault`, `role`, `policy`,\n`sharing link`, `url`, `ssh key`, `launch template`, `service principal`, `user group`,\n`automation account`, `automation account hook`, `certificate authority`, `api`, `bucket`,\n`jira project`, or `confluence page`.",
        criteria: Vec<schema::objects::platform::bitdefender::BitdefenderCriterion> = "At least one. All criteria must match (AND).",
        alert: Option<String> = "A GravityZone alert (detection) name. Sent as\n`filters: [{\"field\": \"detection\", \"value\": <alert>}]`.",
    }
}

py_model! {
    BitdefenderYara = schema::objects::platform::bitdefender::BitdefenderYara, "BitdefenderYara", "A YARA detection rule (`BitdefenderYara`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        signature: String = "The YARA signature: imports, then one or more YARA rules, written out in the block. Sent as\n`settings.yaraQuery`, verbatim.",
        on_access: bool = "On-access scanning with this rule (`settings.status`). With `false`, the rule serves\non-demand scans only.",
    }
}

py_model! {
    BitdefenderTargets = schema::objects::platform::bitdefender::BitdefenderTargets, "BitdefenderTargets", "Endpoint tags or companies a rule applies to (`BitdefenderTargets`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        endpoint_tags: Option<Vec<String>> = "Aliases from the tenant's `endpoint_tags` table. Each resolves to `{tagId, companyId}`.",
        companies: Option<Vec<String>> = "Partner tenants: aliases from the tenant's `companies` table. Each resolves to a company\nid.",
    }
}

py_model! {
    BitdefenderProcessScope = schema::objects::platform::bitdefender::BitdefenderProcessScope, "BitdefenderProcessScope", "`{include_parent, include_children}` of a process action\n(`BitdefenderProcessScope`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        include_parent: bool = "Also act on the parent process.",
        include_children: bool = "Also act on the child processes.",
    }
}

py_model! {
    BitdefenderActions = schema::objects::platform::bitdefender::BitdefenderActions, "BitdefenderActions", "Automatic actions (`BitdefenderActions`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        isolate: Option<bool> = "Isolate the endpoint (type 1).",
        collect_investigation_package: Option<bool> = "Collect an investigation package (type 2).",
        sandbox: Option<bool> = "Submit to the Sandbox Analyzer (type 3).",
        kill_process: Option<schema::objects::platform::bitdefender::ProcessAction> = "Kill the process (type 4): `true`, or `{include_parent, include_children}`. Basic rules\nonly.",
        antimalware_scan: Option<schema::objects::platform::bitdefender::ScanType> = "Run an antimalware scan (type 5): `quick` or `full`.",
        quarantine: Option<schema::objects::platform::bitdefender::ProcessAction> = "Quarantine the file (type 6): `true`, or `{include_parent, include_children}`.",
        risk_scan: Option<bool> = "Run a risk scan (type 7).",
    }
}

py_model! {
    BitdefenderConfig = schema::objects::platform::bitdefender::BitdefenderConfig, "BitdefenderConfig", "Bitdefender GravityZone custom detection rule (`BitdefenderConfig`).";
    identifier = <schema::objects::platform::bitdefender::BitdefenderConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        severity: Option<schema::objects::platform::bitdefender::Severity> = "`Low`, `Medium`, or `High`. Derived from `response.alert_severity` when omitted.",
        tags: Option<Vec<String>> = "Extra GravityZone tags. Deploy adds the derived tags.",
        targets: Option<schema::objects::platform::bitdefender::BitdefenderTargets> = "Endpoint tags, or companies on a partner tenant, the rule applies to. Neither means the\nwhole company. Default: the tenant `targets`.",
        actions: Option<schema::objects::platform::bitdefender::BitdefenderActions> = "Automatic actions.",
        detection: Option<schema::objects::platform::bitdefender::BitdefenderDetection> = "A Basic detection rule (`type: 1`, `subtype: 0`). Exactly one of `detection` and `yara`.",
        yara: Option<schema::objects::platform::bitdefender::BitdefenderYara> = "A YARA detection rule (`type: 1`, `subtype: 1`). Exactly one of `detection` and `yara`.",
    }
}

py_model! {
    CarbonBlackConfig = schema::objects::platform::carbon_black::CarbonBlackConfig, "CarbonBlackConfig", "Carbon Black Cloud watchlist report (`CarbonBlackConfig`).";
    identifier = <schema::objects::platform::carbon_black::CarbonBlackConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        query: String = "Lucene process search (Query language). Multiline in YAML. Deploy joins lines with spaces.",
        organizations: Option<Vec<String>> = "Accepted. The current deployer targets the tenant\nthe run selects and does not filter on this list.",
        watchlist: Option<String> = "Watchlist name. Deploy uses the tenant watchlist when omitted. The watchlist must already\nexist.",
        tags: Option<Vec<String>> = "Extra report tags, appended after the tags opentide always writes.",
    }
}

py_model! {
    CrowdstrikeDetails = schema::objects::platform::crowdstrike::CrowdstrikeDetails, "CrowdstrikeDetails", "Correlation outcome, trigger mode, and alert metadata (`CrowdstrikeDetails`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        trigger: String = "`verbose` or `summary`, any case. Deploy lowercases the value.",
        outcome: String = "`detection` or `incident`, any case. Deploy lowercases the value.",
        name: Option<String> = "Falcon rule name. Deploy uses the Tide rule `name` when omitted.",
        description: Option<String> = "Falcon description. Deploy uses the Tide rule `description` when omitted,\nand appends the opentide marker line.",
        severity: Option<String> = "`Informational`, `Low`, `Medium`, `High`, or `Critical`. Deploy uses\n`response.alert_severity` when omitted.",
        tactic: Option<String> = "Falcon tactic. Sent as given; an update sends `\"\"` when omitted (see Deploy).",
        technique: Option<String> = "Falcon technique. Sent as given; an update sends `\"\"` when omitted (see Deploy).",
    }
}

py_model! {
    CrowdstrikeSchedule = schema::objects::platform::crowdstrike::CrowdstrikeSchedule, "CrowdstrikeSchedule", "How often the search runs and how far it looks back (`CrowdstrikeSchedule`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        frequency: String = "Run interval. Deploy sends it as `@every <frequency>` (`@every 1h`).",
        lookback: String = "How far back each run searches. Sent as the search lookback.",
        start: Option<String> = "Do not run before this UTC time.",
        end: Option<String> = "Stop running at this UTC time.",
    }
}

py_model! {
    CrowdstrikeConfig = schema::objects::platform::crowdstrike::CrowdstrikeConfig, "CrowdstrikeConfig", "CrowdStrike Falcon correlation rule (`CrowdstrikeConfig`).";
    identifier = <schema::objects::platform::crowdstrike::CrowdstrikeConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        details: schema::objects::platform::crowdstrike::CrowdstrikeDetails = "Correlation outcome, trigger mode, and alert metadata.",
        schedule: schema::objects::platform::crowdstrike::CrowdstrikeSchedule = "How often the correlation search runs and how far it looks back.",
        query: String = "Correlation filter. Multiline. Sent as the rule `filter`.",
    }
}

py_model! {
    DefenderHostMapping = schema::objects::platform::microsoft_defender::DefenderHostMapping, "DefenderHostMapping", "A device: `alertTemplate.entityMappings.hosts` (`DefenderHostMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        device_id: Option<String> = "Column holding the device id (`deviceIdColumn`).",
        name: Option<String> = "Column holding the device name (`nameColumn`).",
        dns_domain: Option<String> = "Column holding the DNS domain (`dnsDomainColumn`).",
        netbios_name: Option<String> = "Column holding the NetBIOS name (`netBiosNameColumn`).",
        nt_domain: Option<String> = "Column holding the NT domain (`ntDomainColumn`).",
    }
}

py_model! {
    DefenderAccountMapping = schema::objects::platform::microsoft_defender::DefenderAccountMapping, "DefenderAccountMapping", "A user account: `alertTemplate.entityMappings.accounts`\n(`DefenderAccountMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        aad_user_id: Option<String> = "Column holding the Microsoft Entra object id (`aadUserIdColumn`).",
        sid: Option<String> = "Column holding the SID (`sidColumn`).",
        upn: Option<String> = "Column holding the user principal name (`upnColumn`).",
        upn_suffix: Option<String> = "Column holding the UPN suffix (`upnSuffixColumn`).",
        name: Option<String> = "Column holding the account name (`nameColumn`).",
        nt_domain: Option<String> = "Column holding the NT domain (`ntDomainColumn`).",
        dns_domain: Option<String> = "Column holding the DNS domain (`dnsDomainColumn`).",
    }
}

py_model! {
    DefenderMailboxMapping = schema::objects::platform::microsoft_defender::DefenderMailboxMapping, "DefenderMailboxMapping", "A mailbox: `alertTemplate.entityMappings.mailboxes`\n(`DefenderMailboxMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        primary_address: Option<String> = "Column holding the primary address (`primaryAddressColumn`).",
    }
}

py_model! {
    DefenderFileMapping = schema::objects::platform::microsoft_defender::DefenderFileMapping, "DefenderFileMapping", "A file: `alertTemplate.entityMappings.files` (`DefenderFileMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: Option<String> = "Column holding the file name (`nameColumn`).",
        sha1: Option<String> = "Column holding the SHA-1 (`sha1Column`).",
        sha256: Option<String> = "Column holding the SHA-256 (`sha256Column`).",
    }
}

py_model! {
    DefenderProcessMapping = schema::objects::platform::microsoft_defender::DefenderProcessMapping, "DefenderProcessMapping", "A process: `alertTemplate.entityMappings.processes`\n(`DefenderProcessMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        sha1: Option<String> = "Column holding the image's SHA-1 (`sha1Column`).",
        sha256: Option<String> = "Column holding the image's SHA-256 (`sha256Column`).",
    }
}

py_model! {
    DefenderIpMapping = schema::objects::platform::microsoft_defender::DefenderIpMapping, "DefenderIpMapping", "An IP address: `alertTemplate.entityMappings.ips` (`DefenderIpMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        address: Option<String> = "Column holding the address (`addressColumn`).",
        scope: Option<String> = "Column holding the address's scope (`scopeColumn`).",
    }
}

py_model! {
    DefenderUrlMapping = schema::objects::platform::microsoft_defender::DefenderUrlMapping, "DefenderUrlMapping", "A URL: `alertTemplate.entityMappings.urls` (`DefenderUrlMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        address: Option<String> = "Column holding the URL (`addressColumn`).",
    }
}

py_model! {
    DefenderDnsMapping = schema::objects::platform::microsoft_defender::DefenderDnsMapping, "DefenderDnsMapping", "A DNS resolution: `alertTemplate.entityMappings.dns`\n(`DefenderDnsMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        domain_name: Option<String> = "Column holding the domain name (`domainNameColumn`).",
        host_ip_address: Option<String> = "Column holding the host's IP address (`hostIpAddressColumn`).",
        server_ip: Option<String> = "Column holding the DNS server's IP (`serverIpColumn`).",
    }
}

py_model! {
    DefenderRegistryValueMapping = schema::objects::platform::microsoft_defender::DefenderRegistryValueMapping, "DefenderRegistryValueMapping", "A registry value: `alertTemplate.entityMappings.registryValues`\n(`DefenderRegistryValueMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        key: Option<String> = "Column holding the registry key (`keyColumn`).",
        value_name: Option<String> = "Column holding the value name (`valueNameColumn`).",
    }
}

py_model! {
    DefenderMailMessageMapping = schema::objects::platform::microsoft_defender::DefenderMailMessageMapping, "DefenderMailMessageMapping", "A mail message: `alertTemplate.entityMappings.mailMessages`\n(`DefenderMailMessageMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        network_message_id: Option<String> = "Column holding the network message id (`networkMessageIdColumn`).",
        recipient: Option<String> = "Column holding the recipient (`recipientColumn`).",
        sender: Option<String> = "Column holding the sender (`senderColumn`).",
        subject: Option<String> = "Column holding the subject (`subjectColumn`).",
    }
}

py_model! {
    DefenderMailClusterMapping = schema::objects::platform::microsoft_defender::DefenderMailClusterMapping, "DefenderMailClusterMapping", "A mail cluster: `alertTemplate.entityMappings.mailClusters`\n(`DefenderMailClusterMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        query: Option<String> = "Column holding the cluster's query (`queryColumn`).",
        source: Option<String> = "Column holding the cluster's source (`sourceColumn`).",
    }
}

py_model! {
    DefenderCloudApplicationMapping = schema::objects::platform::microsoft_defender::DefenderCloudApplicationMapping, "DefenderCloudApplicationMapping", "A cloud application: `alertTemplate.entityMappings.cloudApplications`\n(`DefenderCloudApplicationMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        app_id: Option<String> = "Column holding the application id (`appIdColumn`).",
        name: Option<String> = "Column holding the application name (`nameColumn`).",
    }
}

py_model! {
    DefenderOAuthApplicationMapping = schema::objects::platform::microsoft_defender::DefenderOAuthApplicationMapping, "DefenderOAuthApplicationMapping", "An OAuth application: `alertTemplate.entityMappings.oAuthApplications`\n(`DefenderOAuthApplicationMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        oauth_app_id: Option<String> = "Column holding the OAuth application id (`oAuthAppIdColumn`).",
    }
}

py_model! {
    DefenderSecurityGroupMapping = schema::objects::platform::microsoft_defender::DefenderSecurityGroupMapping, "DefenderSecurityGroupMapping", "A security group: `alertTemplate.entityMappings.securityGroups`\n(`DefenderSecurityGroupMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        object_id: Option<String> = "Column holding the group's object id (`objectIdColumn`).",
        sid: Option<String> = "Column holding the group's SID (`sidColumn`).",
        distinguished_name: Option<String> = "Column holding the distinguished name (`distinguishedNameColumn`).",
    }
}

py_model! {
    DefenderAzureResourceMapping = schema::objects::platform::microsoft_defender::DefenderAzureResourceMapping, "DefenderAzureResourceMapping", "An Azure resource: `alertTemplate.entityMappings.azureResources`\n(`DefenderAzureResourceMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        resource_id: Option<String> = "Column holding the resource id (`resourceIdColumn`).",
    }
}

py_model! {
    DefenderAmazonResourceMapping = schema::objects::platform::microsoft_defender::DefenderAmazonResourceMapping, "DefenderAmazonResourceMapping", "An Amazon resource: `alertTemplate.entityMappings.amazonResources`\n(`DefenderAmazonResourceMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        amazon_resource_id: Option<String> = "Column holding the Amazon resource id (`amazonResourceIdColumn`).",
    }
}

py_model! {
    DefenderGoogleCloudResourceMapping = schema::objects::platform::microsoft_defender::DefenderGoogleCloudResourceMapping, "DefenderGoogleCloudResourceMapping", "A Google Cloud resource:\n`alertTemplate.entityMappings.googleCloudResources`\n(`DefenderGoogleCloudResourceMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        full_resource_name: Option<String> = "Column holding the full resource name (`fullResourceNameColumn`).",
    }
}

py_model! {
    DefenderDeviceTarget = schema::objects::platform::microsoft_defender::DefenderDeviceTarget, "DefenderDeviceTarget", "A target of a device action (`DefenderDeviceTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        device_id: Option<String> = "Column holding the device id (`deviceIdColumn`).",
    }
}

py_model! {
    DefenderIsolationTarget = schema::objects::platform::microsoft_defender::DefenderIsolationTarget, "DefenderIsolationTarget", "A target of `isolate_devices` (`DefenderIsolationTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        device_id: Option<String> = "Column holding the device id (`deviceIdColumn`).",
        isolation_type: Option<schema::objects::platform::microsoft_defender::DefenderIsolationType> = "`full` or `selective` (`isolationType`).",
    }
}

py_model! {
    DefenderFileTarget = schema::objects::platform::microsoft_defender::DefenderFileTarget, "DefenderFileTarget", "A target of `allow_files` and `block_files` (`DefenderFileTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        sha1: Option<String> = "Column holding the file's SHA-1 (`sha1Column`).",
        sha256: Option<String> = "Column holding the file's SHA-256 (`sha256Column`).",
        device_groups: Option<Vec<String>> = "Device group names the action applies to (`deviceGroupNames`). Omitted: every device group.",
    }
}

py_model! {
    DefenderQuarantineTarget = schema::objects::platform::microsoft_defender::DefenderQuarantineTarget, "DefenderQuarantineTarget", "A target of `stop_and_quarantine_files` (`DefenderQuarantineTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        device_id: Option<String> = "Column holding the device id (`deviceIdColumn`).",
        sha1: Option<String> = "Column holding the file's SHA-1 (`sha1Column`).",
    }
}

py_model! {
    DefenderAccountSidTarget = schema::objects::platform::microsoft_defender::DefenderAccountSidTarget, "DefenderAccountSidTarget", "A target of `disable_users` and `force_user_password_resets`\n(`DefenderAccountSidTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        account_sid: Option<String> = "Column holding the account's SID (`accountSidColumn`).",
    }
}

py_model! {
    DefenderAccountObjectTarget = schema::objects::platform::microsoft_defender::DefenderAccountObjectTarget, "DefenderAccountObjectTarget", "A target of `mark_users_as_compromised` (`DefenderAccountObjectTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        account_object_id: Option<String> = "Column holding the account's Microsoft Entra object id\n(`accountObjectIdColumn`).",
    }
}

py_model! {
    DefenderEmailTarget = schema::objects::platform::microsoft_defender::DefenderEmailTarget, "DefenderEmailTarget", "A target of an email action (`DefenderEmailTarget`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        network_message_id: Option<String> = "Column holding the network message id (`networkMessageIdColumn`).",
        recipient: Option<String> = "Column holding the recipient (`recipientColumn`).",
    }
}

py_model! {
    DefenderSchedule = schema::objects::platform::microsoft_defender::DefenderSchedule, "DefenderSchedule", "How often the rule runs and how far back each run reads\n(`DefenderSchedule`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        frequency: String = "`NRT`, `<n>H`, or `<n>D`, `n` a positive integer without a leading zero.",
        lookback: Option<String> = "**Beta-only.** `<n>H` or `<n>D`. Omitted, Defender derives the lookback from the frequency;\nan update then sends the one Defender applies, when it has one (Request body).",
    }
}

py_model! {
    DefenderAlert = schema::objects::platform::microsoft_defender::DefenderAlert, "DefenderAlert", "The alert template (`DefenderAlert`). Every field has a deploy-time\ndefault.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        title: Option<String> = "Alert title. No Graph constraint.",
        description: Option<String> = "Alert description. No Graph constraint.",
        severity: Option<String> = "`Informational`, `Low`, `Medium`, `High`, or `Critical`, sent lower-cased; `Critical` is\nsent as `high`.",
        recommendation: Option<String> = "Recommended actions text. When unset, a create omits it and an update sends `\"\"` (Unset\nkeys). No Graph constraint.",
        techniques: Option<Vec<String>> = "MITRE ATT&CK technique or sub-technique ids (`T1528`, `T1059.001`). An empty list counts\nas unset. Left out, the techniques of the rule's objective are used. Sent grouped by\ntactic (ATT&CK).",
        custom_details: Option<IndexMap<String,String>> = "Alert custom details: detail name to result column. Unset: not sent on create, `{}` on update.",
        grouping: Option<schema::objects::platform::microsoft_defender::DefenderGrouping> = "**Beta-only.** `alert_per_event` (sent as `alertPerEvent`) or `single_alert`\n(`singleAlert`). `single_alert` groups the events of one run into one alert; it does not\nmerge alerts across runs. Omitted, Defender creates one alert per event.",
    }
}

py_model! {
    DefenderEntities = schema::objects::platform::microsoft_defender::DefenderEntities, "DefenderEntities", "Result columns mapped to the alert's entities (`DefenderEntities`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        hosts: Option<Vec<schema::objects::platform::microsoft_defender::DefenderHostMapping>> = "Devices (`hosts`).",
        accounts: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountMapping>> = "User accounts (`accounts`).",
        mailboxes: Option<Vec<schema::objects::platform::microsoft_defender::DefenderMailboxMapping>> = "Mailboxes (`mailboxes`).",
        files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderFileMapping>> = "Files (`files`).",
        processes: Option<Vec<schema::objects::platform::microsoft_defender::DefenderProcessMapping>> = "Processes (`processes`).",
        ips: Option<Vec<schema::objects::platform::microsoft_defender::DefenderIpMapping>> = "IP addresses (`ips`).",
        urls: Option<Vec<schema::objects::platform::microsoft_defender::DefenderUrlMapping>> = "URLs (`urls`).",
        dns: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDnsMapping>> = "DNS resolutions (`dns`).",
        registry_values: Option<Vec<schema::objects::platform::microsoft_defender::DefenderRegistryValueMapping>> = "Registry values (`registryValues`).",
        mail_messages: Option<Vec<schema::objects::platform::microsoft_defender::DefenderMailMessageMapping>> = "Mail messages (`mailMessages`).",
        mail_clusters: Option<Vec<schema::objects::platform::microsoft_defender::DefenderMailClusterMapping>> = "Mail clusters (`mailClusters`).",
        cloud_applications: Option<Vec<schema::objects::platform::microsoft_defender::DefenderCloudApplicationMapping>> = "Cloud applications (`cloudApplications`).",
        oauth_applications: Option<Vec<schema::objects::platform::microsoft_defender::DefenderOAuthApplicationMapping>> = "OAuth applications (`oAuthApplications`).",
        security_groups: Option<Vec<schema::objects::platform::microsoft_defender::DefenderSecurityGroupMapping>> = "Security groups (`securityGroups`).",
        azure_resources: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAzureResourceMapping>> = "Azure resources (`azureResources`).",
        amazon_resources: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAmazonResourceMapping>> = "Amazon resources (`amazonResources`).",
        google_cloud_resources: Option<Vec<schema::objects::platform::microsoft_defender::DefenderGoogleCloudResourceMapping>> = "Google Cloud resources (`googleCloudResources`).",
    }
}

py_model! {
    DefenderActions = schema::objects::platform::microsoft_defender::DefenderActions, "DefenderActions", "Automated actions run on the entities a detection finds\n(`DefenderActions`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        isolate_devices: Option<Vec<schema::objects::platform::microsoft_defender::DefenderIsolationTarget>> = "Isolate the devices (`isolateDevices`).",
        collect_investigation_packages: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>> = "Collect an investigation package (`collectInvestigationPackages`).",
        run_antivirus_scans: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>> = "Run an antivirus scan (`runAntivirusScans`).",
        initiate_investigations: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>> = "Start an automated investigation (`initiateInvestigations`).",
        restrict_app_executions: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>> = "Restrict app execution (`restrictAppExecutions`).",
        allow_files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderFileTarget>> = "Allow the files (`allowFiles`).",
        block_files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderFileTarget>> = "Block the files (`blockFiles`).",
        stop_and_quarantine_files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderQuarantineTarget>> = "Stop and quarantine the files (`stopAndQuarantineFiles`).",
        disable_users: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountSidTarget>> = "Disable the users (`disableUsers`).",
        force_user_password_resets: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountSidTarget>> = "Force a password reset (`forceUserPasswordResets`).",
        mark_users_as_compromised: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountObjectTarget>> = "Mark the users as compromised (`markUsersAsCompromised`).",
        soft_delete_emails: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>> = "Soft-delete the emails (`softDeleteEmails`).",
        hard_delete_emails: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>> = "Hard-delete the emails (`hardDeleteEmails`).",
        move_emails_to_deleted_items: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>> = "Move the emails to Deleted Items (`moveEmailsToDeletedItems`).",
        move_emails_to_inbox: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>> = "Move the emails to the inbox (`moveEmailsToInbox`).",
        move_emails_to_junk: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>> = "Move the emails to Junk (`moveEmailsToJunk`).",
    }
}

py_model! {
    DefenderScope = schema::objects::platform::microsoft_defender::DefenderScope, "DefenderScope", "Device groups the rule applies to (`DefenderScope`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        device_groups: Vec<String> = "Device group names.",
    }
}

py_model! {
    DefenderIncident = schema::objects::platform::microsoft_defender::DefenderIncident, "DefenderIncident", "Incident correlation (`DefenderIncident`). **Beta-only.**";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        exclude_from_correlation: bool = "`true`: each alert opens its own single-alert incident. `false`: alerts may be correlated\nwith related alerts (Defender's default).",
    }
}

py_model! {
    Exclusion = schema::objects::platform::exclusion::Exclusion, "Exclusion", "One exclusion of a block.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Unique among the block's exclusions: it names the exclusion in plans, findings and\ndeployment records.",
        reason: String = "Why the matches are expected. Never sent to the platform.",
        owner: String = "The team or person accountable for the exclusion.",
        expires: Option<String> = "The last day it applies (`YYYY-MM-DD`, inclusive, UTC). Required when `tenants` is set.",
        ticket: Option<String> = "A reference (URL or key) to the decision.",
        false_positive: Option<String> = "The `name` of the entry of the rule's `fidelity.false_positives` that explains these\nmatches. A `rule::1.x` has no such list. Never sent to the platform.",
        enabled: bool = "`false` keeps the entry without applying it.",
        tenants: Option<Vec<String>> = "The tenants it applies to; every tenant the block reaches when left out.",
        r#match: Option<Vec<schema::objects::platform::exclusion::Condition>> = "The conditions that must all hold. Exactly one of `match` and `raw`.",
        raw: Option<String> = "A filter in the block's language, appended to the query (KQL: `| where`, `filter`,\n`search` or `join kind=leftanti` stages).",
        r#let: Option<IndexMap<String,schema::objects::any::Any>> = "KQL `let` bindings, with `raw` only. Values are strings, numbers or booleans.",
    }
}

py_model! {
    MicrosoftDefenderConfig = schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig, "MicrosoftDefenderConfig", "Microsoft Defender custom detection rule, on the Microsoft Graph beta custom detection API\n(`MicrosoftDefenderConfig`).";
    identifier = <schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        query: String = "KQL. Multiline. Compiled with the applicable `exclusions` before deploy.",
        schedule: schema::objects::platform::microsoft_defender::DefenderSchedule = "How often the rule runs, and how far back each run reads.",
        alert: Option<schema::objects::platform::microsoft_defender::DefenderAlert> = "The alert template. Every field has a deploy-time default.",
        entities: Option<schema::objects::platform::microsoft_defender::DefenderEntities> = "Result columns mapped to the alert's entities.",
        actions: Option<schema::objects::platform::microsoft_defender::DefenderActions> = "Automated actions run on the entities a detection finds.",
        scope: Option<schema::objects::platform::microsoft_defender::DefenderScope> = "Device groups the rule applies to. Omitted: every device.",
        incident: Option<schema::objects::platform::microsoft_defender::DefenderIncident> = "**Beta-only.** Incident correlation.",
    }
}

py_model! {
    ElasticConfig = schema::objects::platform::elastic::ElasticConfig, "ElasticConfig", "Elastic Security detection rule (`ElasticConfig`).";
    identifier = <schema::objects::platform::elastic::ElasticConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        r#type: schema::objects::platform::elastic::RuleType = "Rule type: `query`, `eql`, `esql`, `threshold`, `new_terms`, `threat_match` or\n`machine_learning`. Kibana cannot change the type of an existing rule in place.",
        query: Option<String> = "The event query, in the language the type selects. Multiline. Not sent for\n`machine_learning`.",
        language: Option<schema::objects::platform::elastic::QueryLanguage> = "`kuery` (KQL) or `lucene`, for the event query of `query`, `threshold`, `new_terms`, and\n`threat_match`. Compiled as `kuery` when omitted. MUST NOT be set for `eql`, `esql`, or\n`machine_learning`.",
        index: Option<Vec<String>> = "Index patterns. A single pattern is a one-item list (`[logs-*]`). Omitted uses the tenant\n`setup.index`.",
        data_view_id: Option<String> = "One existing Kibana data view. Replaces `index`.",
        filters: Option<Vec<schema::objects::platform::elastic::ElasticFilter>> = "Rule query filters. Not Elastic Defend event filters.",
        scheduling: Option<schema::objects::platform::elastic::ElasticScheduling> = "Runs every, additional look-back, and max alerts per run.",
        severity: Option<schema::objects::platform::elastic::SeverityChoice> = "An `alert_severity` value, or a default plus severity overrides.",
        risk: Option<schema::objects::platform::elastic::RiskChoice> = "Risk score 0–100, or a score plus risk score overrides.",
        suppression: Option<schema::objects::platform::elastic::ElasticSuppression> = "Alert suppression.",
        highlighted_fields: Option<Vec<String>> = "Custom highlighted fields on the alert.",
        threshold: Option<schema::objects::platform::elastic::ElasticThreshold> = "Group-by fields and count.",
        new_terms: Option<schema::objects::platform::elastic::ElasticNewTerms> = "Fields whose new values alert, and the history window.",
        eql: Option<schema::objects::platform::elastic::ElasticEql> = "EQL-only settings.",
        threat: Option<schema::objects::platform::elastic::ElasticThreatMatch> = "The indicator side of an indicator match rule. Not the ATT&CK array.",
        machine_learning: Option<schema::objects::platform::elastic::ElasticMachineLearning> = "Anomaly jobs and threshold.",
        integration: Option<Vec<schema::objects::platform::elastic::IntegrationChoice>> = "Integrations the rule expects. Recorded on the rule; Fleet is not touched.",
        required_fields: Option<Vec<schema::objects::platform::elastic::ElasticRequiredField>> = "Fields the rule needs, with their mapping types.",
        guide: Option<schema::objects::platform::elastic::ElasticGuide> = "Investigation guide and Setup guide.",
        false_positives: Option<Vec<String>> = "Known false positives.",
        tags: Option<Vec<String>> = "Rule tags, after `opentide` and the tenant tags.",
        exceptions: Option<schema::objects::platform::elastic::ElasticExceptions> = "Exception lists to attach.",
        building_block: bool = "Building block rule: alerts are hidden from the default Alerts view.",
        overrides: Option<schema::objects::platform::elastic::ElasticOverrides> = "Rule name override and timestamp override.",
        actions: Option<schema::objects::platform::elastic::ElasticActions> = "Rule actions, response actions, and the Timeline template.",
    }
}

py_model! {
    ElasticSuppression = schema::objects::platform::elastic::ElasticSuppression, "ElasticSuppression", "Alert suppression (`ElasticSuppression`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        group_by: Option<Vec<String>> = "1–3 field names. Required for every type except `threshold`, where it is forbidden.",
        duration: Option<String> = "Suppression window. Required for `threshold`. Omitted on other types suppresses for the rule\nexecution only.",
        missing_fields_strategy: schema::objects::platform::elastic::MissingFieldsStrategy = "`suppress` or `doNotSuppress`: whether alerts missing a `group_by` field are suppressed\ntogether. Not sent for `threshold`.",
    }
}

py_model! {
    ElasticCardinality = schema::objects::platform::elastic::ElasticCardinality, "ElasticCardinality", "Count of distinct values (`ElasticCardinality`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "Field whose distinct values are counted.",
        value: i64 = "Minimum number of distinct values.",
    }
}

py_model! {
    ElasticThreshold = schema::objects::platform::elastic::ElasticThreshold, "ElasticThreshold", "Group-by fields and count (`ElasticThreshold`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: Vec<String> = "Group by, 0–5 fields. `[]` counts all matches.",
        value: i64 = "Threshold, at least 1.",
        cardinality: Option<schema::objects::platform::elastic::ElasticCardinality> = "Count: alert only when `field` has at least `value` distinct values.",
    }
}

py_model! {
    ElasticRequiredField = schema::objects::platform::elastic::ElasticRequiredField, "ElasticRequiredField", "A field the rule needs (`ElasticRequiredField`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Field name.",
        r#type: schema::objects::platform::elastic::FieldType = "Elasticsearch mapping type: `keyword`, `constant_keyword`, `wildcard`, `text`,\n`match_only_text`, `long`, `integer`, `short`, `byte`, `unsigned_long`, `double`, `float`,\n`half_float`, `scaled_float`, `date`, `date_nanos`, `boolean`, `ip`, `version`, `binary`,\n`geo_point`, `geo_shape`, `object`, `flattened`, or `nested`.",
    }
}

py_model! {
    ElasticIntegration = schema::objects::platform::elastic::ElasticIntegration, "ElasticIntegration", "An integration the rule expects (`ElasticIntegration`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        package: String = "Integration package, for example `windows`, `endpoint`, `aws`.",
        integration: Option<String> = "Policy template inside the package, for example `cloudtrail`.",
        version: String = "Semver range, for example `^2.0.0`.",
    }
}

py_model! {
    ElasticSeverityMapping = schema::objects::platform::elastic::ElasticSeverityMapping, "ElasticSeverityMapping", "A severity override (`ElasticSeverityMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "Source event field.",
        value: String = "The value the field must equal.",
        operator: schema::objects::platform::elastic::EqualsOperator = "`equals` is the only operator.",
        severity: schema::objects::platform::elastic::KibanaSeverity = "Kibana severity: `low`, `medium`, `high`, or `critical`.",
    }
}

py_model! {
    ElasticRiskScoreMapping = schema::objects::platform::elastic::ElasticRiskScoreMapping, "ElasticRiskScoreMapping", "A risk score override (`ElasticRiskScoreMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "Source event field holding a score.",
        operator: schema::objects::platform::elastic::EqualsOperator = "`equals` is the only operator.",
        value: String = "Kibana sends an empty string.",
    }
}

py_model! {
    ElasticThreatEntry = schema::objects::platform::elastic::ElasticThreatEntry, "ElasticThreatEntry", "An indicator field mapping (`ElasticThreatEntry`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "Field of the event that is compared with the indicator.",
        value: String = "Field of the indicator index that holds the value to match.",
        r#type: schema::objects::platform::elastic::MappingType = "`mapping` is the only type.",
        negate: Option<bool> = "`true` is the UI's DOES NOT MATCH. Not sent when null.",
    }
}

py_model! {
    ElasticThreatGroup = schema::objects::platform::elastic::ElasticThreatGroup, "ElasticThreatGroup", "A group of indicator mappings (`ElasticThreatGroup`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        entries: Vec<schema::objects::platform::elastic::ElasticThreatEntry> = "Field mappings in this group. Every entry must match (AND).",
    }
}

py_model! {
    ElasticScheduling = schema::objects::platform::elastic::ElasticScheduling, "ElasticScheduling", "Runs every, additional look-back, and max alerts per run (`ElasticScheduling`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        interval: String = "How often the rule runs, as a duration such as 5m.",
        lookback: String = "Additional look-back time. `0m` is valid.",
        max_alerts: Option<i64> = "Max alerts per run (`max_signals`). Omitted leaves the detection engine's default of 100.",
    }
}

py_model! {
    ElasticSeverity = schema::objects::platform::elastic::ElasticSeverity, "ElasticSeverity", "A default severity plus severity overrides (`ElasticSeverity`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        default: String = "An `alert_severity` value.",
        mapping: Option<Vec<schema::objects::platform::elastic::ElasticSeverityMapping>> = "Severity override: alerts whose `field` equals `value` get `severity`.",
    }
}

py_model! {
    ElasticRisk = schema::objects::platform::elastic::ElasticRisk, "ElasticRisk", "A score plus risk score overrides (`ElasticRisk`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        score: Option<i64> = "0–100. Omitted derives the score from the severity.",
        mapping: Option<Vec<schema::objects::platform::elastic::ElasticRiskScoreMapping>> = "Risk score override: the alert takes its score from `field`.",
    }
}

py_model! {
    ElasticOverrides = schema::objects::platform::elastic::ElasticOverrides, "ElasticOverrides", "Rule name override and timestamp override (`ElasticOverrides`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: Option<String> = "Rule name override: the alert title comes from this field.",
        timestamp: Option<String> = "Timestamp override: the rule's time range runs on this field instead of `@timestamp`.",
        disable_fallback: Option<bool> = "\"Do not use @timestamp as a fallback timestamp field\".",
    }
}

py_model! {
    ElasticGuide = schema::objects::platform::elastic::ElasticGuide, "ElasticGuide", "Investigation guide and Setup guide (`ElasticGuide`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        investigation: Option<String> = "Investigation guide (Kibana `note`). Markdown.",
        setup: Option<String> = "Setup guide (Kibana `setup`). Not the tenant `setup` table.",
    }
}

py_model! {
    ElasticExceptionList = schema::objects::platform::elastic::ElasticExceptionList, "ElasticExceptionList", "An existing exception list (`ElasticExceptionList`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        id: String = "Exception list id.",
        list_id: String = "Exception list `list_id`.",
        namespace_type: schema::objects::platform::elastic::NamespaceType = "`single` (one space) or `agnostic` (every space).",
        r#type: schema::objects::platform::elastic::ExceptionListType = "`detection` or `rule_default`.",
    }
}

py_model! {
    ElasticExceptions = schema::objects::platform::elastic::ElasticExceptions, "ElasticExceptions", "Exception lists to attach (`ElasticExceptions`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        endpoint: bool = "Attach the Elastic Endpoint exception list.",
        lists: Option<Vec<schema::objects::platform::elastic::ElasticExceptionList>> = "Existing exception lists.",
    }
}

py_model! {
    ElasticTimeline = schema::objects::platform::elastic::ElasticTimeline, "ElasticTimeline", "The Timeline template (`ElasticTimeline`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        id: Option<String> = "Timeline template id.",
        title: Option<String> = "Timeline template title.",
    }
}

py_model! {
    ElasticActions = schema::objects::platform::elastic::ElasticActions, "ElasticActions", "Rule actions, response actions, and the Timeline template (`ElasticActions`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        notify: Option<Vec<IndexMap<String,schema::objects::any::Any>>> = "Rule actions: connector `id`, `action_type_id`, `group`, `params`, and `frequency`, in\nKibana's shape. Copied unchanged.",
        respond: Option<Vec<IndexMap<String,schema::objects::any::Any>>> = "Response actions: `{endpoint: <command>, field?, comment?}` or `{osquery: {...}}`.",
        timeline: Option<schema::objects::platform::elastic::ElasticTimeline> = "Timeline template attached to the rule: `id` and `title`, both optional strings.",
    }
}

py_model! {
    ElasticFilter = schema::objects::platform::elastic::ElasticFilter, "ElasticFilter", "A rule query filter (`ElasticFilter`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: Option<String> = "Phrase shorthand: field to match.",
        value: Option<String> = "Phrase shorthand: value to match.",
        negate: bool = "Phrase shorthand: exclude matches.",
        meta: Option<IndexMap<String,schema::objects::any::Any>> = "Raw detection-engine filter `meta`.",
        query: Option<IndexMap<String,schema::objects::any::Any>> = "Raw detection-engine filter query.",
    }
}

py_model! {
    ElasticEql = schema::objects::platform::elastic::ElasticEql, "ElasticEql", "EQL-only settings (`ElasticEql`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        timestamp_field: Option<String> = "Timestamp field for EQL sequencing.",
        event_category_override: Option<String> = "Event category field.",
        tiebreaker_field: Option<String> = "Tiebreaker for events with equal timestamps.",
    }
}

py_model! {
    ElasticNewTerms = schema::objects::platform::elastic::ElasticNewTerms, "ElasticNewTerms", "Fields whose new values alert, and the history window (`ElasticNewTerms`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        fields: Vec<String> = "1–3 fields whose value, or combination of values, must be new.",
        history_window_start: String = "History window size. Sent as `now-<duration>`. Separate from the schedule.",
    }
}

py_model! {
    ElasticThreatMatch = schema::objects::platform::elastic::ElasticThreatMatch, "ElasticThreatMatch", "The indicator side of an indicator match rule (`ElasticThreatMatch`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        index: Vec<String> = "Indicator index patterns. Always a list.",
        query: String = "Indicator query.",
        language: Option<schema::objects::platform::elastic::QueryLanguage> = "`kuery` or `lucene`, for the indicator query.",
        mapping: Vec<schema::objects::platform::elastic::ElasticThreatGroup> = "Groups are OR. Entries in a group are AND.",
        filters: Option<Vec<IndexMap<String,schema::objects::any::Any>>> = "Indicator filters, in the same two shapes as the block `filters`.",
        indicator_path: Option<String> = "Indicator prefix override. Kibana's default is `threat.indicator`.",
    }
}

py_model! {
    ElasticMachineLearning = schema::objects::platform::elastic::ElasticMachineLearning, "ElasticMachineLearning", "Anomaly jobs and threshold (`ElasticMachineLearning`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        job_id: schema::objects::platform::elastic::JobId = "Existing anomaly detection job id or ids. Sent unchanged, in either shape. The block does not\ncreate jobs.",
        anomaly_threshold: i64 = "Anomaly score cutoff on Kibana's 0–100 scale.",
    }
}

py_model! {
    HarfangLabSigmaLogSource = schema::objects::platform::harfanglab::HarfangLabSigmaLogSource, "HarfangLabSigmaLogSource", "Sigma logsource (`HarfangLabSigmaLogSource`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        category: Option<String> = "Sigma logsource category (`process_creation`). Required unless `service` is set.",
        product: String = "Sigma logsource product (`windows`).",
        service: Option<String> = "Sigma logsource service: a Windows event log channel (`security`, `system`). Not empty.",
    }
}

py_model! {
    HarfangLabSigmaSelection = schema::objects::platform::harfanglab::HarfangLabSigmaSelection, "HarfangLabSigmaSelection", "A named selection (`HarfangLabSigmaSelection`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Selection name used by `condition`.",
        field: String = "Event field (`Image`, `CommandLine`).",
        value: schema::objects::platform::harfanglab::SelectionValue = "Match value: a string, a number, a boolean, `null`, or a Sigma list of strings, numbers\nand `null`. An unquoted number is sent as a number (`3.10` as `3.1`): quote a number\nwhose spelling matters.",
        modifiers: Option<Vec<String>> = "Sigma modifiers (`contains`, `endswith`). Empty when omitted.",
        group: Option<String> = "OR group within the selection `name`. The entries of one name that carry a group become\na Sigma list of maps, one map per group in the order each group first appears, which\nmatches when any map matches; the group names are not written. Either every entry of a\nname has a group or none does (`harfanglab_sigma_group_mixed`). Not empty\n(`harfanglab_sigma_empty`).",
    }
}

py_model! {
    HarfangLabSigma = schema::objects::platform::harfanglab::HarfangLabSigma, "HarfangLabSigma", "Behavioural rule (`HarfangLabSigma`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        logsource: schema::objects::platform::harfanglab::HarfangLabSigmaLogSource = "Sigma logsource: `product`, and `category`, `service`, or both.",
        selections: Vec<schema::objects::platform::harfanglab::HarfangLabSigmaSelection> = "Named selections.",
        condition: String = "Sigma condition expression (`selection`, `selection1 and selection2`).",
        false_positives: Option<Vec<String>> = "Sigma false-positive notes.",
    }
}

py_model! {
    HarfangLabYaraMeta = schema::objects::platform::harfanglab::HarfangLabYaraMeta, "HarfangLabYaraMeta", "Scan context, OS, and optional score override (`HarfangLabYaraMeta`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        context: Vec<String> = "Scan contexts. The value `file` is rewritten from `os`, each OS in the order written:\n`Windows` → `file.pe`, `MacOS` → `file.macho`, `Linux` → `file.elf`, so `os: [Windows,\nLinux]` writes `file.pe,file.elf`. Other context values are kept in place.",
        os: schema::objects::platform::harfanglab::HarfangLabYaraOs = "`Windows`, `MacOS`, or `Linux`, or a non-empty list of them; a value may join several with\ncommas and no blanks (`'Windows,Linux'`), as HarfangLab reads it. No system twice. Written to\nmeta `os`, the systems joined with commas (`os = \"Windows,Linux\"`).",
        arch: Option<Vec<String>> = "Architectures, joined with commas.",
        score: Option<schema::objects::platform::harfanglab::HarfangLabYaraScore> = "`Informational`, `Low`, `Medium`, `High`, or `Critical`, or a number from 0 to 100. A\nnumber is written as the meta `score`; a known word overrides the score taken from\n`response.alert_severity`. An unknown word falls back to that severity, then to 50.",
        classification: Option<String> = "Free-form classification written to meta.",
    }
}

py_model! {
    HarfangLabYara = schema::objects::platform::harfanglab::HarfangLabYara, "HarfangLabYara", "One form: `signature`, or the decomposed `meta`, `strings`, `condition`, and `imports`.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        signature: Option<String> = "A whole YARA text: imports, then one or more YARA rules, written out in the block. Deploy\nsends it as the YaraFile `content`, verbatim.",
        meta: Option<schema::objects::platform::harfanglab::HarfangLabYaraMeta> = "Decomposed form: scan context, OS, and optional score override. Required without\n`signature`.",
        strings: Option<String> = "Decomposed form: YARA string section body, one definition per line, without the\n`strings:` header. Optional: without it, the rule has no `strings:` section.",
        condition: Option<String> = "Decomposed form: YARA condition body, without the `condition:` header. Required without\n`signature`.",
        imports: Option<Vec<String>> = "Decomposed form: YARA modules (`pe`, `elf`). Each becomes `import \"<module>\"`.",
    }
}

py_model! {
    HarfangLabConfig = schema::objects::platform::harfanglab::HarfangLabConfig, "HarfangLabConfig", "HarfangLab Sigma or YARA rule (`HarfangLabConfig`).";
    identifier = <schema::objects::platform::harfanglab::HarfangLabConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        maturity: String = "Rule maturity. Mapped to HarfangLab `hl_status`.",
        confidence: String = "Analyst confidence. Mapped to `rule_confidence_override`.",
        action: String = "What the agent does on a match. Mapped to `global_state`.",
        tags: Option<Vec<String>> = "Sigma tags, and the YARA `tags` meta line of the decomposed form.",
        sigma: Option<schema::objects::platform::harfanglab::HarfangLabSigma> = "Behavioural rule. Not with `yara`.",
        yara: Option<schema::objects::platform::harfanglab::HarfangLabYara> = "File or memory scan rule. Not with `sigma`.",
    }
}

py_model! {
    SentinelTemplate = schema::objects::platform::sentinel::SentinelTemplate, "SentinelTemplate", "Analytics-rule template (`SentinelTemplate`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        uuid: String = "Sentinel alert-rule template name.",
        version: String = "Version of the alert-rule template the rule follows.",
    }
}

py_model! {
    SentinelTrigger = schema::objects::platform::sentinel::SentinelTrigger, "SentinelTrigger", "Result threshold (`SentinelTrigger`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        operator: String = "Sentinel trigger operator.",
        threshold: i64 = "Sentinel trigger threshold.",
    }
}

py_model! {
    SentinelScheduling = schema::objects::platform::sentinel::SentinelScheduling, "SentinelScheduling", "Run cadence, or NRT (`SentinelScheduling`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        nrt: Option<bool> = "`true` deploys `kind: NRT` and skips frequency, lookback, and trigger.",
        frequency: Option<String> = "Duration: ISO 8601, or shorthand converted to ISO 8601. How often a scheduled rule runs\n(`PT1H`). Required at deploy unless `nrt` is true.",
        lookback: Option<String> = "Duration: ISO 8601, or shorthand converted to ISO 8601. Query window (`PT2H`). Required at\ndeploy unless `nrt` is true.",
    }
}

py_model! {
    SentinelCustomDetails = schema::objects::platform::sentinel::SentinelCustomDetails, "SentinelCustomDetails", "An extra alert property (`SentinelCustomDetails`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        key: String = "Alert property name.",
        column: String = "Column of the query result that supplies its value.",
    }
}

py_model! {
    SentinelDynamicProperties = schema::objects::platform::sentinel::SentinelDynamicProperties, "SentinelDynamicProperties", "A column-driven alert property (`SentinelDynamicProperties`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        property: String = "Sentinel alert property. `Tactics` and `Severity` are sent as the tactics and severity column\noverrides. Any other value is an alert dynamic property.",
        column: String = "Column of the query result that supplies its value.",
    }
}

py_model! {
    SentinelAlert = schema::objects::platform::sentinel::SentinelAlert, "SentinelAlert", "Alert and incident presentation (`SentinelAlert`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        title: Option<String> = "Alert display-name format. Empty leaves the Sentinel default. The rule `name` is still the\nanalytics-rule display name.",
        description: Option<String> = "Alert description format.",
        severity: Option<String> = "Sentinel severity. When omitted, deploy uses `response.alert_severity`. `Critical` is sent as\n`High`.",
        suppression: schema::objects::platform::sentinel::Suppression = "`false` disables suppression and sends a one-hour duration. A duration, ISO 8601 or\nshorthand, enables suppression for that long. Boolean `true` fails deploy.",
        create_incident: bool = "Whether a firing alert opens an incident.",
        tactics: Option<Vec<String>> = "Sentinel tactic names (the ARM `AttackTactic` enum), sent when set; an empty list counts\nas unset. Left out, the tactics are those of the techniques that are sent: each `att&ck`\nstage maps to the tactic of the same name. Stealth, Defense Impairment, and the ICS Evasion\ntactic map to `DefenseEvasion`. A stage with no Sentinel tactic is dropped.",
        techniques: Option<Vec<schema::objects::platform::sentinel::SentinelTechnique>> = "ATT&CK v18 technique and sub-technique ids, the ATT&CK version Sentinel is aligned to. A\nsub-technique is sent in `subTechniques` and its parent in `techniques`. Sent when set; an\nempty list counts as unset. Left out, the techniques of the rule's objective are sent.",
        custom_details: Option<Vec<schema::objects::platform::sentinel::SentinelCustomDetails>> = "Extra alert properties.",
        dynamic_properties: Option<Vec<schema::objects::platform::sentinel::SentinelDynamicProperties>> = "Column-driven alert properties.",
    }
}

py_model! {
    SentinelAlertGrouping = schema::objects::platform::sentinel::SentinelAlertGrouping, "SentinelAlertGrouping", "Incident grouping (`SentinelAlertGrouping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        enabled: bool = "Group alerts into one incident.",
        reopen_closed_incidents: Option<bool> = "Reopen a matching closed incident. Deploy sends `false` when omitted.",
        grouping_lookback: Option<String> = "Duration: ISO 8601, or shorthand converted to ISO 8601. Required at deploy when `enabled` is\ntrue. When `enabled` is false and this is omitted, deploy sends `PT1H`.",
        matching: Option<String> = "Sentinel matching method. Deploy sends `AllEntities` when omitted.",
        group_by_entities: Option<Vec<String>> = "Entity types used when matching is selective.",
        group_by_alert_details: Option<Vec<String>> = "Alert-detail fields used when matching is selective.",
        group_by_custom_details: Option<Vec<String>> = "Custom-detail keys used when matching is selective.",
    }
}

py_model! {
    SentinelGrouping = schema::objects::platform::sentinel::SentinelGrouping, "SentinelGrouping", "Event grouping and incident grouping (`SentinelGrouping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        event: String = "Sentinel `aggregationKind`. `SingleAlert` groups events into one alert. `AlertPerResult`\nemits one alert per row.",
        alert: Option<schema::objects::platform::sentinel::SentinelAlertGrouping> = "Incident grouping. Required at deploy.",
    }
}

py_model! {
    SentinelMappingEntry = schema::objects::platform::sentinel::SentinelMappingEntry, "SentinelMappingEntry", "A column binding (`SentinelMappingEntry`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        identifier: String = "Entity identifier (`Name`, `Address`, …).",
        column: String = "Column of the query result that holds the identifier.",
    }
}

py_model! {
    SentinelEntityMapping = schema::objects::platform::sentinel::SentinelEntityMapping, "SentinelEntityMapping", "An entity mapping (`SentinelEntityMapping`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        entity: String = "Sentinel entity type (`Account`, `Host`, `IP`, `URL`, …).",
        mappings: Vec<schema::objects::platform::sentinel::SentinelMappingEntry> = "Column bindings for that entity.",
    }
}

py_model! {
    SentinelConfig = schema::objects::platform::sentinel::SentinelConfig, "SentinelConfig", "Microsoft Sentinel analytics rule (`SentinelConfig`).";
    identifier = <schema::objects::platform::sentinel::SentinelConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        query: String = "KQL. Multiline. Compiled with the applicable `exclusions` before deploy.",
        scheduling: schema::objects::platform::sentinel::SentinelScheduling = "Run cadence, or NRT.",
        alert: schema::objects::platform::sentinel::SentinelAlert = "Alert and incident presentation.",
        template: Option<schema::objects::platform::sentinel::SentinelTemplate> = "Analytics-rule template this rule was built from.",
        trigger: Option<schema::objects::platform::sentinel::SentinelTrigger> = "Result threshold. Ignored when `scheduling.nrt` is true.",
        grouping: Option<schema::objects::platform::sentinel::SentinelGrouping> = "Event grouping and incident grouping. Required at deploy.",
        entities: Option<Vec<schema::objects::platform::sentinel::SentinelEntityMapping>> = "Entity mappings from result columns.",
    }
}

py_model! {
    SentinelOneDetails = schema::objects::platform::sentinel_one::SentinelOneDetails, "SentinelOneDetails", "Overrides for name, description, severity, and expiration (`SentinelOneDetails`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: Option<String> = "STAR rule name. Deploy uses the Tide rule `name` when omitted.",
        description: Option<String> = "STAR description. Deploy uses the Tide rule `description` when omitted.",
        severity: Option<String> = "Sent as the STAR severity string. When omitted, deploy maps `response.alert_severity`:\n`Informational` and `Low` become `Low`; `Medium`, `High`, and `Critical` keep those names.",
        expiration: Option<String> = "When set, the rule is `Temporary` and this value is the expiration. When omitted, the rule is\n`Permanent`.",
    }
}

py_model! {
    SentinelOneSingleEvent = schema::objects::platform::sentinel_one::SentinelOneSingleEvent, "SentinelOneSingleEvent", "A single-event query (`SentinelOneSingleEvent`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        query: String = "S1QL. Multiline. Sent as `queryType: events`.",
    }
}

py_model! {
    SentinelOneSubQuery = schema::objects::platform::sentinel_one::SentinelOneSubQuery, "SentinelOneSubQuery", "A correlation sub-query (`SentinelOneSubQuery`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        query: String = "The sub-query, in S1QL.",
        matches_required: i64 = "Number of matches this sub-query needs within the correlation window.",
    }
}

py_model! {
    SentinelOneCorrelation = schema::objects::platform::sentinel_one::SentinelOneCorrelation, "SentinelOneCorrelation", "A correlation query (`SentinelOneCorrelation`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        entity: String = "Entity the sub-queries correlate on (`host`, `user`, …).",
        match_in_order: bool = "Whether sub-queries must match in list order.",
        time_window: String = "Correlation window (`1h`, `30m`).",
        sub_queries: Vec<schema::objects::platform::sentinel_one::SentinelOneSubQuery> = "Each item has `query` (S1QL) and `matches_required` (int).",
    }
}

py_model! {
    SentinelOneCondition = schema::objects::platform::sentinel_one::SentinelOneCondition, "SentinelOneCondition", "Single-event or correlation query (`SentinelOneCondition`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        r#type: schema::objects::platform::sentinel_one::ConditionType = "`Single Event` or `Correlation`.",
        single_event: Option<schema::objects::platform::sentinel_one::SentinelOneSingleEvent> = "Required at deploy when `type` is `Single Event`.",
        correlation: Option<schema::objects::platform::sentinel_one::SentinelOneCorrelation> = "Required at deploy when `type` is `Correlation`.",
        cool_off: Option<String> = "Renotify window (`30m`, `1h`). Intended to become `renotifyMinutes`. The current deployer\ndoes not convert it.",
    }
}

py_model! {
    SentinelOneResponse = schema::objects::platform::sentinel_one::SentinelOneResponse, "SentinelOneResponse", "Threat verdict and network quarantine (`SentinelOneResponse`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        treat_as_threat: schema::objects::platform::sentinel_one::TreatAsThreat = "`false` is sent as `UNDEFINED`.",
        network_quarantine: bool = "Quarantine the endpoint from the network.",
    }
}

py_model! {
    SentinelOneConfig = schema::objects::platform::sentinel_one::SentinelOneConfig, "SentinelOneConfig", "SentinelOne STAR rule (`SentinelOneConfig`).";
    identifier = <schema::objects::platform::sentinel_one::SentinelOneConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        condition: schema::objects::platform::sentinel_one::SentinelOneCondition = "Single-event or correlation query.",
        response: Option<schema::objects::platform::sentinel_one::SentinelOneResponse> = "Threat verdict and network quarantine. Omitted means neither action is sent.",
        details: Option<schema::objects::platform::sentinel_one::SentinelOneDetails> = "Overrides for name, description, severity, and expiration.",
    }
}

py_model! {
    SplunkRiskObject = schema::objects::platform::splunk::SplunkRiskObject, "SplunkRiskObject", "A risk object (`SplunkRiskObject`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "Result field holding the risk object.",
        r#type: String = "Risk object type (`system`, `user`, `other`).",
        score: i64 = "Risk score added to the object.",
    }
}

py_model! {
    SplunkThreatObject = schema::objects::platform::splunk::SplunkThreatObject, "SplunkThreatObject", "A threat object (`SplunkThreatObject`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        field: String = "Result field holding the threat object.",
        r#type: String = "Threat object type (`ip_address`, `domain`, …).",
    }
}

py_model! {
    SplunkConfig = schema::objects::platform::splunk::SplunkConfig, "SplunkConfig", "Splunk saved search (`SplunkConfig`).";
    identifier = <schema::objects::platform::splunk::SplunkConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        query: String = "The search the rule runs, in SPL.",
        scheduling: Option<schema::objects::platform::splunk::SplunkScheduling> = "Cron or frequency, and the search time range.",
        trigger: Option<schema::objects::platform::splunk::SplunkTrigger> = "Alert threshold, severity, and throttling.",
        actions: Option<schema::objects::platform::splunk::SplunkActions> = "Notable, risk, and email actions.",
        correlation_search: Option<bool> = "Force the Enterprise Security correlation-search action on or off. `null` follows the\ntenant.",
        advanced: Option<IndexMap<String,Option<schema::objects::platform::splunk::SavedSearchValue>>> = "`savedsearches.conf` keys no other field sets, sent as written at deploy: a custom alert\naction's `action.<name>.param.*`, for instance. A value is a string, number, boolean\n(`1` or `0`) or `null` (empty). A key the block also sets takes this value.",
    }
}

py_model! {
    SplunkSchedule = schema::objects::platform::splunk::SplunkSchedule, "SplunkSchedule", "When the search runs (`SplunkSchedule`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        frequency: Option<String> = "`Nm`, `Nh`, or `Nd` (`5m`, `1h`, `1d`), at most `60m`, `24h` or `30d`. A cron step starts\nagain with each hour, day or month, so `45m` or `7d` does not run evenly: use `cron`.",
        cron: Option<String> = "Cron expression. Wins over `frequency` when both are set.",
        custom_time: Option<String> = "Anchor for `frequency` when the tenant mode is `custom`. Format `HHhmm` (`09h15`). Required\nat deploy for that mode.",
    }
}

py_model! {
    SplunkTimerange = schema::objects::platform::splunk::SplunkTimerange, "SplunkTimerange", "The window the search covers (`SplunkTimerange`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        lookback: Option<String> = "`Nm`, `Nh`, or `Nd`. Deploy converts it to a Splunk earliest time (`-90m@m`), including the\ntenant skew and offset.",
        earliest: Option<String> = "Raw Splunk earliest time. Wins over `lookback`.",
        latest: Option<String> = "Raw Splunk latest time.",
    }
}

py_model! {
    SplunkScheduling = schema::objects::platform::splunk::SplunkScheduling, "SplunkScheduling", "Cron or frequency, and the search time range (`SplunkScheduling`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        r#type: Option<String> = "`Real Time` deploys a real-time search, which Splunk starts by `schedule` (every minute\nwhen there is none) and keeps running over `timerange.lookback`. Any other non-empty value, or a `schedule` with no `type`, deploys `is_scheduled = 1`.",
        expires: Option<String> = "Splunk `alert.expires` (`2h`, `1d`).",
        schedule: Option<schema::objects::platform::splunk::SplunkSchedule> = "When the search runs.",
        timerange: Option<schema::objects::platform::splunk::SplunkTimerange> = "Window the search covers.",
    }
}

py_model! {
    SplunkThrottling = schema::objects::platform::splunk::SplunkThrottling, "SplunkThrottling", "Suppression window (`SplunkThrottling`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        fields: Option<Vec<String>> = "`alert.suppress.fields`, joined with commas.",
        duration: Option<String> = "`alert.suppress.period`. When set, deploy also sets `alert.suppress` true.",
        group_name: Option<String> = "`alert.suppress.group_name`.",
    }
}

py_model! {
    SplunkTrigger = schema::objects::platform::splunk::SplunkTrigger, "SplunkTrigger", "Alert threshold, severity, and throttling (`SplunkTrigger`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        condition: Option<String> = "Splunk `counttype` (`number of events`, `number of hosts`, …).",
        comparator: Option<String> = "Splunk `relation` (`greater than`, `less than`, …).",
        threshold: Option<i64> = "Splunk `quantity`.",
        severity: Option<i64> = "Splunk `alert.severity` (1–6). When omitted, deploy maps `response.alert_severity`.",
        custom_condition: Option<String> = "Splunk `alert_condition` search.",
        r#type: Option<String> = "`once` (any case) sets `alert.digest_mode` true. Any other value sets it false.",
        throttling: Option<schema::objects::platform::splunk::SplunkThrottling> = "Suppression window.",
    }
}

py_model! {
    SplunkNotableEvent = schema::objects::platform::splunk::SplunkNotableEvent, "SplunkNotableEvent", "Notable event title and description (`SplunkNotableEvent`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        title: Option<String> = "`action.notable.param.rule_title`.",
        description: Option<String> = "`action.notable.param.rule_description`.",
    }
}

py_model! {
    SplunkNotableDrilldown = schema::objects::platform::splunk::SplunkNotableDrilldown, "SplunkNotableDrilldown", "Drilldown search name and query (`SplunkNotableDrilldown`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: Option<String> = "`action.notable.param.drilldown_name`.",
        search: Option<String> = "`action.notable.param.drilldown_search`.",
    }
}

py_model! {
    SplunkNotable = schema::objects::platform::splunk::SplunkNotable, "SplunkNotable", "Enterprise Security notable event (`SplunkNotable`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        event: Option<schema::objects::platform::splunk::SplunkNotableEvent> = "Notable event title and description.",
        drilldown: Option<schema::objects::platform::splunk::SplunkNotableDrilldown> = "Drilldown search name and query.",
        security_domain: Option<String> = "`action.notable.param.security_domain`, lowercased.",
    }
}

py_model! {
    SplunkRisk = schema::objects::platform::splunk::SplunkRisk, "SplunkRisk", "Enterprise Security risk action (`SplunkRisk`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        message: Option<String> = "`action.risk.param._risk_message`.",
        risk_objects: Option<Vec<schema::objects::platform::splunk::SplunkRiskObject>> = "Each item requires `field` (string), `type` (string), and `score` (int).",
        threat_objects: Option<Vec<schema::objects::platform::splunk::SplunkThreatObject>> = "Each item requires `field` (string) and `type` (string).",
    }
}

py_model! {
    SplunkEmailInclude = schema::objects::platform::splunk::SplunkEmailInclude, "SplunkEmailInclude", "What an email includes (`SplunkEmailInclude`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        results_link: Option<bool> = "`action.email.include.results_link`.",
        search_string: Option<bool> = "`action.email.include.search`.",
        trigger_condition: Option<bool> = "`action.email.include.trigger`.",
        trigger_time: Option<bool> = "`action.email.include.trigger_time`.",
    }
}

py_model! {
    SplunkEmail = schema::objects::platform::splunk::SplunkEmail, "SplunkEmail", "Email action (`SplunkEmail`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        to: Option<String> = "Recipients.",
        cc: Option<String> = "Carbon-copy recipients.",
        bcc: Option<String> = "Blind carbon-copy recipients.",
        priority: Option<String> = "Mail priority.",
        subject: Option<String> = "Subject line. Deploy key `action.email.subject`.",
        message: Option<String> = "Body. Deploy key `action.email.message.alert`.",
        content_type: Option<String> = "`action.email.content_type`.",
        send_csv: Option<bool> = "`action.email.sendcsv` as 1 or 0.",
        send_pdf: Option<bool> = "`action.email.sendpdf` as 1 or 0.",
        inline_results: Option<bool> = "`action.email.inline` as 1 or 0.",
        include: Option<schema::objects::platform::splunk::SplunkEmailInclude> = "What the email includes: results link, search string, trigger condition and trigger time.",
    }
}

py_model! {
    SplunkActions = schema::objects::platform::splunk::SplunkActions, "SplunkActions", "Notable, risk, and email actions (`SplunkActions`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        notable: Option<schema::objects::platform::splunk::SplunkNotable> = "Enterprise Security notable event. Sent only when the tenant has Enterprise Security\nenabled.",
        risk: Option<schema::objects::platform::splunk::SplunkRisk> = "Enterprise Security risk action. Sent only when the tenant has Enterprise Security\nenabled.",
        email: Option<schema::objects::platform::splunk::SplunkEmail> = "Email action.",
        allowed: Option<Vec<String>> = "The actions of the tenant's `actions_enabled` (its `default_actions` included) this\nrule may trigger. Unset: every one. `[]`: none. A name the tenant does not enable is\nignored. A modifier sets it to narrow a rule's actions by status, flag or tenant.",
    }
}

py_model! {
    SysdigException = schema::objects::platform::sysdig::SysdigException, "SysdigException", "A Falco exception (`SysdigException`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Exception name. Names SHOULD be unique in the block: Falco warns on a repeated name\n(`LOAD_EXCEPTION_NAME_NOT_UNIQUE`) and the engine reports it as a warning.",
        fields: schema::objects::platform::sysdig::OneOrMany = "One Falco field (the single-field form) or a list of fields (the tuple form).",
        comps: Option<schema::objects::platform::sysdig::OneOrMany> = "Comparison operators, leading and trailing blanks ignored. Tuple form: a list aligned with\n`fields`, each a Falco operator or, in Falco only, a modified operator; default `=` for\neach field.\nSingle-field form: `in`, `pmatch`, `intersects`, or, in Falco only, a modified operator\n(`startswith oneof`): Sysdig parses no modifier (`falco_modifier_unsupported`); default `in`.",
        values: Option<Vec<schema::objects::any::Any>> = "Tuple form: a list of rows, each a list aligned with `fields`. An item is a value or a list\nof values; a single value under a list comparison (`in`, `pmatch`, `intersects`, or a modified\noperator) is one value list, or the name of a list. Single-field form: a flat list of values.",
    }
}

py_model! {
    SysdigMacro = schema::objects::platform::sysdig::SysdigMacro, "SysdigMacro", "A block macro (`SysdigMacro`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "Macro name, matching `^[A-Za-z_][A-Za-z0-9_]*$`.",
        condition: String = "Falco condition. It may reference other macros and lists of this block.",
    }
}

py_model! {
    SysdigList = schema::objects::platform::sysdig::SysdigList, "SysdigList", "A block list (`SysdigList`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "List name, matching `^[A-Za-z_][A-Za-z0-9_]*$`.",
        items: Vec<schema::objects::platform::sysdig::ListItem> = "List items. An item may name another list of this block.",
    }
}

py_model! {
    SysdigConfig = schema::objects::platform::sysdig::SysdigConfig, "SysdigConfig", "Sysdig Secure or Falco rule (`SysdigConfig`).";
    identifier = <schema::objects::platform::sysdig::SysdigConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        condition: Option<String> = "Falco condition. Required for a new rule. With `append_to_rule`, the text appended to the\ntuned rule's condition, usually starting with `and not`. Multiline; deploy joins lines with\nsingle spaces.",
        append_to_rule: Option<String> = "Name of an existing Falco or Sysdig rule this block tunes.",
        source: Option<String> = "Event source, as Sysdig names it: `syscall` (the default), `awscloudtrail`,\n`azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `k8s_audit`, `okta`, `github`,\n`guardduty` or `windows`. Not the upstream plugin's `aws_cloudtrail`, which Sysdig\nnever runs, nor `observation`, which only Sysdig-managed policies hold.",
        output: Option<String> = "Falco output template, with `%field` references. Derived from the event source when\nomitted.",
        priority: Option<String> = "Falco priority: `EMERGENCY`, `ALERT`, `CRITICAL`, `ERROR`, `WARNING`, `NOTICE`,\n`INFORMATIONAL`, or `DEBUG`. Derived from `response.alert_severity` when omitted.",
        tags: Option<Vec<String>> = "Extra Falco tags. Deploy adds the derived ATT&CK, maturity, and tenant tags.",
        exceptions: Option<Vec<schema::objects::platform::sysdig::SysdigException>> = "Falco exceptions.",
        macros: Option<Vec<schema::objects::platform::sysdig::SysdigMacro>> = "Macros only this rule uses, expanded into the condition at deploy.",
        lists: Option<Vec<schema::objects::platform::sysdig::SysdigList>> = "Lists only this rule uses, expanded into the condition at deploy.",
        policies: Option<Vec<i64>> = "Sysdig policy ids the rule joins, on every tenant the block deploys\nto: a non-empty list of distinct positive integers, which replaces the\ntenant's `policies` for this rule (sysdig-1.1). Editors write each\npolicy's name as a trailing comment.",
        minimum_engine_version: Option<i64> = "Minimum Falco engine version the rule needs, as Sysdig's integer\n`minimumEngineVersion`. Omitted when unset.",
    }
}

py_model! {
    GraylogSchedule = schema::objects::platform::graylog::GraylogSchedule, "GraylogSchedule", "When the definition runs and the time range it searches\n(`GraylogSchedule`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        every: Option<String> = "How often the definition runs (`execute_every_ms`). Exclusive with `cron`.",
        window: Option<String> = "The time range each run searches (`search_within_ms`)",
        cron: Option<String> = "A Quartz cron expression of 6 or 7 fields (`0 */5 * * * ?`). Exclusive with `every`.",
        timezone: Option<String> = "The IANA time zone `cron` runs in",
    }
}

py_model! {
    GraylogAggregation = schema::objects::platform::graylog::GraylogAggregation, "GraylogAggregation", "Turns the filter into an aggregation (`GraylogAggregation`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        group_by: Option<schema::objects::platform::graylog::StringOrList> = "Message fields the events are grouped by",
        condition: String = "A boolean expression over series, in the condition grammar",
    }
}

py_model! {
    GraylogEventTemplate = schema::objects::platform::graylog::GraylogEventTemplate, "GraylogEventTemplate", "A constant or template event field value (`GraylogEventTemplate`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        template: String = "A Graylog template (`${source.<field>}`) or constant text, sent as written.",
    }
}

py_model! {
    GraylogLookupTable = schema::objects::platform::graylog::GraylogLookupTable, "GraylogLookupTable", "A lookup table and the message field keying it (`GraylogLookupTable`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        table: String = "The Graylog lookup table name.",
        key_field: String = "The message field whose value is the lookup key.",
    }
}

py_model! {
    GraylogEventLookup = schema::objects::platform::graylog::GraylogEventLookup, "GraylogEventLookup", "A lookup-table event field value (`GraylogEventLookup`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        lookup: schema::objects::platform::graylog::GraylogLookupTable = "A lookup-table value keyed by a message field.",
    }
}

py_model! {
    GraylogConfig = schema::objects::platform::graylog::GraylogConfig, "GraylogConfig", "Graylog event definition, Filter & Aggregation (`GraylogConfig`).";
    identifier = <schema::objects::platform::graylog::GraylogConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        query: String = "A Graylog search query, in the Graylog dialect",
        priority: Option<String> = "`Informational`, `Low`, `Medium`, `High`, or `Critical`",
        alert: bool = "`false` makes fired events plain events, not alerts",
        tags: Option<schema::objects::platform::graylog::StringOrList> = "Extra Graylog tags (Graylog 7.2+). Deploy adds the derived tags.",
        streams: Option<schema::objects::platform::graylog::StringOrList> = "Aliases from the tenant's `stream_ids` table",
        stream_categories: Option<schema::objects::platform::graylog::StringOrList> = "Graylog stream categories, as written",
        schedule: Option<schema::objects::platform::graylog::GraylogSchedule> = "When the definition runs and the time range it searches",
        event_limit: Option<i64> = "Filters only: the most events one run creates, 1–1,000",
        aggregation: Option<schema::objects::platform::graylog::GraylogAggregation> = "Turns the filter into an aggregation",
        event_fields: Option<IndexMap<String,schema::objects::platform::graylog::GraylogEventField>> = "Event field name → a value",
        event_key: Option<schema::objects::platform::graylog::StringOrList> = "Event fields that make up the event key",
        notifications: Option<schema::objects::platform::graylog::StringOrList> = "Aliases from the tenant's `notification_ids` table",
        grace_period: Option<String> = "No second notification for the same event key within this time",
        backlog: Option<i64> = "Messages attached to a notification, 0 or more",
        summary: Option<String> = "Event summary template (Graylog 7.1+)",
        remediation: Option<String> = "Remediation steps shown with the event",
    }
}

py_model! {
    ExabeamThreshold = schema::objects::platform::exabeam::ExabeamThreshold, "ExabeamThreshold", "A sequence's condition (`ExabeamThreshold`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        function: schema::objects::platform::exabeam::ExabeamFunction = "`count`, `unique_count`, `value`, `max`, `min`, `sum`, or `average`",
        field: Option<String> = "The field the function reads. Required except for `count`. `count` without a field counts\nevents.",
        operator: schema::objects::platform::exabeam::ExabeamOperator = "`more_than`, `less_than`, `in`, or `not_in`",
        value: Option<schema::objects::platform::exabeam::ExabeamValue> = "`more_than` and `less_than`: a number (`count` and `unique_count`: a non-negative\ninteger). `in` and `not_in`: a non-empty list of strings or numbers.",
        within: String = "The window: whole `m`, `h`, or `d`",
    }
}

py_model! {
    ExabeamSequence = schema::objects::platform::exabeam::ExabeamSequence, "ExabeamSequence", "One sequence: a filter and a condition (`ExabeamSequence`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        query: String = "A filter in the Exabeam Query Language, profile `rule`. Multiline in YAML.",
        name: Option<String> = "Sequence name, shown in the console",
        threshold: Option<schema::objects::platform::exabeam::ExabeamThreshold> = "The condition. Without it, the sequence triggers on any matching event.",
        group_by: Option<Vec<String>> = "One to three fields. A threshold is evaluated per value. With any match, the rule still\ntriggers on every matching event; to trigger once per value, also set `suppression.group_by`\nto these fields (Exabeam's granular suppression).",
    }
}

py_model! {
    ExabeamCorrelation = schema::objects::platform::exabeam::ExabeamCorrelation, "ExabeamCorrelation", "The window two or more sequences correlate in (`ExabeamCorrelation`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        within: String = "The window every sequence's condition must be met in: whole `m`, `h`, or `d`",
        group_by: Option<Vec<String>> = "Up to three fields every sequence shares (the API's limit; the console allows more)",
    }
}

py_model! {
    ExabeamSuppression = schema::objects::platform::exabeam::ExabeamSuppression, "ExabeamSuppression", "Repeated triggers suppressed (`ExabeamSuppression`). The YAML key is\n`for` (the Rust field is `for_`): `for_` as a key is an unknown key.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        for_: String = "Suppress repeated triggers for this long: whole `m`, `h`, `d`, or `w`",
        group_by: Option<Vec<String>> = "One to three fields. Suppress per value instead of for the whole rule.",
    }
}

py_model! {
    ExabeamEmail = schema::objects::platform::exabeam::ExabeamEmail, "ExabeamEmail", "An email when the rule triggers (`ExabeamEmail`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        recipients: Vec<String> = "One or more email addresses",
        subject: Option<String> = "Email subject",
        attach_csv: Option<bool> = "Attach the matching events as CSV",
    }
}

py_model! {
    ExabeamRecurrence = schema::objects::platform::exabeam::ExabeamRecurrence, "ExabeamRecurrence", "When the rule is active (`ExabeamRecurrence`). The YAML key is `from`\n(the Rust field is `from_`): `from_` as a key is an unknown key.";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        every: schema::objects::platform::exabeam::ExabeamEvery = "`day`, `week`, `month`, or `days` (a range of weekdays)",
        from_: String = "Start time, UTC, `H:MMZ` or `HH:MMZ` (`8:00Z`, `08:00Z`)",
        to: String = "End time, UTC, `H:MMZ` or `HH:MMZ`",
        days: Option<schema::objects::platform::exabeam::ExabeamDays> = "`week`: one or more weekday names (`monday` … `sunday`). `month`: day numbers 1–31. Not\nallowed otherwise.",
        last_day: Option<bool> = "`month` only: also the last day of the month. A `month` recurrence has `days`,\n`last_day: true`, or both.",
        first: Option<String> = "`days` only: the first weekday of the range",
        last: Option<String> = "`days` only: the last weekday of the range",
    }
}

py_model! {
    ExabeamConfig = schema::objects::platform::exabeam::ExabeamConfig, "ExabeamConfig", "Exabeam New-Scale SIEM correlation rule (`ExabeamConfig`).";
    identifier = <schema::objects::platform::exabeam::ExabeamConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        sequences: Vec<schema::objects::platform::exabeam::ExabeamSequence> = "One or more sequences, in the order the events happen. Each is a filter and a condition:\nany match, or a threshold.",
        correlation: Option<schema::objects::platform::exabeam::ExabeamCorrelation> = "Required with two or more sequences; not allowed with one.",
        severity: Option<schema::objects::platform::exabeam::ExabeamSeverity> = "`none`, `low`, `medium`, `high`, or `critical`. Derived from `response.alert_severity`\nwhen omitted.",
        outcome: Option<schema::objects::platform::exabeam::ExabeamOutcome> = "`alert` (an alert in Threat Center), `case`, or `none`. Default: `alert`.",
        email: Option<schema::objects::platform::exabeam::ExabeamEmail> = "Also send an email when the rule triggers.",
        suppression: Option<schema::objects::platform::exabeam::ExabeamSuppression> = "Suppress repeated triggers.",
        delay: Option<String> = "Evaluation delay, `7m` to `180m` (`3h`). Omitted: Exabeam's default of 7 minutes.",
        schedule: Option<Vec<schema::objects::platform::exabeam::ExabeamRecurrence>> = "When the rule is active. Omitted: always.",
        test_mode: Option<bool> = "Run the rule in test mode: it triggers and writes a `rule-trigger-test` event, with no\noutcome. Default: the tenant `test_mode`.",
    }
}

py_model! {
    GoogleSecopsMatch = schema::objects::platform::google_secops::GoogleSecopsMatch, "GoogleSecopsMatch", "The rule's match window (`GoogleSecopsMatch`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        group_by: Vec<String> = "The placeholders the rule groups by, each `$name`, non-empty, no repeats. Rendered joined\nwith `, `.",
        window: String = "The match window: `<n>m`, `<n>h`, or `<n>d`. A hop or sliding window is at most `14d`, a\ntumbling window at most `72h`.",
        r#type: Option<schema::objects::platform::google_secops::MatchType> = "`hop` (the default) renders `over`, `tumbling` renders `by`, `sliding` renders\n`over … before|after $pivot`.",
        pivot: Option<String> = "With `sliding`: the event variable the window is anchored on, `$name`.",
        direction: Option<schema::objects::platform::google_secops::MatchDirection> = "With `sliding`: `before` or `after`.",
    }
}

py_model! {
    GoogleSecopsOptions = schema::objects::platform::google_secops::GoogleSecopsOptions, "GoogleSecopsOptions", "The rule's options (`GoogleSecopsOptions`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        allow_zero_values: Option<bool> = "Keep zero values of match placeholders (`false` by default). Rendered\n`allow_zero_values = true`.",
        suppression_window: Option<String> = "Suppress repeated detections for this duration (`m`, `h`, `d`). Rendered\n`suppression_window = 1h`.",
    }
}

py_model! {
    GoogleSecopsSchedule = schema::objects::platform::google_secops::GoogleSecopsSchedule, "GoogleSecopsSchedule", "Schedule customizations (`GoogleSecopsSchedule`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        ensure_enrichment_completeness: Option<bool> = "Sent as `scheduleCustomizations.ensureEnrichmentCompleteness`. Google's default when\nomitted.",
        late_arriving_data_adjustment: Option<String> = "A duration (`30m`, `2h`), sent as `scheduleCustomizations.lateArrivingDataAdjustment` in\nseconds (`\"1800s\"`). Google's default when omitted.",
    }
}

py_model! {
    GoogleSecopsConfig = schema::objects::platform::google_secops::GoogleSecopsConfig, "GoogleSecopsConfig", "Google Security Operations YARA-L 2.0 detection rule (`GoogleSecopsConfig`).";
    identifier = <schema::objects::platform::google_secops::GoogleSecopsConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        setup: Option<String> = "YARA-L `setup` section text.",
        events: String = "YARA-L `events` section text.",
        r#match: Option<schema::objects::platform::google_secops::GoogleSecopsMatch> = "`group_by`, `window`, and `type` (`hop`, `tumbling`, `sliding` with `pivot` and\n`direction`). Required with two or more event variables.",
        outcome: Option<String> = "YARA-L `outcome` section text.",
        condition: String = "YARA-L `condition` section text.",
        options: Option<schema::objects::platform::google_secops::GoogleSecopsOptions> = "`allow_zero_values`, `suppression_window`.",
        export: Option<String> = "YARA-L `export` section text.",
        severity: Option<schema::objects::platform::google_secops::Severity> = "`Info`, `Low`, `Medium`, `High`, or `Critical`. Written as meta `severity`. Derived from\n`response.alert_severity` when omitted.",
        priority: Option<schema::objects::platform::google_secops::Severity> = "Same values. Written as meta `priority`. Default: the severity.",
        alerting: Option<bool> = "Whether detections become alerts. Default: `false` under\n`PREVIEW`, `true` under `RELEASE` and `UNIVERSAL`.",
        run_frequency: Option<schema::objects::platform::google_secops::RunFrequency> = "`LIVE`, `LIVE_CUSTOMIZABLE`, `HOURLY_CUSTOMIZABLE`, or `DAILY`. Not sent when omitted: a new\nrule gets Google's default, and an existing rule keeps its own.",
        schedule: Option<schema::objects::platform::google_secops::GoogleSecopsSchedule> = "Schedule customizations, for `LIVE_CUSTOMIZABLE` and `HOURLY_CUSTOMIZABLE` only.",
        meta: Option<IndexMap<String,String>> = "Extra meta keys, written after the derived meta in the order given.",
    }
}

py_model! {
    DatadogQuery = schema::objects::platform::datadog::DatadogQuery, "DatadogQuery", "One search over a data source (`DatadogQuery`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        query: String = "The Datadog search syntax, profile `rule`. Multiline in YAML.",
        name: Option<String> = "What conditions call the query: `[a-z][a-z0-9_]*`, unique in the block. Default: `a`, `b`, …\nby position; a `new_value` query has none unless it is set.",
        from_: Option<schema::objects::platform::datadog::DatadogSource> = "`logs`, `audit`, `events`, or `signals` (security signals). Default: `logs`.",
        group_by: Option<Vec<String>> = "Matches are counted per distinct combination of these fields' values.",
        keep_missing_groups: Option<bool> = "Keep an event that lacks a `group_by` value, grouped as `N/A`, instead of dropping it.\nDefault: `false`.",
        count_distinct: Option<String> = "The cases compare the number of distinct values of this field instead of events.",
        sum: Option<String> = "The cases compare this numeric field's sum.",
        max: Option<String> = "The cases compare this numeric field's maximum.",
        new_value: Option<Vec<String>> = "`method: new_value` only: one to five fields whose unseen values trigger.",
        location: Option<String> = "`method: impossible_travel` only: the field whose geolocation is compared between two\nevents of a user. Default: `@network.client.geoip`.",
        rules: Option<Vec<String>> = "`from: signals` only: the UUIDs of other opentide rules whose signals the query counts.\nDeploy matches their Datadog ids.",
    }
}

py_model! {
    DatadogStep = schema::objects::platform::datadog::DatadogStep, "DatadogStep", "One step of a sequence (`DatadogStep`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "What case conditions call the step: `[a-z][a-z0-9_]*`, unique among the steps.",
        condition: String = "Comparisons of query names, in the condition grammar, with whole numbers: `failed > 5`.",
        window: String = "The window the step's condition is tested over: `1m` to `1d`, a `detection.window` value\nother than `0`.",
        within: Option<String> = "Every step but the first: how soon after the step before it this one must match, `1m` to\n`1d`. Not set on the first step.",
    }
}

py_model! {
    DatadogDetection = schema::objects::platform::datadog::DatadogDetection, "DatadogDetection", "How the queries become a match (`DatadogDetection`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        method: Option<schema::objects::platform::datadog::DatadogMethod> = "`threshold`, `new_value`, `anomaly`, `impossible_travel`, `third_party`, or `sequence`. Default:\n`threshold`.",
        window: Option<String> = "The sliding window the cases are tested over: `0`, `1m`, `5m`, `10m`, `15m`, `30m`, `1h`,\n`2h`, `3h`, `6h`, `12h`, or `1d`. Default: `5m`. `anomaly`: `30m` only, the window Datadog\nstores. Not set with `new_value` or `sequence`, which have none.",
        learning: Option<String> = "How long Datadog learns what is normal. `new_value`: `0d` to `30d` (default `1d`).\n`anomaly`: `1h`, `6h`, `12h`, `1d`, `2d`, `7d`, or `14d`. `impossible_travel`: `1d` to `30d`,\na baseline of each user's locations.",
        learning_threshold: Option<i64> = "`new_value` only, instead of `learning`: learn until a value has been seen this many times,\n`0` or `1`.",
        forget_after: Option<String> = "`new_value` only, required: a learned value unseen for this long is new again, `1d` to `30d`,\nat least `learning`.",
        bucket: Option<String> = "`anomaly` only: the time bucket the baseline is computed on: `5m`, `10m`, `15m`, `30m`, `1h`,\nor `3h`.",
        tolerance: Option<i64> = "`anomaly` only: how far above the baseline counts as anomalous, 1 to 5.",
        baseline_user_locations: Option<bool> = "`impossible_travel` only: learn each user's usual locations first. Default: `true` when\n`learning` is set (its duration), else `false`; `true` alone takes Datadog's duration.",
        detect_ip_transitions: Option<bool> = "`impossible_travel` only: detect transitions between IP addresses of the same user.",
        signal_title: Option<String> = "`third_party` only: the signal's title, with template variables such as `{{@title}}`.",
        default_severity: Option<schema::objects::platform::datadog::DatadogSeverity> = "`third_party` only: the severity of a finding no case matches. Default: from\n`response.alert_severity`, else `info`.",
        default_notify: Option<Vec<String>> = "`third_party` only: who is notified of a finding no case matches, as a case's `notify`.",
        steps: Option<Vec<schema::objects::platform::datadog::DatadogStep>> = "`sequence` only: two to ten steps, in the order they must match.",
    }
}

py_model! {
    DatadogCase = schema::objects::platform::datadog::DatadogCase, "DatadogCase", "When a match becomes a signal (`DatadogCase`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        condition: Option<String> = "Comparisons of query names with whole numbers or other queries, joined by `&&` or `||`, grouped\nby parentheses, two conditions ordered by `THEN`: `failed > 10 && success > 0`. Required with\n`threshold` and `sequence` (whose conditions name steps); under `anomaly`, the number is a\npercentile (0.95, 0.99, 0.995, or 0.999); none with `new_value`, `impossible_travel`, or\n`third_party`.",
        name: Option<String> = "The case's name. Required, and unique, when the block has more than one case, but under\n`third_party`.",
        query: Option<String> = "`third_party` only, required there: the findings of the root queries this case takes, in the\nDatadog search syntax.",
        severity: Option<schema::objects::platform::datadog::DatadogSeverity> = "`info`, `low`, `medium`, `high`, or `critical`. Default: from `response.alert_severity`, else\n`info`.",
        notify: Option<Vec<String>> = "Tenant notification aliases or raw `@handles`. Left out in a `PREVIEW` deploy.",
    }
}

py_model! {
    DatadogSignal = schema::objects::platform::datadog::DatadogSignal, "DatadogSignal", "What happens to a signal once it exists (`DatadogSignal`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        group_by: Option<Vec<String>> = "Matches with the same values of these fields update one signal. Each is in some query's\n`group_by`. Default: no signal grouping.",
        keep_alive: Option<String> = "The signal stays open while a case matches again within this time: a `detection.window` value,\nat least the window. Default: `1h`.",
        max_duration: Option<String> = "The signal closes this long after its first match: a `detection.window` value, at least the\nwindow. Default: `1d`.",
        downgrade_non_production: Option<bool> = "One severity level lower when the `env` tag starts with `staging`, `test`, or `dev`. Default:\n`false`.",
        group_in_notification_title: Option<bool> = "Notifications put the group-by values in their title. Default: `false`.",
    }
}

py_model! {
    DatadogSchedule = schema::objects::platform::datadog::DatadogSchedule, "DatadogSchedule", "When a scheduled rule runs (`DatadogSchedule`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        rrule: String = "When the rule runs: an RFC 5545 recurrence rule without its `RRULE:` prefix, in upper case:\n`FREQ=HOURLY;INTERVAL=1`.",
        timezone: String = "The IANA time zone the rule's times are read in: `UTC`, `Europe/Brussels`.",
        start: Option<String> = "The first run, local time in `timezone`, as `YYYY-MM-DDThh:mm:ss`. With `start`, runs are at\nleast 30 minutes apart.",
    }
}

py_model! {
    DatadogCalculatedField = schema::objects::platform::datadog::DatadogCalculatedField, "DatadogCalculatedField", "A field computed from each event of a scheduled rule (`DatadogCalculatedField`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        name: String = "What queries call the field, as `#name` in a search or in `group_by`: a letter, then letters,\ndigits, `_`, `.`, or `-`; unique in the block.",
        expression: String = "How the field is computed from the event, in Datadog's calculated field syntax:\n`lower(@network.client.host)`.",
    }
}

py_model! {
    DatadogConfig = schema::objects::platform::datadog::DatadogConfig, "DatadogConfig", "Datadog Cloud SIEM detection rule (`DatadogConfig`).";
    identifier = <schema::objects::platform::datadog::DatadogConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        queries: Vec<schema::objects::platform::datadog::DatadogQuery> = "One or more searches, each with the name conditions call it by.",
        detection: Option<schema::objects::platform::datadog::DatadogDetection> = "How the queries become a match. Default: `method: threshold`, `window: 5m`.",
        cases: Vec<schema::objects::platform::datadog::DatadogCase> = "One or more cases, tested in order: the first that matches creates or updates the signal.",
        signal: Option<schema::objects::platform::datadog::DatadogSignal> = "What happens to the signal: grouping, how long it stays open, how it reads.",
        message: Option<String> = "The signal's message: Markdown with Datadog template variables. Default: derived from the\nrule's description and response.",
        tags: Option<Vec<String>> = "Datadog tags, added to the derived ones, such as `team:identity`. Datadog keeps their case on the\nrule; signals show them in lower case.",
        schedule: Option<schema::objects::platform::datadog::DatadogSchedule> = "Run the rule on a schedule instead of in real time. Default: real time.",
        calculated_fields: Option<Vec<schema::objects::platform::datadog::DatadogCalculatedField>> = "Fields computed from each event, which the queries read as `#name`. Scheduled rules only.",
    }
}

py_model! {
    Rapid7Threshold = schema::objects::platform::rapid7::Rapid7Threshold, "Rapid7Threshold", "Detect on the N-th match within a window (`Rapid7Threshold`).";
    identifier = ;
    schema_alias = ;
    rule = ;
    fields {
        min: Option<i64> = "The first detection comes on the N-th matching event, 1 to 5,000.",
        max: Option<i64> = "The last detection comes on the N-th matching event, 1 to 5,000.",
        within: String = "The window, `<n>m` or `<n>h`, at most `24h`. Sent as `timespan`, in the form of Rapid7's\nexamples (`24h`, `5m`).",
        group_by: Option<Vec<String>> = "Up to 3 keys: a separate window for each distinct set of values.",
        count_by: Option<Vec<String>> = "One key: count distinct values instead of events.",
    }
}

py_model! {
    Rapid7Config = schema::objects::platform::rapid7::Rapid7Config, "Rapid7Config", "Rapid7 SIEM custom detection rule (`Rapid7Config`, beta).";
    identifier = <schema::objects::platform::rapid7::Rapid7Config as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = ;
    fields {
        enabled: bool = "Whether this platform block is active.",
        name: String = "Platform-specific rule name.",
        platform_schema: Option<String> = "Platform schema identifier, for example `platform::sentinel::1.0`.",
        status: String = "Deployment status of this platform block, from the statuses in `deployment.toml`. Required:\nthe deploy planner selects on it.",
        flags: Option<Vec<String>> = "Platform flags.",
        tenants: Option<Vec<String>> = "Target tenant identifiers.",
        contributors: Option<Vec<String>> = "Platform contributors.",
        exclusions: Option<Vec<schema::objects::platform::exclusion::Exclusion>> = "Matches this block's query leaves out, per tenant and until a date.",
        query: String = "The whole LEQL rule: `from(event_type = …)` then one `where(…)`. Sent as `match_value`.",
        action: Option<schema::objects::platform::rapid7::Rapid7Action> = "What a match does: `alert` (`CREATES_ALERTS`), `investigation`\n(`CREATES_INVESTIGATIONS`), `notable` (`TRACKS_NOTABLE_EVENTS`), `assess`\n(`ASSESS_ACTIVITY`). `OFF` comes only from a `DISABLEMENT` status. Rapid7's own default\nwhen the field is left out is `CREATES_INVESTIGATIONS` (OpenAPI `RuleAction`); deploy\nalways sends it.",
        priority: Option<schema::objects::platform::rapid7::Rapid7Priority> = "`info`, `low`, `medium`, `high` or `critical`, sent as `priority_level`. Not used with\n`notable` or `assess`. Rapid7's `INHERITED` is never sent.",
        recommendation: Option<String> = "Advice shown on each detection. White space is collapsed.",
        threshold: Option<schema::objects::platform::rapid7::Rapid7Threshold> = "Detect on the N-th match within a window, instead of on every match.",
    }
}

/// `opentide._native.models`: every class, under its Pydantic name, and
/// [`ValidationError`]. The binding exports it as a submodule.
#[rustfmt::skip]
#[pymodule(submodule)]
pub mod models {
    #[pymodule_export]
    use super::BitdefenderActions;
    #[pymodule_export]
    use super::BitdefenderConfig;
    #[pymodule_export]
    use super::BitdefenderCriterion;
    #[pymodule_export]
    use super::BitdefenderDetection;
    #[pymodule_export]
    use super::BitdefenderProcessScope;
    #[pymodule_export]
    use super::BitdefenderTargets;
    #[pymodule_export]
    use super::BitdefenderYara;
    #[pymodule_export]
    use super::CarbonBlackConfig;
    #[pymodule_export]
    use super::CrowdstrikeConfig;
    #[pymodule_export]
    use super::CrowdstrikeDetails;
    #[pymodule_export]
    use super::CrowdstrikeSchedule;
    #[pymodule_export]
    use super::DatadogCalculatedField;
    #[pymodule_export]
    use super::DatadogCase;
    #[pymodule_export]
    use super::DatadogConfig;
    #[pymodule_export]
    use super::DatadogDetection;
    #[pymodule_export]
    use super::DatadogQuery;
    #[pymodule_export]
    use super::DatadogSchedule;
    #[pymodule_export]
    use super::DatadogSignal;
    #[pymodule_export]
    use super::DatadogStep;
    #[pymodule_export]
    use super::DefenderAccountMapping;
    #[pymodule_export]
    use super::DefenderAccountObjectTarget;
    #[pymodule_export]
    use super::DefenderAccountSidTarget;
    #[pymodule_export]
    use super::DefenderActions;
    #[pymodule_export]
    use super::DefenderAlert;
    #[pymodule_export]
    use super::DefenderAmazonResourceMapping;
    #[pymodule_export]
    use super::DefenderAzureResourceMapping;
    #[pymodule_export]
    use super::DefenderCloudApplicationMapping;
    #[pymodule_export]
    use super::DefenderDeviceTarget;
    #[pymodule_export]
    use super::DefenderDnsMapping;
    #[pymodule_export]
    use super::DefenderEmailTarget;
    #[pymodule_export]
    use super::DefenderEntities;
    #[pymodule_export]
    use super::DefenderFileMapping;
    #[pymodule_export]
    use super::DefenderFileTarget;
    #[pymodule_export]
    use super::DefenderGoogleCloudResourceMapping;
    #[pymodule_export]
    use super::DefenderHostMapping;
    #[pymodule_export]
    use super::DefenderIncident;
    #[pymodule_export]
    use super::DefenderIpMapping;
    #[pymodule_export]
    use super::DefenderIsolationTarget;
    #[pymodule_export]
    use super::DefenderMailClusterMapping;
    #[pymodule_export]
    use super::DefenderMailMessageMapping;
    #[pymodule_export]
    use super::DefenderMailboxMapping;
    #[pymodule_export]
    use super::DefenderOAuthApplicationMapping;
    #[pymodule_export]
    use super::DefenderProcessMapping;
    #[pymodule_export]
    use super::DefenderQuarantineTarget;
    #[pymodule_export]
    use super::DefenderRegistryValueMapping;
    #[pymodule_export]
    use super::DefenderSchedule;
    #[pymodule_export]
    use super::DefenderScope;
    #[pymodule_export]
    use super::DefenderSecurityGroupMapping;
    #[pymodule_export]
    use super::DefenderUrlMapping;
    #[pymodule_export]
    use super::DetectionExample;
    #[pymodule_export]
    use super::DetectionSignal;
    #[pymodule_export]
    use super::ElasticActions;
    #[pymodule_export]
    use super::ElasticCardinality;
    #[pymodule_export]
    use super::ElasticConfig;
    #[pymodule_export]
    use super::ElasticEql;
    #[pymodule_export]
    use super::ElasticExceptionList;
    #[pymodule_export]
    use super::ElasticExceptions;
    #[pymodule_export]
    use super::ElasticFilter;
    #[pymodule_export]
    use super::ElasticGuide;
    #[pymodule_export]
    use super::ElasticIntegration;
    #[pymodule_export]
    use super::ElasticMachineLearning;
    #[pymodule_export]
    use super::ElasticNewTerms;
    #[pymodule_export]
    use super::ElasticOverrides;
    #[pymodule_export]
    use super::ElasticRequiredField;
    #[pymodule_export]
    use super::ElasticRisk;
    #[pymodule_export]
    use super::ElasticRiskScoreMapping;
    #[pymodule_export]
    use super::ElasticScheduling;
    #[pymodule_export]
    use super::ElasticSeverity;
    #[pymodule_export]
    use super::ElasticSeverityMapping;
    #[pymodule_export]
    use super::ElasticSuppression;
    #[pymodule_export]
    use super::ElasticThreatEntry;
    #[pymodule_export]
    use super::ElasticThreatGroup;
    #[pymodule_export]
    use super::ElasticThreatMatch;
    #[pymodule_export]
    use super::ElasticThreshold;
    #[pymodule_export]
    use super::ElasticTimeline;
    #[pymodule_export]
    use super::ExabeamConfig;
    #[pymodule_export]
    use super::ExabeamCorrelation;
    #[pymodule_export]
    use super::ExabeamEmail;
    #[pymodule_export]
    use super::ExabeamRecurrence;
    #[pymodule_export]
    use super::ExabeamSequence;
    #[pymodule_export]
    use super::ExabeamSuppression;
    #[pymodule_export]
    use super::ExabeamThreshold;
    #[pymodule_export]
    use super::Exclusion;
    #[pymodule_export]
    use super::ExternalDetector;
    #[pymodule_export]
    use super::GoogleSecopsConfig;
    #[pymodule_export]
    use super::GoogleSecopsMatch;
    #[pymodule_export]
    use super::GoogleSecopsOptions;
    #[pymodule_export]
    use super::GoogleSecopsSchedule;
    #[pymodule_export]
    use super::GraylogAggregation;
    #[pymodule_export]
    use super::GraylogConfig;
    #[pymodule_export]
    use super::GraylogEventLookup;
    #[pymodule_export]
    use super::GraylogEventTemplate;
    #[pymodule_export]
    use super::GraylogLookupTable;
    #[pymodule_export]
    use super::GraylogSchedule;
    #[pymodule_export]
    use super::HarfangLabConfig;
    #[pymodule_export]
    use super::HarfangLabSigma;
    #[pymodule_export]
    use super::HarfangLabSigmaLogSource;
    #[pymodule_export]
    use super::HarfangLabSigmaSelection;
    #[pymodule_export]
    use super::HarfangLabYara;
    #[pymodule_export]
    use super::HarfangLabYaraMeta;
    #[pymodule_export]
    use super::MicrosoftDefenderConfig;
    #[pymodule_export]
    use super::ObjectMetadata;
    #[pymodule_export]
    use super::ObjectReferences;
    #[pymodule_export]
    use super::ObjectiveBody;
    #[pymodule_export]
    use super::ObjectiveBodyV1_1;
    #[pymodule_export]
    use super::ObjectiveComposition;
    #[pymodule_export]
    use super::ObjectiveV1_0;
    #[pymodule_export]
    use super::ObjectiveV1_1;
    #[pymodule_export]
    use super::Organisation;
    #[pymodule_export]
    use super::Rapid7Config;
    #[pymodule_export]
    use super::Rapid7Threshold;
    #[pymodule_export]
    use super::ResponseProcedure;
    #[pymodule_export]
    use super::ResponseSearch;
    #[pymodule_export]
    use super::RuleConfigurations;
    #[pymodule_export]
    use super::RuleMetadata;
    #[pymodule_export]
    use super::RuleResponse;
    #[pymodule_export]
    use super::RuleV1_0;
    #[pymodule_export]
    use super::RuleV1_1;
    #[pymodule_export]
    use super::SentinelAlert;
    #[pymodule_export]
    use super::SentinelAlertGrouping;
    #[pymodule_export]
    use super::SentinelConfig;
    #[pymodule_export]
    use super::SentinelCustomDetails;
    #[pymodule_export]
    use super::SentinelDynamicProperties;
    #[pymodule_export]
    use super::SentinelEntityMapping;
    #[pymodule_export]
    use super::SentinelGrouping;
    #[pymodule_export]
    use super::SentinelMappingEntry;
    #[pymodule_export]
    use super::SentinelOneCondition;
    #[pymodule_export]
    use super::SentinelOneConfig;
    #[pymodule_export]
    use super::SentinelOneCorrelation;
    #[pymodule_export]
    use super::SentinelOneDetails;
    #[pymodule_export]
    use super::SentinelOneResponse;
    #[pymodule_export]
    use super::SentinelOneSingleEvent;
    #[pymodule_export]
    use super::SentinelOneSubQuery;
    #[pymodule_export]
    use super::SentinelScheduling;
    #[pymodule_export]
    use super::SentinelTemplate;
    #[pymodule_export]
    use super::SentinelTrigger;
    #[pymodule_export]
    use super::SignalBinding;
    #[pymodule_export]
    use super::SignalData;
    #[pymodule_export]
    use super::SplunkActions;
    #[pymodule_export]
    use super::SplunkConfig;
    #[pymodule_export]
    use super::SplunkEmail;
    #[pymodule_export]
    use super::SplunkEmailInclude;
    #[pymodule_export]
    use super::SplunkNotable;
    #[pymodule_export]
    use super::SplunkNotableDrilldown;
    #[pymodule_export]
    use super::SplunkNotableEvent;
    #[pymodule_export]
    use super::SplunkRisk;
    #[pymodule_export]
    use super::SplunkRiskObject;
    #[pymodule_export]
    use super::SplunkSchedule;
    #[pymodule_export]
    use super::SplunkScheduling;
    #[pymodule_export]
    use super::SplunkThreatObject;
    #[pymodule_export]
    use super::SplunkThrottling;
    #[pymodule_export]
    use super::SplunkTimerange;
    #[pymodule_export]
    use super::SplunkTrigger;
    #[pymodule_export]
    use super::SysdigConfig;
    #[pymodule_export]
    use super::SysdigException;
    #[pymodule_export]
    use super::SysdigList;
    #[pymodule_export]
    use super::SysdigMacro;
    #[pymodule_export]
    use super::ThreatActor;
    #[pymodule_export]
    use super::ThreatBody;
    #[pymodule_export]
    use super::ThreatVectorV1_0;
    #[pymodule_export]
    use super::ThreatVectorV1_1;

    /// The error `model_validate` raises: a `ValueError` whose instances
    /// have `errors()` (each error's `type`, `loc`, `msg`, and `input` and
    /// `ctx` when it records them), `error_count()` and `title`.
    #[pymodule_export]
    #[allow(non_upper_case_globals)]
    const ValidationError: crate::models::ValidationErrorClass = crate::models::ValidationErrorClass;
}

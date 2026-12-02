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
    schema::objects::platform::google_secops::MatchDirection => hint::STR,
    schema::objects::platform::google_secops::MatchType => hint::STR,
    schema::objects::platform::google_secops::RunFrequency => hint::STR,
    schema::objects::platform::google_secops::Severity => hint::STR,
    schema::objects::platform::graylog::StringOrList => type_hint_union!(hint::STR, hint::STRS),
    schema::objects::platform::harfanglab::SelectionValue => type_hint_union!(hint::STR, hint::STRS, hint::BOOL, hint::INT, hint::FLOAT),
    schema::objects::platform::microsoft_defender::DefenderGrouping => hint::STR,
    schema::objects::platform::microsoft_defender::DefenderIsolationType => hint::STR,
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
    Organisation = schema::objects::metadata::Organisation, "Organisation";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        uuid: String,
        name: String,
    }
}

py_model! {
    ObjectMetadata = schema::objects::metadata::ObjectMetadata, "ObjectMetadata";
    identifier = ;
    schema_alias = schema_id: String;
    rule = false;
    fields {
        uuid: String,
        schema_id: String,
        version: schema::objects::metadata::Version,
        created: String,
        modified: String,
        tlp: String,
        author: Option<String>,
        contributors: Option<Vec<String>>,
        organisation: Option<schema::objects::metadata::Organisation>,
    }
}

py_model! {
    RuleMetadata = schema::objects::metadata::RuleMetadata, "RuleMetadata";
    identifier = ;
    schema_alias = schema_id: String;
    rule = false;
    fields {
        uuid: String,
        schema_id: String,
        version: schema::objects::metadata::Version,
        created: String,
        modified: String,
        tlp: String,
        author: Option<String>,
        contributors: Option<Vec<String>>,
        organisation: Option<schema::objects::metadata::Organisation>,
        reviewed: Option<String>,
    }
}

py_model! {
    ObjectReferences = schema::objects::metadata::ObjectReferences, "ObjectReferences";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        public: Option<BTreeMap<i64,String>>,
        internal: Option<IndexMap<String,String>>,
        reports: Option<Vec<String>>,
    }
}

py_model! {
    SignalData = schema::objects::objective::SignalData, "SignalData";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        availability: String,
        requirements: String,
        logsources: Option<Vec<String>>,
    }
}

py_model! {
    ExternalDetector = schema::objects::objective::ExternalDetector, "ExternalDetector";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        technology: String,
        description: String,
        link: Option<String>,
    }
}

py_model! {
    DetectionExample = schema::objects::objective::DetectionExample, "DetectionExample";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        description: String,
        link: String,
        language: Option<String>,
        query: Option<String>,
    }
}

py_model! {
    DetectionSignal = schema::objects::objective::DetectionSignal, "DetectionSignal";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        uuid: String,
        description: String,
        severity: String,
        data: schema::objects::objective::SignalData,
        methodology: String,
        entities: Vec<String>,
        effort: Option<i64>,
        detectors: Option<Vec<schema::objects::objective::ExternalDetector>>,
        examples: Option<Vec<schema::objects::objective::DetectionExample>>,
        parent: Option<String>,
    }
}

py_model! {
    ObjectiveComposition = schema::objects::objective::ObjectiveComposition, "ObjectiveComposition";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        strategy: String,
        description: String,
    }
}

py_model! {
    ObjectiveBody = schema::objects::objective::ObjectiveBody, "ObjectiveBody";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        priority: String,
        r#type: String,
        description: String,
        signals: Vec<schema::objects::objective::DetectionSignal>,
        composition: schema::objects::objective::ObjectiveComposition,
        investment: Option<String>,
        threats: Option<Vec<String>>,
        mitre_attack: Option<Vec<String>>,
    }
}

py_model! {
    ObjectiveV1_0 = schema::objects::objective::ObjectiveV1_0, "DetectionObjective";
    identifier = schema::objects::objective::ObjectiveV1_0::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        metadata: schema::objects::metadata::ObjectMetadata,
        objective: schema::objects::objective::ObjectiveBody,
        references: Option<schema::objects::metadata::ObjectReferences>,
    }
}

py_model! {
    ResponseSearch = schema::objects::response::ResponseSearch, "ResponseSearch";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        purpose: String,
        system: String,
        query: String,
    }
}

py_model! {
    ResponseProcedure = schema::objects::response::ResponseProcedure, "ResponseProcedure";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        analysis: String,
        searches: Option<Vec<schema::objects::response::ResponseSearch>>,
        containment: Option<String>,
    }
}

py_model! {
    RuleResponse = schema::objects::response::RuleResponse, "RuleResponse";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        alert_severity: String,
        playbook: Option<String>,
        responders: Option<String>,
        procedure: Option<schema::objects::response::ResponseProcedure>,
    }
}

py_model! {
    RuleConfigurations = schema::objects::rule::RuleConfigurations, "RuleConfigurations";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        sentinel: Option<schema::objects::platform::sentinel::SentinelConfig>,
        microsoft_defender: Option<schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig>,
        splunk: Option<schema::objects::platform::splunk::SplunkConfig>,
        sentinel_one: Option<schema::objects::platform::sentinel_one::SentinelOneConfig>,
        crowdstrike: Option<schema::objects::platform::crowdstrike::CrowdstrikeConfig>,
        harfanglab: Option<schema::objects::platform::harfanglab::HarfangLabConfig>,
        carbon_black_cloud: Option<schema::objects::platform::carbon_black::CarbonBlackConfig>,
        elastic: Option<schema::objects::platform::elastic::ElasticConfig>,
        sysdig: Option<schema::objects::platform::sysdig::SysdigConfig>,
        bitdefender: Option<schema::objects::platform::bitdefender::BitdefenderConfig>,
        graylog: Option<schema::objects::platform::graylog::GraylogConfig>,
        exabeam: Option<schema::objects::platform::exabeam::ExabeamConfig>,
        google_secops: Option<schema::objects::platform::google_secops::GoogleSecopsConfig>,
        datadog: Option<schema::objects::platform::datadog::DatadogConfig>,
    }
}

py_model! {
    RuleV1_0 = schema::objects::rule::RuleV1_0, "DetectionRule";
    identifier = schema::objects::rule::RuleV1_0::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = true;
    fields {
        name: String,
        metadata: schema::objects::metadata::ObjectMetadata,
        description: String,
        status: Option<String>,
        severity: Option<String>,
        techniques: Vec<String>,
        platforms: IndexMap<String,IndexMap<String,schema::objects::any::Any>>,
        references: Option<schema::objects::metadata::ObjectReferences>,
        detection_model: Option<String>,
        response: Option<schema::objects::response::RuleResponse>,
        configurations: Option<schema::objects::rule::RuleConfigurations>,
        file: Option<String>,
    }
}

py_model! {
    RuleV1_1 = schema::objects::rule::RuleV1_1, "DetectionRule_v1_1";
    identifier = schema::objects::rule::RuleV1_1::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = true;
    fields {
        name: String,
        metadata: schema::objects::metadata::RuleMetadata,
        description: String,
        status: Option<String>,
        severity: Option<String>,
        techniques: Vec<String>,
        platforms: IndexMap<String,IndexMap<String,schema::objects::any::Any>>,
        references: Option<schema::objects::metadata::ObjectReferences>,
        detection_model: Option<String>,
        response: Option<schema::objects::response::RuleResponse>,
        configurations: Option<schema::objects::rule::RuleConfigurations>,
        file: Option<String>,
    }
}

py_model! {
    ThreatActor = schema::objects::threat::ThreatActor, "ThreatActor";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        sighting: Option<String>,
        references: Option<Vec<String>>,
    }
}

py_model! {
    ThreatBody = schema::objects::threat::ThreatBody, "ThreatBody";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        description: String,
        severity: String,
        impact: Vec<String>,
        leverage: Vec<String>,
        viability: String,
        terrain: String,
        surface: Vec<String>,
        mitre_attack: Vec<String>,
        actors: Option<Vec<schema::objects::threat::ThreatActor>>,
        killchain: Option<schema::objects::threat::Killchain>,
        chaining: Option<Vec<IndexMap<String,String>>>,
        cve: Option<Vec<String>>,
    }
}

py_model! {
    ThreatVectorV1_0 = schema::objects::threat::ThreatVectorV1_0, "ThreatVector";
    identifier = schema::objects::threat::ThreatVectorV1_0::SCHEMA_IDENTIFIER;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        criticality: String,
        metadata: schema::objects::metadata::ObjectMetadata,
        threat: schema::objects::threat::ThreatBody,
        references: Option<schema::objects::metadata::ObjectReferences>,
    }
}

py_model! {
    BitdefenderCriterion = schema::objects::platform::bitdefender::BitdefenderCriterion, "BitdefenderCriterion";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        is_: Option<schema::objects::platform::bitdefender::CriterionValue>,
        contains: Option<String>,
        any_: Option<Vec<schema::objects::platform::bitdefender::CriterionValue>>,
    }
}

py_model! {
    BitdefenderDetection = schema::objects::platform::bitdefender::BitdefenderDetection, "BitdefenderDetection";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        target: String,
        criteria: Vec<schema::objects::platform::bitdefender::BitdefenderCriterion>,
        alert: Option<String>,
    }
}

py_model! {
    BitdefenderYara = schema::objects::platform::bitdefender::BitdefenderYara, "BitdefenderYara";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        signature: String,
        on_access: bool,
    }
}

py_model! {
    BitdefenderTargets = schema::objects::platform::bitdefender::BitdefenderTargets, "BitdefenderTargets";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        endpoint_tags: Option<Vec<String>>,
        companies: Option<Vec<String>>,
    }
}

py_model! {
    BitdefenderProcessScope = schema::objects::platform::bitdefender::BitdefenderProcessScope, "BitdefenderProcessScope";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        include_parent: bool,
        include_children: bool,
    }
}

py_model! {
    BitdefenderActions = schema::objects::platform::bitdefender::BitdefenderActions, "BitdefenderActions";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        isolate: Option<bool>,
        collect_investigation_package: Option<bool>,
        sandbox: Option<bool>,
        kill_process: Option<schema::objects::platform::bitdefender::ProcessAction>,
        antimalware_scan: Option<schema::objects::platform::bitdefender::ScanType>,
        quarantine: Option<schema::objects::platform::bitdefender::ProcessAction>,
        risk_scan: Option<bool>,
    }
}

py_model! {
    BitdefenderConfig = schema::objects::platform::bitdefender::BitdefenderConfig, "BitdefenderConfig";
    identifier = <schema::objects::platform::bitdefender::BitdefenderConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        severity: Option<schema::objects::platform::bitdefender::Severity>,
        tags: Option<Vec<String>>,
        targets: Option<schema::objects::platform::bitdefender::BitdefenderTargets>,
        actions: Option<schema::objects::platform::bitdefender::BitdefenderActions>,
        detection: Option<schema::objects::platform::bitdefender::BitdefenderDetection>,
        yara: Option<schema::objects::platform::bitdefender::BitdefenderYara>,
    }
}

py_model! {
    CarbonBlackConfig = schema::objects::platform::carbon_black::CarbonBlackConfig, "CarbonBlackConfig";
    identifier = <schema::objects::platform::carbon_black::CarbonBlackConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        query: String,
        organizations: Option<Vec<String>>,
        watchlist: Option<String>,
        report: Option<String>,
        tags: Option<Vec<String>>,
    }
}

py_model! {
    CrowdstrikeDetails = schema::objects::platform::crowdstrike::CrowdstrikeDetails, "CrowdstrikeDetails";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        trigger: String,
        outcome: String,
        name: Option<String>,
        description: Option<String>,
        severity: Option<String>,
        tactic: Option<String>,
        technique: Option<String>,
    }
}

py_model! {
    CrowdstrikeSchedule = schema::objects::platform::crowdstrike::CrowdstrikeSchedule, "CrowdstrikeSchedule";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        frequency: String,
        lookback: String,
        start: Option<String>,
        end: Option<String>,
    }
}

py_model! {
    CrowdstrikeConfig = schema::objects::platform::crowdstrike::CrowdstrikeConfig, "CrowdstrikeConfig";
    identifier = <schema::objects::platform::crowdstrike::CrowdstrikeConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        details: schema::objects::platform::crowdstrike::CrowdstrikeDetails,
        schedule: schema::objects::platform::crowdstrike::CrowdstrikeSchedule,
        query: String,
    }
}

py_model! {
    DefenderHostMapping = schema::objects::platform::microsoft_defender::DefenderHostMapping, "DefenderHostMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        device_id: Option<String>,
        name: Option<String>,
        dns_domain: Option<String>,
        netbios_name: Option<String>,
        nt_domain: Option<String>,
    }
}

py_model! {
    DefenderAccountMapping = schema::objects::platform::microsoft_defender::DefenderAccountMapping, "DefenderAccountMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        aad_user_id: Option<String>,
        sid: Option<String>,
        upn: Option<String>,
        upn_suffix: Option<String>,
        name: Option<String>,
        nt_domain: Option<String>,
        dns_domain: Option<String>,
    }
}

py_model! {
    DefenderMailboxMapping = schema::objects::platform::microsoft_defender::DefenderMailboxMapping, "DefenderMailboxMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        primary_address: Option<String>,
    }
}

py_model! {
    DefenderFileMapping = schema::objects::platform::microsoft_defender::DefenderFileMapping, "DefenderFileMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: Option<String>,
        sha1: Option<String>,
        sha256: Option<String>,
    }
}

py_model! {
    DefenderProcessMapping = schema::objects::platform::microsoft_defender::DefenderProcessMapping, "DefenderProcessMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        sha1: Option<String>,
        sha256: Option<String>,
    }
}

py_model! {
    DefenderIpMapping = schema::objects::platform::microsoft_defender::DefenderIpMapping, "DefenderIpMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        address: Option<String>,
        scope: Option<String>,
    }
}

py_model! {
    DefenderUrlMapping = schema::objects::platform::microsoft_defender::DefenderUrlMapping, "DefenderUrlMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        address: Option<String>,
    }
}

py_model! {
    DefenderDnsMapping = schema::objects::platform::microsoft_defender::DefenderDnsMapping, "DefenderDnsMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        domain_name: Option<String>,
        host_ip_address: Option<String>,
        server_ip: Option<String>,
    }
}

py_model! {
    DefenderRegistryValueMapping = schema::objects::platform::microsoft_defender::DefenderRegistryValueMapping, "DefenderRegistryValueMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        key: Option<String>,
        value_name: Option<String>,
    }
}

py_model! {
    DefenderMailMessageMapping = schema::objects::platform::microsoft_defender::DefenderMailMessageMapping, "DefenderMailMessageMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        network_message_id: Option<String>,
        recipient: Option<String>,
        sender: Option<String>,
        subject: Option<String>,
    }
}

py_model! {
    DefenderMailClusterMapping = schema::objects::platform::microsoft_defender::DefenderMailClusterMapping, "DefenderMailClusterMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: Option<String>,
        source: Option<String>,
    }
}

py_model! {
    DefenderCloudApplicationMapping = schema::objects::platform::microsoft_defender::DefenderCloudApplicationMapping, "DefenderCloudApplicationMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        app_id: Option<String>,
        name: Option<String>,
    }
}

py_model! {
    DefenderOAuthApplicationMapping = schema::objects::platform::microsoft_defender::DefenderOAuthApplicationMapping, "DefenderOAuthApplicationMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        oauth_app_id: Option<String>,
    }
}

py_model! {
    DefenderSecurityGroupMapping = schema::objects::platform::microsoft_defender::DefenderSecurityGroupMapping, "DefenderSecurityGroupMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        object_id: Option<String>,
        sid: Option<String>,
        distinguished_name: Option<String>,
    }
}

py_model! {
    DefenderAzureResourceMapping = schema::objects::platform::microsoft_defender::DefenderAzureResourceMapping, "DefenderAzureResourceMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        resource_id: Option<String>,
    }
}

py_model! {
    DefenderAmazonResourceMapping = schema::objects::platform::microsoft_defender::DefenderAmazonResourceMapping, "DefenderAmazonResourceMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        amazon_resource_id: Option<String>,
    }
}

py_model! {
    DefenderGoogleCloudResourceMapping = schema::objects::platform::microsoft_defender::DefenderGoogleCloudResourceMapping, "DefenderGoogleCloudResourceMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        full_resource_name: Option<String>,
    }
}

py_model! {
    DefenderDeviceTarget = schema::objects::platform::microsoft_defender::DefenderDeviceTarget, "DefenderDeviceTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        device_id: Option<String>,
    }
}

py_model! {
    DefenderIsolationTarget = schema::objects::platform::microsoft_defender::DefenderIsolationTarget, "DefenderIsolationTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        device_id: Option<String>,
        isolation_type: Option<schema::objects::platform::microsoft_defender::DefenderIsolationType>,
    }
}

py_model! {
    DefenderFileTarget = schema::objects::platform::microsoft_defender::DefenderFileTarget, "DefenderFileTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        sha1: Option<String>,
        sha256: Option<String>,
        device_groups: Option<Vec<String>>,
    }
}

py_model! {
    DefenderQuarantineTarget = schema::objects::platform::microsoft_defender::DefenderQuarantineTarget, "DefenderQuarantineTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        device_id: Option<String>,
        sha1: Option<String>,
    }
}

py_model! {
    DefenderAccountSidTarget = schema::objects::platform::microsoft_defender::DefenderAccountSidTarget, "DefenderAccountSidTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        account_sid: Option<String>,
    }
}

py_model! {
    DefenderAccountObjectTarget = schema::objects::platform::microsoft_defender::DefenderAccountObjectTarget, "DefenderAccountObjectTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        account_object_id: Option<String>,
    }
}

py_model! {
    DefenderEmailTarget = schema::objects::platform::microsoft_defender::DefenderEmailTarget, "DefenderEmailTarget";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        network_message_id: Option<String>,
        recipient: Option<String>,
    }
}

py_model! {
    DefenderSchedule = schema::objects::platform::microsoft_defender::DefenderSchedule, "DefenderSchedule";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        frequency: String,
        lookback: Option<String>,
    }
}

py_model! {
    DefenderAlert = schema::objects::platform::microsoft_defender::DefenderAlert, "DefenderAlert";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        title: Option<String>,
        description: Option<String>,
        severity: Option<String>,
        recommendation: Option<String>,
        techniques: Option<Vec<String>>,
        custom_details: Option<IndexMap<String,String>>,
        grouping: Option<schema::objects::platform::microsoft_defender::DefenderGrouping>,
    }
}

py_model! {
    DefenderEntities = schema::objects::platform::microsoft_defender::DefenderEntities, "DefenderEntities";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        hosts: Option<Vec<schema::objects::platform::microsoft_defender::DefenderHostMapping>>,
        accounts: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountMapping>>,
        mailboxes: Option<Vec<schema::objects::platform::microsoft_defender::DefenderMailboxMapping>>,
        files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderFileMapping>>,
        processes: Option<Vec<schema::objects::platform::microsoft_defender::DefenderProcessMapping>>,
        ips: Option<Vec<schema::objects::platform::microsoft_defender::DefenderIpMapping>>,
        urls: Option<Vec<schema::objects::platform::microsoft_defender::DefenderUrlMapping>>,
        dns: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDnsMapping>>,
        registry_values: Option<Vec<schema::objects::platform::microsoft_defender::DefenderRegistryValueMapping>>,
        mail_messages: Option<Vec<schema::objects::platform::microsoft_defender::DefenderMailMessageMapping>>,
        mail_clusters: Option<Vec<schema::objects::platform::microsoft_defender::DefenderMailClusterMapping>>,
        cloud_applications: Option<Vec<schema::objects::platform::microsoft_defender::DefenderCloudApplicationMapping>>,
        oauth_applications: Option<Vec<schema::objects::platform::microsoft_defender::DefenderOAuthApplicationMapping>>,
        security_groups: Option<Vec<schema::objects::platform::microsoft_defender::DefenderSecurityGroupMapping>>,
        azure_resources: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAzureResourceMapping>>,
        amazon_resources: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAmazonResourceMapping>>,
        google_cloud_resources: Option<Vec<schema::objects::platform::microsoft_defender::DefenderGoogleCloudResourceMapping>>,
    }
}

py_model! {
    DefenderActions = schema::objects::platform::microsoft_defender::DefenderActions, "DefenderActions";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        isolate_devices: Option<Vec<schema::objects::platform::microsoft_defender::DefenderIsolationTarget>>,
        collect_investigation_packages: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>>,
        run_antivirus_scans: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>>,
        initiate_investigations: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>>,
        restrict_app_executions: Option<Vec<schema::objects::platform::microsoft_defender::DefenderDeviceTarget>>,
        allow_files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderFileTarget>>,
        block_files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderFileTarget>>,
        stop_and_quarantine_files: Option<Vec<schema::objects::platform::microsoft_defender::DefenderQuarantineTarget>>,
        disable_users: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountSidTarget>>,
        force_user_password_resets: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountSidTarget>>,
        mark_users_as_compromised: Option<Vec<schema::objects::platform::microsoft_defender::DefenderAccountObjectTarget>>,
        soft_delete_emails: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>>,
        hard_delete_emails: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>>,
        move_emails_to_deleted_items: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>>,
        move_emails_to_inbox: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>>,
        move_emails_to_junk: Option<Vec<schema::objects::platform::microsoft_defender::DefenderEmailTarget>>,
    }
}

py_model! {
    DefenderScope = schema::objects::platform::microsoft_defender::DefenderScope, "DefenderScope";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        device_groups: Vec<String>,
    }
}

py_model! {
    DefenderIncident = schema::objects::platform::microsoft_defender::DefenderIncident, "DefenderIncident";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        exclude_from_correlation: bool,
    }
}

py_model! {
    DefenderExclusion = schema::objects::platform::microsoft_defender::DefenderExclusion, "DefenderExclusion";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: String,
        reason: String,
        tenant: Option<String>,
        r#let: Option<IndexMap<String,schema::objects::any::Any>>,
    }
}

py_model! {
    MicrosoftDefenderConfig = schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig, "MicrosoftDefenderConfig";
    identifier = <schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        query: String,
        schedule: schema::objects::platform::microsoft_defender::DefenderSchedule,
        alert: Option<schema::objects::platform::microsoft_defender::DefenderAlert>,
        entities: Option<schema::objects::platform::microsoft_defender::DefenderEntities>,
        actions: Option<schema::objects::platform::microsoft_defender::DefenderActions>,
        scope: Option<schema::objects::platform::microsoft_defender::DefenderScope>,
        incident: Option<schema::objects::platform::microsoft_defender::DefenderIncident>,
        exclusions: Option<Vec<schema::objects::platform::microsoft_defender::DefenderExclusion>>,
    }
}

py_model! {
    ElasticConfig = schema::objects::platform::elastic::ElasticConfig, "ElasticConfig";
    identifier = <schema::objects::platform::elastic::ElasticConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        r#type: schema::objects::platform::elastic::RuleType,
        query: Option<String>,
        language: Option<schema::objects::platform::elastic::QueryLanguage>,
        index: Option<Vec<String>>,
        data_view_id: Option<String>,
        filters: Option<Vec<schema::objects::platform::elastic::ElasticFilter>>,
        scheduling: Option<schema::objects::platform::elastic::ElasticScheduling>,
        severity: Option<schema::objects::platform::elastic::SeverityChoice>,
        risk: Option<schema::objects::platform::elastic::RiskChoice>,
        suppression: Option<schema::objects::platform::elastic::ElasticSuppression>,
        highlighted_fields: Option<Vec<String>>,
        threshold: Option<schema::objects::platform::elastic::ElasticThreshold>,
        new_terms: Option<schema::objects::platform::elastic::ElasticNewTerms>,
        eql: Option<schema::objects::platform::elastic::ElasticEql>,
        threat: Option<schema::objects::platform::elastic::ElasticThreatMatch>,
        machine_learning: Option<schema::objects::platform::elastic::ElasticMachineLearning>,
        integration: Option<Vec<schema::objects::platform::elastic::IntegrationChoice>>,
        required_fields: Option<Vec<schema::objects::platform::elastic::ElasticRequiredField>>,
        guide: Option<schema::objects::platform::elastic::ElasticGuide>,
        false_positives: Option<Vec<String>>,
        tags: Option<Vec<String>>,
        exceptions: Option<schema::objects::platform::elastic::ElasticExceptions>,
        building_block: bool,
        overrides: Option<schema::objects::platform::elastic::ElasticOverrides>,
        actions: Option<schema::objects::platform::elastic::ElasticActions>,
    }
}

py_model! {
    ElasticSuppression = schema::objects::platform::elastic::ElasticSuppression, "ElasticSuppression";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        group_by: Option<Vec<String>>,
        duration: Option<String>,
        missing_fields_strategy: schema::objects::platform::elastic::MissingFieldsStrategy,
    }
}

py_model! {
    ElasticCardinality = schema::objects::platform::elastic::ElasticCardinality, "ElasticCardinality";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        value: i64,
    }
}

py_model! {
    ElasticThreshold = schema::objects::platform::elastic::ElasticThreshold, "ElasticThreshold";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: Vec<String>,
        value: i64,
        cardinality: Option<schema::objects::platform::elastic::ElasticCardinality>,
    }
}

py_model! {
    ElasticRequiredField = schema::objects::platform::elastic::ElasticRequiredField, "ElasticRequiredField";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        r#type: schema::objects::platform::elastic::FieldType,
    }
}

py_model! {
    ElasticIntegration = schema::objects::platform::elastic::ElasticIntegration, "ElasticIntegration";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        package: String,
        integration: Option<String>,
        version: String,
    }
}

py_model! {
    ElasticSeverityMapping = schema::objects::platform::elastic::ElasticSeverityMapping, "ElasticSeverityMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        value: String,
        operator: schema::objects::platform::elastic::EqualsOperator,
        severity: schema::objects::platform::elastic::KibanaSeverity,
    }
}

py_model! {
    ElasticRiskScoreMapping = schema::objects::platform::elastic::ElasticRiskScoreMapping, "ElasticRiskScoreMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        operator: schema::objects::platform::elastic::EqualsOperator,
        value: String,
    }
}

py_model! {
    ElasticThreatEntry = schema::objects::platform::elastic::ElasticThreatEntry, "ElasticThreatEntry";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        value: String,
        r#type: schema::objects::platform::elastic::MappingType,
        negate: Option<bool>,
    }
}

py_model! {
    ElasticThreatGroup = schema::objects::platform::elastic::ElasticThreatGroup, "ElasticThreatGroup";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        entries: Vec<schema::objects::platform::elastic::ElasticThreatEntry>,
    }
}

py_model! {
    ElasticScheduling = schema::objects::platform::elastic::ElasticScheduling, "ElasticScheduling";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        interval: String,
        lookback: String,
        max_alerts: Option<i64>,
    }
}

py_model! {
    ElasticSeverity = schema::objects::platform::elastic::ElasticSeverity, "ElasticSeverity";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        default: String,
        mapping: Option<Vec<schema::objects::platform::elastic::ElasticSeverityMapping>>,
    }
}

py_model! {
    ElasticRisk = schema::objects::platform::elastic::ElasticRisk, "ElasticRisk";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        score: Option<i64>,
        mapping: Option<Vec<schema::objects::platform::elastic::ElasticRiskScoreMapping>>,
    }
}

py_model! {
    ElasticOverrides = schema::objects::platform::elastic::ElasticOverrides, "ElasticOverrides";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: Option<String>,
        timestamp: Option<String>,
        disable_fallback: Option<bool>,
    }
}

py_model! {
    ElasticGuide = schema::objects::platform::elastic::ElasticGuide, "ElasticGuide";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        investigation: Option<String>,
        setup: Option<String>,
    }
}

py_model! {
    ElasticExceptionList = schema::objects::platform::elastic::ElasticExceptionList, "ElasticExceptionList";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        id: String,
        list_id: String,
        namespace_type: schema::objects::platform::elastic::NamespaceType,
        r#type: schema::objects::platform::elastic::ExceptionListType,
    }
}

py_model! {
    ElasticExceptions = schema::objects::platform::elastic::ElasticExceptions, "ElasticExceptions";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        endpoint: bool,
        lists: Option<Vec<schema::objects::platform::elastic::ElasticExceptionList>>,
    }
}

py_model! {
    ElasticTimeline = schema::objects::platform::elastic::ElasticTimeline, "ElasticTimeline";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        id: Option<String>,
        title: Option<String>,
    }
}

py_model! {
    ElasticActions = schema::objects::platform::elastic::ElasticActions, "ElasticActions";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        notify: Option<Vec<IndexMap<String,schema::objects::any::Any>>>,
        respond: Option<Vec<IndexMap<String,schema::objects::any::Any>>>,
        timeline: Option<schema::objects::platform::elastic::ElasticTimeline>,
    }
}

py_model! {
    ElasticFilter = schema::objects::platform::elastic::ElasticFilter, "ElasticFilter";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: Option<String>,
        value: Option<String>,
        negate: bool,
        meta: Option<IndexMap<String,schema::objects::any::Any>>,
        query: Option<IndexMap<String,schema::objects::any::Any>>,
    }
}

py_model! {
    ElasticEql = schema::objects::platform::elastic::ElasticEql, "ElasticEql";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        timestamp_field: Option<String>,
        event_category_override: Option<String>,
        tiebreaker_field: Option<String>,
    }
}

py_model! {
    ElasticNewTerms = schema::objects::platform::elastic::ElasticNewTerms, "ElasticNewTerms";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        fields: Vec<String>,
        history_window_start: String,
    }
}

py_model! {
    ElasticThreatMatch = schema::objects::platform::elastic::ElasticThreatMatch, "ElasticThreatMatch";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        index: Vec<String>,
        query: String,
        language: Option<schema::objects::platform::elastic::QueryLanguage>,
        mapping: Vec<schema::objects::platform::elastic::ElasticThreatGroup>,
        filters: Option<Vec<IndexMap<String,schema::objects::any::Any>>>,
        indicator_path: Option<String>,
    }
}

py_model! {
    ElasticMachineLearning = schema::objects::platform::elastic::ElasticMachineLearning, "ElasticMachineLearning";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        job_id: schema::objects::platform::elastic::JobId,
        anomaly_threshold: i64,
    }
}

py_model! {
    HarfangLabSigmaLogSource = schema::objects::platform::harfanglab::HarfangLabSigmaLogSource, "HarfangLabSigmaLogSource";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        category: String,
        product: String,
    }
}

py_model! {
    HarfangLabSigmaSelection = schema::objects::platform::harfanglab::HarfangLabSigmaSelection, "HarfangLabSigmaSelection";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        field: String,
        value: schema::objects::platform::harfanglab::SelectionValue,
        modifiers: Option<Vec<String>>,
    }
}

py_model! {
    HarfangLabSigma = schema::objects::platform::harfanglab::HarfangLabSigma, "HarfangLabSigma";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        logsource: schema::objects::platform::harfanglab::HarfangLabSigmaLogSource,
        selections: Vec<schema::objects::platform::harfanglab::HarfangLabSigmaSelection>,
        condition: String,
        false_positives: Option<Vec<String>>,
    }
}

py_model! {
    HarfangLabYaraMeta = schema::objects::platform::harfanglab::HarfangLabYaraMeta, "HarfangLabYaraMeta";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        context: Vec<String>,
        os: String,
        arch: Option<Vec<String>>,
        score: Option<String>,
        classification: Option<String>,
    }
}

py_model! {
    HarfangLabYara = schema::objects::platform::harfanglab::HarfangLabYara, "HarfangLabYara";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        signature: Option<String>,
        meta: Option<schema::objects::platform::harfanglab::HarfangLabYaraMeta>,
        strings: Option<String>,
        condition: Option<String>,
        imports: Option<Vec<String>>,
    }
}

py_model! {
    HarfangLabConfig = schema::objects::platform::harfanglab::HarfangLabConfig, "HarfangLabConfig";
    identifier = <schema::objects::platform::harfanglab::HarfangLabConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        maturity: String,
        confidence: String,
        action: String,
        tags: Option<Vec<String>>,
        sigma: Option<schema::objects::platform::harfanglab::HarfangLabSigma>,
        yara: Option<schema::objects::platform::harfanglab::HarfangLabYara>,
    }
}

py_model! {
    SentinelTemplate = schema::objects::platform::sentinel::SentinelTemplate, "SentinelTemplate";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        uuid: String,
        version: String,
    }
}

py_model! {
    SentinelTrigger = schema::objects::platform::sentinel::SentinelTrigger, "SentinelTrigger";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        operator: String,
        threshold: i64,
    }
}

py_model! {
    SentinelScheduling = schema::objects::platform::sentinel::SentinelScheduling, "SentinelScheduling";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        nrt: Option<bool>,
        frequency: Option<String>,
        lookback: Option<String>,
    }
}

py_model! {
    SentinelCustomDetails = schema::objects::platform::sentinel::SentinelCustomDetails, "SentinelCustomDetails";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        key: String,
        column: String,
    }
}

py_model! {
    SentinelDynamicProperties = schema::objects::platform::sentinel::SentinelDynamicProperties, "SentinelDynamicProperties";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        property: String,
        column: String,
    }
}

py_model! {
    SentinelAlert = schema::objects::platform::sentinel::SentinelAlert, "SentinelAlert";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        title: Option<String>,
        description: Option<String>,
        severity: Option<String>,
        suppression: schema::objects::platform::sentinel::Suppression,
        create_incident: bool,
        tactics: Option<Vec<String>>,
        techniques: Option<Vec<schema::objects::platform::sentinel::SentinelTechnique>>,
        custom_details: Option<Vec<schema::objects::platform::sentinel::SentinelCustomDetails>>,
        dynamic_properties: Option<Vec<schema::objects::platform::sentinel::SentinelDynamicProperties>>,
    }
}

py_model! {
    SentinelAlertGrouping = schema::objects::platform::sentinel::SentinelAlertGrouping, "SentinelAlertGrouping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        enabled: bool,
        reopen_closed_incidents: Option<bool>,
        grouping_lookback: Option<String>,
        matching: Option<String>,
        group_by_entities: Option<Vec<String>>,
        group_by_alert_details: Option<Vec<String>>,
        group_by_custom_details: Option<Vec<String>>,
    }
}

py_model! {
    SentinelGrouping = schema::objects::platform::sentinel::SentinelGrouping, "SentinelGrouping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        event: String,
        alert: Option<schema::objects::platform::sentinel::SentinelAlertGrouping>,
    }
}

py_model! {
    SentinelMappingEntry = schema::objects::platform::sentinel::SentinelMappingEntry, "SentinelMappingEntry";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        identifier: String,
        column: String,
    }
}

py_model! {
    SentinelEntityMapping = schema::objects::platform::sentinel::SentinelEntityMapping, "SentinelEntityMapping";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        entity: String,
        mappings: Vec<schema::objects::platform::sentinel::SentinelMappingEntry>,
    }
}

py_model! {
    SentinelExclusion = schema::objects::platform::sentinel::SentinelExclusion, "SentinelExclusion";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: String,
        reason: String,
        tenant: Option<String>,
        r#let: Option<IndexMap<String,schema::objects::any::Any>>,
    }
}

py_model! {
    SentinelConfig = schema::objects::platform::sentinel::SentinelConfig, "SentinelConfig";
    identifier = <schema::objects::platform::sentinel::SentinelConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        query: String,
        scheduling: schema::objects::platform::sentinel::SentinelScheduling,
        alert: schema::objects::platform::sentinel::SentinelAlert,
        exclusions: Option<Vec<schema::objects::platform::sentinel::SentinelExclusion>>,
        template: Option<schema::objects::platform::sentinel::SentinelTemplate>,
        trigger: Option<schema::objects::platform::sentinel::SentinelTrigger>,
        grouping: Option<schema::objects::platform::sentinel::SentinelGrouping>,
        entities: Option<Vec<schema::objects::platform::sentinel::SentinelEntityMapping>>,
    }
}

py_model! {
    SentinelOneDetails = schema::objects::platform::sentinel_one::SentinelOneDetails, "SentinelOneDetails";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: Option<String>,
        description: Option<String>,
        severity: Option<String>,
        expiration: Option<String>,
    }
}

py_model! {
    SentinelOneSingleEvent = schema::objects::platform::sentinel_one::SentinelOneSingleEvent, "SentinelOneSingleEvent";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: String,
    }
}

py_model! {
    SentinelOneSubQuery = schema::objects::platform::sentinel_one::SentinelOneSubQuery, "SentinelOneSubQuery";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: String,
        matches_required: i64,
    }
}

py_model! {
    SentinelOneCorrelation = schema::objects::platform::sentinel_one::SentinelOneCorrelation, "SentinelOneCorrelation";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        entity: String,
        match_in_order: bool,
        time_window: String,
        sub_queries: Vec<schema::objects::platform::sentinel_one::SentinelOneSubQuery>,
    }
}

py_model! {
    SentinelOneCondition = schema::objects::platform::sentinel_one::SentinelOneCondition, "SentinelOneCondition";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        r#type: schema::objects::platform::sentinel_one::ConditionType,
        single_event: Option<schema::objects::platform::sentinel_one::SentinelOneSingleEvent>,
        correlation: Option<schema::objects::platform::sentinel_one::SentinelOneCorrelation>,
        cool_off: Option<String>,
    }
}

py_model! {
    SentinelOneResponse = schema::objects::platform::sentinel_one::SentinelOneResponse, "SentinelOneResponse";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        treat_as_threat: schema::objects::platform::sentinel_one::TreatAsThreat,
        network_quarantine: bool,
    }
}

py_model! {
    SentinelOneConfig = schema::objects::platform::sentinel_one::SentinelOneConfig, "SentinelOneConfig";
    identifier = <schema::objects::platform::sentinel_one::SentinelOneConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        condition: schema::objects::platform::sentinel_one::SentinelOneCondition,
        response: Option<schema::objects::platform::sentinel_one::SentinelOneResponse>,
        details: Option<schema::objects::platform::sentinel_one::SentinelOneDetails>,
    }
}

py_model! {
    SplunkRiskObject = schema::objects::platform::splunk::SplunkRiskObject, "SplunkRiskObject";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        r#type: String,
        score: i64,
    }
}

py_model! {
    SplunkThreatObject = schema::objects::platform::splunk::SplunkThreatObject, "SplunkThreatObject";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        field: String,
        r#type: String,
    }
}

py_model! {
    SplunkConfig = schema::objects::platform::splunk::SplunkConfig, "SplunkConfig";
    identifier = <schema::objects::platform::splunk::SplunkConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        query: String,
        scheduling: Option<schema::objects::platform::splunk::SplunkScheduling>,
        trigger: Option<schema::objects::platform::splunk::SplunkTrigger>,
        actions: Option<schema::objects::platform::splunk::SplunkActions>,
        correlation_search: Option<bool>,
        advanced: Option<IndexMap<String,Option<schema::objects::platform::splunk::SavedSearchValue>>>,
    }
}

py_model! {
    SplunkSchedule = schema::objects::platform::splunk::SplunkSchedule, "SplunkSchedule";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        frequency: Option<String>,
        cron: Option<String>,
        custom_time: Option<String>,
    }
}

py_model! {
    SplunkTimerange = schema::objects::platform::splunk::SplunkTimerange, "SplunkTimerange";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        lookback: Option<String>,
        earliest: Option<String>,
        latest: Option<String>,
    }
}

py_model! {
    SplunkScheduling = schema::objects::platform::splunk::SplunkScheduling, "SplunkScheduling";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        r#type: Option<String>,
        expires: Option<String>,
        schedule: Option<schema::objects::platform::splunk::SplunkSchedule>,
        timerange: Option<schema::objects::platform::splunk::SplunkTimerange>,
    }
}

py_model! {
    SplunkThrottling = schema::objects::platform::splunk::SplunkThrottling, "SplunkThrottling";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        fields: Option<Vec<String>>,
        duration: Option<String>,
        group_name: Option<String>,
    }
}

py_model! {
    SplunkTrigger = schema::objects::platform::splunk::SplunkTrigger, "SplunkTrigger";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        condition: Option<String>,
        comparator: Option<String>,
        threshold: Option<i64>,
        severity: Option<i64>,
        custom_condition: Option<String>,
        r#type: Option<String>,
        throttling: Option<schema::objects::platform::splunk::SplunkThrottling>,
    }
}

py_model! {
    SplunkNotableEvent = schema::objects::platform::splunk::SplunkNotableEvent, "SplunkNotableEvent";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        title: Option<String>,
        description: Option<String>,
    }
}

py_model! {
    SplunkNotableDrilldown = schema::objects::platform::splunk::SplunkNotableDrilldown, "SplunkNotableDrilldown";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: Option<String>,
        search: Option<String>,
    }
}

py_model! {
    SplunkNotable = schema::objects::platform::splunk::SplunkNotable, "SplunkNotable";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        event: Option<schema::objects::platform::splunk::SplunkNotableEvent>,
        drilldown: Option<schema::objects::platform::splunk::SplunkNotableDrilldown>,
        security_domain: Option<String>,
    }
}

py_model! {
    SplunkRisk = schema::objects::platform::splunk::SplunkRisk, "SplunkRisk";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        message: Option<String>,
        risk_objects: Option<Vec<schema::objects::platform::splunk::SplunkRiskObject>>,
        threat_objects: Option<Vec<schema::objects::platform::splunk::SplunkThreatObject>>,
    }
}

py_model! {
    SplunkEmailInclude = schema::objects::platform::splunk::SplunkEmailInclude, "SplunkEmailInclude";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        results_link: Option<bool>,
        search_string: Option<bool>,
        trigger_condition: Option<bool>,
        trigger_time: Option<bool>,
    }
}

py_model! {
    SplunkEmail = schema::objects::platform::splunk::SplunkEmail, "SplunkEmail";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        to: Option<String>,
        cc: Option<String>,
        bcc: Option<String>,
        priority: Option<String>,
        subject: Option<String>,
        message: Option<String>,
        content_type: Option<String>,
        send_csv: Option<bool>,
        send_pdf: Option<bool>,
        inline_results: Option<bool>,
        include: Option<schema::objects::platform::splunk::SplunkEmailInclude>,
    }
}

py_model! {
    SplunkActions = schema::objects::platform::splunk::SplunkActions, "SplunkActions";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        notable: Option<schema::objects::platform::splunk::SplunkNotable>,
        risk: Option<schema::objects::platform::splunk::SplunkRisk>,
        email: Option<schema::objects::platform::splunk::SplunkEmail>,
    }
}

py_model! {
    SysdigException = schema::objects::platform::sysdig::SysdigException, "SysdigException";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        fields: schema::objects::platform::sysdig::OneOrMany,
        comps: Option<schema::objects::platform::sysdig::OneOrMany>,
        values: Option<Vec<schema::objects::any::Any>>,
    }
}

py_model! {
    SysdigMacro = schema::objects::platform::sysdig::SysdigMacro, "SysdigMacro";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        condition: String,
    }
}

py_model! {
    SysdigList = schema::objects::platform::sysdig::SysdigList, "SysdigList";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        name: String,
        items: Vec<schema::objects::platform::sysdig::ListItem>,
    }
}

py_model! {
    SysdigConfig = schema::objects::platform::sysdig::SysdigConfig, "SysdigConfig";
    identifier = <schema::objects::platform::sysdig::SysdigConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        condition: Option<String>,
        append_to_rule: Option<String>,
        source: Option<String>,
        output: Option<String>,
        priority: Option<String>,
        tags: Option<Vec<String>>,
        exceptions: Option<Vec<schema::objects::platform::sysdig::SysdigException>>,
        macros: Option<Vec<schema::objects::platform::sysdig::SysdigMacro>>,
        lists: Option<Vec<schema::objects::platform::sysdig::SysdigList>>,
        policies: Option<Vec<String>>,
        minimum_engine_version: Option<i64>,
    }
}

py_model! {
    GraylogSchedule = schema::objects::platform::graylog::GraylogSchedule, "GraylogSchedule";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        every: Option<String>,
        window: Option<String>,
        cron: Option<String>,
        timezone: Option<String>,
    }
}

py_model! {
    GraylogAggregation = schema::objects::platform::graylog::GraylogAggregation, "GraylogAggregation";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        group_by: Option<schema::objects::platform::graylog::StringOrList>,
        condition: String,
    }
}

py_model! {
    GraylogEventTemplate = schema::objects::platform::graylog::GraylogEventTemplate, "GraylogEventTemplate";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        template: String,
    }
}

py_model! {
    GraylogLookupTable = schema::objects::platform::graylog::GraylogLookupTable, "GraylogLookupTable";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        table: String,
        key_field: String,
    }
}

py_model! {
    GraylogEventLookup = schema::objects::platform::graylog::GraylogEventLookup, "GraylogEventLookup";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        lookup: schema::objects::platform::graylog::GraylogLookupTable,
    }
}

py_model! {
    GraylogConfig = schema::objects::platform::graylog::GraylogConfig, "GraylogConfig";
    identifier = <schema::objects::platform::graylog::GraylogConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        query: String,
        priority: Option<String>,
        alert: bool,
        tags: Option<schema::objects::platform::graylog::StringOrList>,
        streams: Option<schema::objects::platform::graylog::StringOrList>,
        stream_categories: Option<schema::objects::platform::graylog::StringOrList>,
        schedule: Option<schema::objects::platform::graylog::GraylogSchedule>,
        event_limit: Option<i64>,
        aggregation: Option<schema::objects::platform::graylog::GraylogAggregation>,
        event_fields: Option<IndexMap<String,schema::objects::platform::graylog::GraylogEventField>>,
        event_key: Option<schema::objects::platform::graylog::StringOrList>,
        notifications: Option<schema::objects::platform::graylog::StringOrList>,
        grace_period: Option<String>,
        backlog: Option<i64>,
        summary: Option<String>,
        remediation: Option<String>,
    }
}

py_model! {
    ExabeamThreshold = schema::objects::platform::exabeam::ExabeamThreshold, "ExabeamThreshold";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        function: schema::objects::platform::exabeam::ExabeamFunction,
        field: Option<String>,
        operator: schema::objects::platform::exabeam::ExabeamOperator,
        value: Option<schema::objects::platform::exabeam::ExabeamValue>,
        within: String,
    }
}

py_model! {
    ExabeamSequence = schema::objects::platform::exabeam::ExabeamSequence, "ExabeamSequence";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: String,
        name: Option<String>,
        threshold: Option<schema::objects::platform::exabeam::ExabeamThreshold>,
        group_by: Option<Vec<String>>,
    }
}

py_model! {
    ExabeamCorrelation = schema::objects::platform::exabeam::ExabeamCorrelation, "ExabeamCorrelation";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        within: String,
        group_by: Option<Vec<String>>,
    }
}

py_model! {
    ExabeamSuppression = schema::objects::platform::exabeam::ExabeamSuppression, "ExabeamSuppression";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        for_: String,
        group_by: Option<Vec<String>>,
    }
}

py_model! {
    ExabeamEmail = schema::objects::platform::exabeam::ExabeamEmail, "ExabeamEmail";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        recipients: Vec<String>,
        subject: Option<String>,
        attach_csv: Option<bool>,
    }
}

py_model! {
    ExabeamRecurrence = schema::objects::platform::exabeam::ExabeamRecurrence, "ExabeamRecurrence";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        every: schema::objects::platform::exabeam::ExabeamEvery,
        from_: String,
        to: String,
        days: Option<schema::objects::platform::exabeam::ExabeamDays>,
        last_day: Option<bool>,
        first: Option<String>,
        last: Option<String>,
    }
}

py_model! {
    ExabeamConfig = schema::objects::platform::exabeam::ExabeamConfig, "ExabeamConfig";
    identifier = <schema::objects::platform::exabeam::ExabeamConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        sequences: Vec<schema::objects::platform::exabeam::ExabeamSequence>,
        correlation: Option<schema::objects::platform::exabeam::ExabeamCorrelation>,
        severity: Option<schema::objects::platform::exabeam::ExabeamSeverity>,
        outcome: Option<schema::objects::platform::exabeam::ExabeamOutcome>,
        email: Option<schema::objects::platform::exabeam::ExabeamEmail>,
        suppression: Option<schema::objects::platform::exabeam::ExabeamSuppression>,
        delay: Option<String>,
        schedule: Option<Vec<schema::objects::platform::exabeam::ExabeamRecurrence>>,
        test_mode: Option<bool>,
    }
}

py_model! {
    GoogleSecopsMatch = schema::objects::platform::google_secops::GoogleSecopsMatch, "GoogleSecopsMatch";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        group_by: Vec<String>,
        window: String,
        r#type: Option<schema::objects::platform::google_secops::MatchType>,
        pivot: Option<String>,
        direction: Option<schema::objects::platform::google_secops::MatchDirection>,
    }
}

py_model! {
    GoogleSecopsOptions = schema::objects::platform::google_secops::GoogleSecopsOptions, "GoogleSecopsOptions";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        allow_zero_values: Option<bool>,
        suppression_window: Option<String>,
    }
}

py_model! {
    GoogleSecopsSchedule = schema::objects::platform::google_secops::GoogleSecopsSchedule, "GoogleSecopsSchedule";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        ensure_enrichment_completeness: Option<bool>,
        late_arriving_data_adjustment: Option<String>,
    }
}

py_model! {
    GoogleSecopsConfig = schema::objects::platform::google_secops::GoogleSecopsConfig, "GoogleSecopsConfig";
    identifier = <schema::objects::platform::google_secops::GoogleSecopsConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        setup: Option<String>,
        events: String,
        r#match: Option<schema::objects::platform::google_secops::GoogleSecopsMatch>,
        outcome: Option<String>,
        condition: String,
        options: Option<schema::objects::platform::google_secops::GoogleSecopsOptions>,
        export: Option<String>,
        severity: Option<schema::objects::platform::google_secops::Severity>,
        priority: Option<schema::objects::platform::google_secops::Severity>,
        alerting: Option<bool>,
        run_frequency: Option<schema::objects::platform::google_secops::RunFrequency>,
        schedule: Option<schema::objects::platform::google_secops::GoogleSecopsSchedule>,
        meta: Option<IndexMap<String,String>>,
    }
}

py_model! {
    DatadogQuery = schema::objects::platform::datadog::DatadogQuery, "DatadogQuery";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        query: String,
        name: Option<String>,
        from_: Option<schema::objects::platform::datadog::DatadogSource>,
        group_by: Option<Vec<String>>,
        keep_missing_groups: Option<bool>,
        count_distinct: Option<String>,
        sum: Option<String>,
        max: Option<String>,
        new_value: Option<Vec<String>>,
    }
}

py_model! {
    DatadogDetection = schema::objects::platform::datadog::DatadogDetection, "DatadogDetection";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        method: Option<schema::objects::platform::datadog::DatadogMethod>,
        window: Option<String>,
        learning: Option<String>,
        forget_after: Option<String>,
        bucket: Option<String>,
        tolerance: Option<i64>,
        detect_ip_transitions: Option<bool>,
    }
}

py_model! {
    DatadogCase = schema::objects::platform::datadog::DatadogCase, "DatadogCase";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        condition: Option<String>,
        name: Option<String>,
        severity: Option<schema::objects::platform::datadog::DatadogSeverity>,
        notify: Option<Vec<String>>,
    }
}

py_model! {
    DatadogSignal = schema::objects::platform::datadog::DatadogSignal, "DatadogSignal";
    identifier = ;
    schema_alias = ;
    rule = false;
    fields {
        group_by: Option<Vec<String>>,
        keep_alive: Option<String>,
        max_duration: Option<String>,
        downgrade_non_production: Option<bool>,
        group_in_notification_title: Option<bool>,
    }
}

py_model! {
    DatadogConfig = schema::objects::platform::datadog::DatadogConfig, "DatadogConfig";
    identifier = <schema::objects::platform::datadog::DatadogConfig as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;
    schema_alias = platform_schema: Option<String>;
    rule = false;
    fields {
        enabled: bool,
        name: String,
        platform_schema: Option<String>,
        status: String,
        flags: Option<Vec<String>>,
        tenants: Option<Vec<String>>,
        contributors: Option<Vec<String>>,
        queries: Vec<schema::objects::platform::datadog::DatadogQuery>,
        detection: Option<schema::objects::platform::datadog::DatadogDetection>,
        cases: Vec<schema::objects::platform::datadog::DatadogCase>,
        signal: Option<schema::objects::platform::datadog::DatadogSignal>,
        message: Option<String>,
        tags: Option<Vec<String>>,
    }
}

/// `opentide._native.models`: every class, under its Pydantic name, and
/// [`ValidationError`](super::ValidationError). `_native` exports it as a submodule.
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
    use super::DatadogCase;
    #[pymodule_export]
    use super::DatadogConfig;
    #[pymodule_export]
    use super::DatadogDetection;
    #[pymodule_export]
    use super::DatadogQuery;
    #[pymodule_export]
    use super::DatadogSignal;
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
    use super::DefenderExclusion;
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
    use super::ObjectiveComposition;
    #[pymodule_export]
    use super::ObjectiveV1_0;
    #[pymodule_export]
    use super::Organisation;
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
    use super::SentinelExclusion;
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

    /// The error `model_validate` raises: a `ValueError` whose instances
    /// have `errors()` (each error's `type`, `loc`, `msg`, and `input` and
    /// `ctx` when it records them), `error_count()` and `title`.
    #[pymodule_export]
    #[allow(non_upper_case_globals)]
    const ValidationError: crate::models::ValidationErrorClass = crate::models::ValidationErrorClass;
}

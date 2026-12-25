//! The wrapper classes of `bindings/python` (`models/generated.rs`), written
//! from the model crate's derive (ADR 0018): for each model its class name,
//! its fields (attribute and serialised name, in declaration order) and each
//! field's Rust type, `Model::CLASS`, `Model::FIELDS` and `Model::FIELD_TYPES`.
//!
//! The binding's `py_model!` macro writes the class from one row of the file
//! (the methods are written once, in the binding); a field's type is lifted
//! to its Python-facing one by the binding's `Lift`. This module lists the
//! types the binding wraps (`models()`), the types that are values and not
//! classes (`leaves()`: the literal enums and the unions, each with the
//! stub's type for it) and resolves each field type's names to paths.
//! `cargo xtask codegen --check` holds the file current; a type a model uses
//! and neither list names fails the generation with the model and field.

use std::any::type_name;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context, Result, bail};
use opentide_schema::from_node::Model;

/// Where the file is written, relative to the repository.
pub const OUTPUT: &str = "bindings/python/src/models/generated.rs";

/// How a model gets `__schema_identifier__`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Identifier {
    /// None.
    No,
    /// An inherent `SCHEMA_IDENTIFIER` (a revision of an object family).
    Inherent,
    /// `PlatformBlock::SCHEMA_IDENTIFIER`.
    Platform,
}

/// One model: its type's path and what the derive says of it.
struct Described {
    path: String,
    class: &'static str,
    fields: &'static [(&'static str, &'static str)],
    types: &'static [&'static str],
    doc: &'static str,
    field_docs: &'static [&'static str],
    identifier: Identifier,
    rule: bool,
}

fn row<T: Model>(identifier: Identifier, rule: bool) -> Described {
    Described {
        path: type_name::<T>().to_owned(),
        class: T::CLASS,
        fields: T::FIELDS,
        types: T::FIELD_TYPES,
        doc: T::DOC,
        field_docs: T::FIELD_DOCS,
        identifier,
        rule,
    }
}

/// A type that is a value, not a class: its path and the stub's type for it
/// (`None` for the ones the binding converts by hand, `lift.rs`).
struct Leaf {
    path: String,
    hint: Option<&'static str>,
}

fn leaf<T>(hint: Option<&'static str>) -> Leaf {
    Leaf {
        path: type_name::<T>().to_owned(),
        hint,
    }
}

/// Rows of [`models`]: each type with the flags that set its identifier and
/// whether it is a rule.
macro_rules! models {
    ($($ty:path $([$($flag:ident),+])?),+ $(,)?) => {
        vec![$(
            {
                #[allow(unused_mut, unused_assignments, reason = "a row's flags overwrite the defaults")]
                let (mut identifier, mut rule) = (Identifier::No, false);
                $($(models!(@flag identifier rule $flag);)+)?
                row::<$ty>(identifier, rule)
            }
        ),+]
    };
    (@flag $identifier:ident $rule:ident Inherent) => { $identifier = Identifier::Inherent; };
    (@flag $identifier:ident $rule:ident Platform) => { $identifier = Identifier::Platform; };
    (@flag $identifier:ident $rule:ident Rule) => { $rule = true; };
}

/// Every model the binding wraps, as a class of `opentide._native.models`.
fn models() -> Vec<Described> {
    let mut all = Vec::new();
    all.extend(models_objects_and_first_platforms());
    all.extend(models_microsoft_defender());
    all.extend(models_elastic_to_sentinel_one());
    all.extend(models_remaining_platforms());
    all
}

/// The objects' models and the Bitdefender, Carbon Black and CrowdStrike platform models.
fn models_objects_and_first_platforms() -> Vec<Described> {
    models![
    opentide_schema::objects::metadata::Organisation,
    opentide_schema::objects::metadata::ObjectMetadata,
    opentide_schema::objects::metadata::RuleMetadata,
    opentide_schema::objects::metadata::ObjectReferences,
    opentide_schema::objects::objective::SignalData,
    opentide_schema::objects::objective::ExternalDetector,
    opentide_schema::objects::objective::DetectionExample,
    opentide_schema::objects::objective::DetectionSignal,
    opentide_schema::objects::objective::ObjectiveComposition,
    opentide_schema::objects::objective::SignalBinding,
    opentide_schema::objects::objective::ObjectiveBody,
    opentide_schema::objects::objective::ObjectiveBodyV1_1,
    opentide_schema::objects::objective::ObjectiveV1_0 [Inherent],
    opentide_schema::objects::objective::ObjectiveV1_1 [Inherent],
    opentide_schema::objects::response::ResponseSearch,
    opentide_schema::objects::response::ResponseProcedure,
    opentide_schema::objects::response::RuleResponse,
    opentide_schema::objects::rule::RuleConfigurations,
    opentide_schema::objects::rule::RuleV1_0 [Inherent, Rule],
    opentide_schema::objects::rule::RuleV1_1 [Inherent, Rule],
    opentide_schema::objects::threat::ThreatActor,
    opentide_schema::objects::threat::ThreatBody,
    opentide_schema::objects::threat::ThreatVectorV1_0 [Inherent],
    opentide_schema::objects::threat::ThreatVectorV1_1 [Inherent],
    opentide_schema::objects::platform::bitdefender::BitdefenderCriterion,
    opentide_schema::objects::platform::bitdefender::BitdefenderDetection,
    opentide_schema::objects::platform::bitdefender::BitdefenderYara,
    opentide_schema::objects::platform::bitdefender::BitdefenderTargets,
    opentide_schema::objects::platform::bitdefender::BitdefenderProcessScope,
    opentide_schema::objects::platform::bitdefender::BitdefenderActions,
    opentide_schema::objects::platform::bitdefender::BitdefenderConfig [Platform],
    opentide_schema::objects::platform::carbon_black::CarbonBlackConfig [Platform],
    opentide_schema::objects::platform::crowdstrike::CrowdstrikeDetails,
    opentide_schema::objects::platform::crowdstrike::CrowdstrikeSchedule,
    opentide_schema::objects::platform::crowdstrike::CrowdstrikeConfig [Platform],
    ]
}

/// The Microsoft Defender platform models.
fn models_microsoft_defender() -> Vec<Described> {
    models![
        opentide_schema::objects::platform::microsoft_defender::DefenderHostMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderAccountMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderMailboxMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderFileMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderProcessMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderIpMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderUrlMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderDnsMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderRegistryValueMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderMailMessageMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderMailClusterMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderCloudApplicationMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderOAuthApplicationMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderSecurityGroupMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderAzureResourceMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderAmazonResourceMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderGoogleCloudResourceMapping,
        opentide_schema::objects::platform::microsoft_defender::DefenderDeviceTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderIsolationTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderFileTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderQuarantineTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderAccountSidTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderAccountObjectTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderEmailTarget,
        opentide_schema::objects::platform::microsoft_defender::DefenderSchedule,
        opentide_schema::objects::platform::microsoft_defender::DefenderAlert,
        opentide_schema::objects::platform::microsoft_defender::DefenderEntities,
        opentide_schema::objects::platform::microsoft_defender::DefenderActions,
        opentide_schema::objects::platform::microsoft_defender::DefenderScope,
        opentide_schema::objects::platform::microsoft_defender::DefenderIncident,
        opentide_schema::objects::platform::exclusion::Exclusion,
        opentide_schema::objects::platform::microsoft_defender::MicrosoftDefenderConfig[Platform],
    ]
}

/// The Elastic, HarfangLab, Sentinel and SentinelOne platform models.
fn models_elastic_to_sentinel_one() -> Vec<Described> {
    models![
        opentide_schema::objects::platform::elastic::ElasticConfig[Platform],
        opentide_schema::objects::platform::elastic::ElasticSuppression,
        opentide_schema::objects::platform::elastic::ElasticCardinality,
        opentide_schema::objects::platform::elastic::ElasticThreshold,
        opentide_schema::objects::platform::elastic::ElasticRequiredField,
        opentide_schema::objects::platform::elastic::ElasticIntegration,
        opentide_schema::objects::platform::elastic::ElasticSeverityMapping,
        opentide_schema::objects::platform::elastic::ElasticRiskScoreMapping,
        opentide_schema::objects::platform::elastic::ElasticThreatEntry,
        opentide_schema::objects::platform::elastic::ElasticThreatGroup,
        opentide_schema::objects::platform::elastic::ElasticScheduling,
        opentide_schema::objects::platform::elastic::ElasticSeverity,
        opentide_schema::objects::platform::elastic::ElasticRisk,
        opentide_schema::objects::platform::elastic::ElasticOverrides,
        opentide_schema::objects::platform::elastic::ElasticGuide,
        opentide_schema::objects::platform::elastic::ElasticExceptionList,
        opentide_schema::objects::platform::elastic::ElasticExceptions,
        opentide_schema::objects::platform::elastic::ElasticTimeline,
        opentide_schema::objects::platform::elastic::ElasticActions,
        opentide_schema::objects::platform::elastic::ElasticFilter,
        opentide_schema::objects::platform::elastic::ElasticEql,
        opentide_schema::objects::platform::elastic::ElasticNewTerms,
        opentide_schema::objects::platform::elastic::ElasticThreatMatch,
        opentide_schema::objects::platform::elastic::ElasticMachineLearning,
        opentide_schema::objects::platform::harfanglab::HarfangLabSigmaLogSource,
        opentide_schema::objects::platform::harfanglab::HarfangLabSigmaSelection,
        opentide_schema::objects::platform::harfanglab::HarfangLabSigma,
        opentide_schema::objects::platform::harfanglab::HarfangLabYaraMeta,
        opentide_schema::objects::platform::harfanglab::HarfangLabYara,
        opentide_schema::objects::platform::harfanglab::HarfangLabConfig[Platform],
        opentide_schema::objects::platform::sentinel::SentinelTemplate,
        opentide_schema::objects::platform::sentinel::SentinelTrigger,
        opentide_schema::objects::platform::sentinel::SentinelScheduling,
        opentide_schema::objects::platform::sentinel::SentinelCustomDetails,
        opentide_schema::objects::platform::sentinel::SentinelDynamicProperties,
        opentide_schema::objects::platform::sentinel::SentinelAlert,
        opentide_schema::objects::platform::sentinel::SentinelAlertGrouping,
        opentide_schema::objects::platform::sentinel::SentinelGrouping,
        opentide_schema::objects::platform::sentinel::SentinelMappingEntry,
        opentide_schema::objects::platform::sentinel::SentinelEntityMapping,
        opentide_schema::objects::platform::sentinel::SentinelConfig[Platform],
        opentide_schema::objects::platform::sentinel_one::SentinelOneDetails,
        opentide_schema::objects::platform::sentinel_one::SentinelOneSingleEvent,
        opentide_schema::objects::platform::sentinel_one::SentinelOneSubQuery,
        opentide_schema::objects::platform::sentinel_one::SentinelOneCorrelation,
        opentide_schema::objects::platform::sentinel_one::SentinelOneCondition,
        opentide_schema::objects::platform::sentinel_one::SentinelOneResponse,
        opentide_schema::objects::platform::sentinel_one::SentinelOneConfig[Platform],
    ]
}

/// The remaining platform models.
fn models_remaining_platforms() -> Vec<Described> {
    models![
        opentide_schema::objects::platform::splunk::SplunkRiskObject,
        opentide_schema::objects::platform::splunk::SplunkThreatObject,
        opentide_schema::objects::platform::splunk::SplunkConfig[Platform],
        opentide_schema::objects::platform::splunk::SplunkSchedule,
        opentide_schema::objects::platform::splunk::SplunkTimerange,
        opentide_schema::objects::platform::splunk::SplunkScheduling,
        opentide_schema::objects::platform::splunk::SplunkThrottling,
        opentide_schema::objects::platform::splunk::SplunkTrigger,
        opentide_schema::objects::platform::splunk::SplunkNotableEvent,
        opentide_schema::objects::platform::splunk::SplunkNotableDrilldown,
        opentide_schema::objects::platform::splunk::SplunkNotable,
        opentide_schema::objects::platform::splunk::SplunkRisk,
        opentide_schema::objects::platform::splunk::SplunkEmailInclude,
        opentide_schema::objects::platform::splunk::SplunkEmail,
        opentide_schema::objects::platform::splunk::SplunkActions,
        opentide_schema::objects::platform::sysdig::SysdigException,
        opentide_schema::objects::platform::sysdig::SysdigMacro,
        opentide_schema::objects::platform::sysdig::SysdigList,
        opentide_schema::objects::platform::sysdig::SysdigConfig[Platform],
        opentide_schema::objects::platform::graylog::GraylogSchedule,
        opentide_schema::objects::platform::graylog::GraylogAggregation,
        opentide_schema::objects::platform::graylog::GraylogEventTemplate,
        opentide_schema::objects::platform::graylog::GraylogLookupTable,
        opentide_schema::objects::platform::graylog::GraylogEventLookup,
        opentide_schema::objects::platform::graylog::GraylogConfig[Platform],
        opentide_schema::objects::platform::exabeam::ExabeamThreshold,
        opentide_schema::objects::platform::exabeam::ExabeamSequence,
        opentide_schema::objects::platform::exabeam::ExabeamCorrelation,
        opentide_schema::objects::platform::exabeam::ExabeamSuppression,
        opentide_schema::objects::platform::exabeam::ExabeamEmail,
        opentide_schema::objects::platform::exabeam::ExabeamRecurrence,
        opentide_schema::objects::platform::exabeam::ExabeamConfig[Platform],
        opentide_schema::objects::platform::google_secops::GoogleSecopsMatch,
        opentide_schema::objects::platform::google_secops::GoogleSecopsOptions,
        opentide_schema::objects::platform::google_secops::GoogleSecopsSchedule,
        opentide_schema::objects::platform::google_secops::GoogleSecopsConfig[Platform],
        opentide_schema::objects::platform::datadog::DatadogQuery,
        opentide_schema::objects::platform::datadog::DatadogStep,
        opentide_schema::objects::platform::datadog::DatadogDetection,
        opentide_schema::objects::platform::datadog::DatadogCase,
        opentide_schema::objects::platform::datadog::DatadogSignal,
        opentide_schema::objects::platform::datadog::DatadogSchedule,
        opentide_schema::objects::platform::datadog::DatadogCalculatedField,
        opentide_schema::objects::platform::datadog::DatadogConfig[Platform],
        opentide_schema::objects::platform::rapid7::Rapid7Threshold,
        opentide_schema::objects::platform::rapid7::Rapid7Config[Platform],
    ]
}

/// The types the models' fields hold that are not classes.
fn leaves() -> Vec<Leaf> {
    macro_rules! leaves {
        ($($ty:path => $hint:expr),+ $(,)?) => { vec![$(leaf::<$ty>($hint)),+] };
    }
    leaves![
    opentide_schema::objects::platform::rapid7::Rapid7Action => Some("hint::STR"),
    opentide_schema::objects::platform::rapid7::Rapid7Priority => Some("hint::STR"),
    opentide_schema::objects::platform::datadog::DatadogMethod => Some("hint::STR"),
    opentide_schema::objects::platform::datadog::DatadogSeverity => Some("hint::STR"),
    opentide_schema::objects::platform::datadog::DatadogSource => Some("hint::STR"),
    opentide_schema::objects::platform::google_secops::MatchType => Some("hint::STR"),
    opentide_schema::objects::platform::google_secops::MatchDirection => Some("hint::STR"),
    opentide_schema::objects::platform::google_secops::Severity => Some("hint::STR"),
    opentide_schema::objects::platform::google_secops::RunFrequency => Some("hint::STR"),
    opentide_schema::objects::platform::sentinel_one::ConditionType => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::MissingFieldsStrategy => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::FieldType => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::EqualsOperator => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::KibanaSeverity => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::MappingType => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::NamespaceType => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::ExceptionListType => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::QueryLanguage => Some("hint::STR"),
    opentide_schema::objects::platform::elastic::RuleType => Some("hint::STR"),
    opentide_schema::objects::platform::exabeam::ExabeamFunction => Some("hint::STR"),
    opentide_schema::objects::platform::exabeam::ExabeamOperator => Some("hint::STR"),
    opentide_schema::objects::platform::exabeam::ExabeamSeverity => Some("hint::STR"),
    opentide_schema::objects::platform::exabeam::ExabeamOutcome => Some("hint::STR"),
    opentide_schema::objects::platform::exabeam::ExabeamEvery => Some("hint::STR"),
    opentide_schema::objects::platform::microsoft_defender::DefenderIsolationType => Some("hint::STR"),
    opentide_schema::objects::platform::microsoft_defender::DefenderGrouping => Some("hint::STR"),
    opentide_schema::objects::platform::bitdefender::ScanType => Some("hint::STR"),
    opentide_schema::objects::platform::bitdefender::Severity => Some("hint::STR"),
    opentide_schema::objects::metadata::Version => Some("type_hint_union!(hint::STR, hint::INT)"),
    opentide_schema::objects::threat::Killchain => Some("type_hint_union!(hint::STR, hint::STRS)"),
    opentide_schema::objects::platform::sysdig::OneOrMany => Some("type_hint_union!(hint::STR, hint::STRS)"),
    opentide_schema::objects::platform::graylog::StringOrList => Some("type_hint_union!(hint::STR, hint::STRS)"),
    opentide_schema::objects::platform::elastic::JobId => Some("type_hint_union!(hint::STR, hint::STRS)"),
    opentide_schema::objects::platform::sysdig::ListItem => Some("type_hint_union!(hint::STR, hint::INT, hint::FLOAT)"),
    opentide_schema::objects::platform::harfanglab::HarfangLabYaraOs => Some("type_hint_union!(hint::STR, hint::STRS)"),
    opentide_schema::objects::platform::harfanglab::HarfangLabYaraScore => Some("type_hint_union!(hint::STR, hint::INT)"),
    opentide_schema::objects::platform::harfanglab::SelectionValue => Some("type_hint_union!(hint::STR, hint::SELECTION_ITEMS, hint::BOOL, hint::INT, hint::FLOAT, hint::NONE)"),
    opentide_schema::objects::platform::sentinel::Suppression => Some("type_hint_union!(hint::STR, hint::BOOL)"),
    opentide_schema::objects::platform::sentinel::SentinelTechnique => Some("hint::STR"),
    opentide_schema::objects::platform::sentinel_one::TreatAsThreat => Some("type_hint_union!(hint::BOOL, hint::STR)"),
    opentide_schema::objects::platform::bitdefender::CriterionValue => Some("type_hint_union!(hint::STR, hint::INT)"),
    opentide_schema::objects::platform::splunk::SavedSearchValue => Some("type_hint_union!(hint::STR, hint::INT, hint::FLOAT, hint::BOOL)"),
    opentide_schema::objects::platform::exabeam::ExabeamValue => Some("type_hint_union!(hint::INT, hint::FLOAT, hint::SCALARS)"),
    opentide_schema::objects::platform::exabeam::ExabeamDays => Some("type_hint_union!(hint::STRS, hint::INTS)"),
    opentide_schema::objects::any::Any => None,
    opentide_schema::objects::platform::exclusion::Condition => Some("hint::DICT"),
    opentide_schema::objects::objective::SignalEntry => None,
    opentide_schema::objects::platform::elastic::SeverityChoice => None,
    opentide_schema::objects::platform::elastic::RiskChoice => None,
    opentide_schema::objects::platform::elastic::IntegrationChoice => None,
    opentide_schema::objects::platform::bitdefender::ProcessAction => None,
    opentide_schema::objects::platform::graylog::GraylogEventField => None,
    ]
}

/// Rust names that need no path: the prelude's and the containers a field
/// uses (the generated file imports `IndexMap`).
const STD: &[&str] = &[
    "Option", "Vec", "String", "bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64",
    "usize", "f32", "f64", "IndexMap", "BTreeMap",
];

const KEYWORDS: &[&str] = &[
    "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for",
    "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
    "self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where",
    "while", "async", "await", "dyn",
];

/// A Rust identifier written as source (`r#type`).
fn ident(name: &str) -> String {
    if KEYWORDS.contains(&name) {
        format!("r#{name}")
    } else {
        name.to_owned()
    }
}

/// The path as the generated file writes it (`schema::` is `opentide_schema`).
fn short(path: &str) -> String {
    path.replacen("opentide_schema::", "schema::", 1)
}

fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

fn module_of(path: &str) -> &str {
    path.rsplit_once("::").map_or("", |(module, _)| module)
}

/// Writes `text`'s type names as paths: `Option < Vec < Name > >` becomes
/// `Option<Vec<schema::objects::x::Name>>`. `module` is the model's own
/// module, which settles a name two modules both define.
fn resolve(
    text: &str,
    module: &str,
    known: &BTreeMap<&str, Vec<&str>>,
    what: &str,
) -> Result<String> {
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c.is_alphabetic() || c == '_' {
            let mut name = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_alphanumeric() || c == '_' {
                    name.push(c);
                    chars.next();
                } else {
                    break;
                }
            }
            // A path (`crate :: objects :: Name`): its last segment is the type.
            loop {
                let mut ahead = chars.clone();
                while ahead.peek().is_some_and(|c| c.is_whitespace()) {
                    ahead.next();
                }
                if ahead.next() != Some(':') || ahead.next() != Some(':') {
                    break;
                }
                while ahead.peek().is_some_and(|c| c.is_whitespace()) {
                    ahead.next();
                }
                let mut segment = String::new();
                while let Some(&c) = ahead.peek() {
                    if c.is_alphanumeric() || c == '_' {
                        segment.push(c);
                        ahead.next();
                    } else {
                        break;
                    }
                }
                if segment.is_empty() {
                    break;
                }
                name = segment;
                chars = ahead;
            }
            if STD.contains(&name.as_str()) {
                out.push_str(&name);
                continue;
            }
            let Some(candidates) = known.get(name.as_str()) else {
                bail!(
                    "{what}: the type `{name}` is in neither MODELS nor LEAVES (xtask/src/pymodels.rs)"
                );
            };
            let path = match candidates.as_slice() {
                [only] => *only,
                several => several
                    .iter()
                    .find(|path| module_of(path) == module)
                    .with_context(|| {
                        format!(
                            "{what}: `{name}` is defined in several modules and none is {module}"
                        )
                    })?,
            };
            out.push_str(&short(path));
        } else if c.is_whitespace() {
            chars.next();
        } else {
            out.push(c);
            chars.next();
        }
    }
    Ok(out)
}

/// The text of the generated file.
///
/// # Errors
///
/// When a field's type names a type neither list has.
pub fn generate() -> Result<String> {
    let models = models();
    let leaves = leaves();
    let mut known: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for model in &models {
        known
            .entry(last(&model.path))
            .or_default()
            .push(&model.path);
    }
    for leaf in &leaves {
        known.entry(last(&leaf.path)).or_default().push(&leaf.path);
    }
    let mut out = String::from(HEADER);
    writeln!(out, "plain! {{")?;
    let mut plain: Vec<&Leaf> = leaves.iter().filter(|leaf| leaf.hint.is_some()).collect();
    plain.sort_by(|a, b| a.path.cmp(&b.path));
    for leaf in plain {
        let hint = leaf.hint.unwrap_or_default();
        writeln!(out, "    {} => {hint},", short(&leaf.path))?;
    }
    writeln!(out, "}}\n")?;
    let mut names = Vec::new();
    for model in &models {
        let wrapper = last(&model.path);
        names.push(wrapper.to_owned());
        let what = format!("{} ({})", model.class, wrapper);
        writeln!(out, "py_model! {{")?;
        writeln!(
            out,
            "    {wrapper} = {}, {:?}, {:?};",
            short(&model.path),
            model.class,
            model.doc
        )?;
        match model.identifier {
            Identifier::No => writeln!(out, "    identifier = ;")?,
            Identifier::Inherent => writeln!(
                out,
                "    identifier = {}::SCHEMA_IDENTIFIER;",
                short(&model.path)
            )?,
            Identifier::Platform => writeln!(
                out,
                "    identifier = <{} as schema::objects::platform::PlatformBlock>::SCHEMA_IDENTIFIER;",
                short(&model.path)
            )?,
        }
        let module = module_of(&model.path);
        let mut alias = String::new();
        let mut fields = String::new();
        if model.fields.len() != model.types.len() {
            bail!("{what}: FIELDS and FIELD_TYPES differ in length");
        }
        if model.fields.len() != model.field_docs.len() {
            bail!("{what}: FIELDS and FIELD_DOCS differ in length");
        }
        for (((attribute, serialised), ty), doc) in
            model.fields.iter().zip(model.types).zip(model.field_docs)
        {
            let ty = resolve(ty, module, &known, &format!("{what}.{attribute}"))?;
            if *serialised == "schema" && attribute != serialised {
                alias = format!("{}: {ty}", ident(attribute));
            }
            writeln!(fields, "        {}: {ty} = {doc:?},", ident(attribute))?;
        }
        writeln!(out, "    schema_alias = {alias};")?;
        writeln!(
            out,
            "    rule = {};",
            if model.rule { "RuleConfigurations" } else { "" }
        )?;
        writeln!(out, "    fields {{\n{fields}    }}")?;
        writeln!(out, "}}\n")?;
    }
    names.sort();
    writeln!(
        out,
        "/// `opentide._native.models`: every class, under its Pydantic name, and"
    )?;
    writeln!(
        out,
        "/// [`ValidationError`]. The binding exports it as a submodule."
    )?;
    writeln!(
        out,
        "#[rustfmt::skip]\n#[pymodule(submodule)]\npub mod models {{"
    )?;
    for name in &names {
        writeln!(out, "    #[pymodule_export]\n    use super::{name};")?;
    }
    out.push_str(FOOTER);
    Ok(out)
}

const HEADER: &str = "\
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
    reason = \"generated: the rows are data, their getters one line\"
)]

use std::collections::BTreeMap;

use indexmap::IndexMap;
use opentide_schema as schema;
use pyo3::prelude::*;
#[cfg(feature = \"stubs\")]
use pyo3::type_hint_union;

#[cfg(feature = \"stubs\")]
use super::lift::hint;
use super::lift::plain;
use super::methods::py_model;

";

const FOOTER: &str = "
    /// The error `model_validate` raises: a `ValueError` whose instances
    /// have `errors()` (each error's `type`, `loc`, `msg`, and `input` and
    /// `ctx` when it records them), `error_count()` and `title`.
    #[pymodule_export]
    #[allow(non_upper_case_globals)]
    const ValidationError: crate::models::ValidationErrorClass = crate::models::ValidationErrorClass;
}
";

/// Writes the file, or with `check` reports how it differs.
///
/// # Errors
///
/// When the text cannot be generated or the file cannot be written.
pub fn sync(root: &Path, check: bool) -> Result<Vec<String>> {
    let text = generate()?;
    let file = root.join(OUTPUT);
    if check {
        return Ok(match std::fs::read_to_string(&file) {
            Ok(current) if current == text => Vec::new(),
            Ok(_) => vec![format!(
                "{OUTPUT}: differs from what the models' derive generates (cargo xtask codegen)"
            )],
            Err(_) => vec![format!("{OUTPUT}: missing")],
        });
    }
    std::fs::write(&file, text).with_context(|| format!("write {OUTPUT}"))?;
    println!("wrote {OUTPUT}");
    Ok(Vec::new())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_class_name_is_unique_and_every_field_type_resolves() {
        let models = models();
        let mut classes: Vec<_> = models.iter().map(|model| model.class).collect();
        classes.sort_unstable();
        let before = classes.len();
        classes.dedup();
        assert_eq!(before, classes.len(), "a class name is listed twice");
        generate().expect("every field type of every model resolves");
    }

    #[test]
    fn every_registered_revision_has_a_class_with_its_identifier() {
        let models = models();
        for revision in opentide_schema::revisions::REVISIONS {
            // The configuration and sharing models are not Tide objects: the SDK
            // never had classes for them.
            if !matches!(
                revision.kind,
                opentide_schema::revisions::Kind::Object
                    | opentide_schema::revisions::Kind::Platform
            ) {
                continue;
            }
            let Some(model) = models.iter().find(|model| model.class == revision.model) else {
                panic!("{} ({}) has no class", revision.model, revision.identifier);
            };
            assert!(
                model.identifier != Identifier::No,
                "{} is a revision and its class has no __schema_identifier__",
                revision.model
            );
        }
    }

    #[test]
    fn every_registered_platform_block_is_listed() {
        let classes: Vec<_> = models().iter().map(|model| model.class).collect();
        for registered in opentide_schema::objects::platform::PLATFORM_CONFIG_MODELS {
            assert!(
                classes.contains(&registered.model),
                "{} is registered as a platform block and has no class",
                registered.model
            );
        }
    }
}

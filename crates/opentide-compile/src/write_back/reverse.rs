//! The reverse mappings of a rule's 1:1 fields: for a path of the body a
//! tenant holds, the platform block's field that compiles to it, and the text
//! a held value writes there.
//!
//! Each row sits beside the forward mapping it inverts (the module named in
//! `forward`), and is held to it twice: the reverse fixtures
//! (`tests/fixtures/drift/<platform>/reverse/<case>.json`, `{field, held,
//! text}`) compile `text` and must yield `held`, and the planner compiles the
//! rule it has edited and compares the field with what the tenant holds
//! before it keeps the edit (`write_back::check`). A field with no row is not
//! expressible: the platform's own fields, values outside the block's schema,
//! queries compiled from parts and everything else the spec lists.

use super::yaml::Value;
use crate::Json;
use opentide_schema::platforms::PlatformId;

/// How a held value becomes the block's text.
#[derive(Clone, Copy, Debug)]
pub enum Shape {
    /// The held string, as it is.
    Text,
    /// The held string, when it is one of these names (the block's schema
    /// refuses any other).
    Name(&'static [&'static str]),
    /// The name the platform's forward table maps to the held number.
    Number(&'static [(i64, &'static str)]),
    /// The name the platform's forward table maps to the held string
    /// (`(held, name)`).
    Table(&'static [(&'static str, &'static str)]),
    /// As [`Shape::Table`], the held string read as the platform reads it:
    /// without white space at its ends and in any case (Sysdig's names).
    FoldedTable(&'static [(&'static str, &'static str)]),
    /// The held integer, when it is in `min..=max`: a number the block holds
    /// as it is.
    Int(i64, i64),
}

/// What a forward mapping does to a text that a held value therefore never
/// has, and a write of which would not compile back to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Forbid {
    /// A line break (a carriage return or a line feed).
    Newline,
    /// A carriage return.
    Cr,
    /// White space at either end.
    Trim,
    /// White space at the end only (leading white space is kept).
    TrimEnd,
}

impl Forbid {
    /// Whether `text` is one the forward mapping would change.
    #[must_use]
    pub fn hits(self, text: &str) -> bool {
        match self {
            Self::Newline => text.contains(['\n', '\r']),
            Self::Cr => text.contains('\r'),
            Self::Trim => text.trim() != text,
            Self::TrimEnd => text.trim_end() != text,
        }
    }
}

/// One field with a reverse mapping.
#[derive(Clone, Copy, Debug)]
pub struct Field {
    /// The field's name, as a report and a fixture name it.
    pub id: &'static str,
    /// The module whose forward mapping this inverts.
    pub forward: &'static str,
    /// The paths of the held body it reads, as the connector's differences
    /// name them: `[]` is any index (kept, in order, for the block's `[]`),
    /// `*` any key.
    pub held: &'static [&'static str],
    /// Where the compiled rule holds the field, as patterns: `[]` is any
    /// index (a wrapper), `[@]` the next index the held path had.
    pub compiled: &'static [&'static str],
    /// Where in the platform's block it writes; `[]` is the index the held
    /// path has at its own `[]` (the first to the first, and so on). Empty:
    /// the block has no such field and only the shared one is written.
    pub block: &'static [&'static str],
    /// Where else in the block the field may live, tried in order after
    /// `block`, for a field the block writes in more than one form (Elastic's
    /// `severity`, a name or a table with a `default`). A `block` path that
    /// holds a table or a list is never written over: the next form is.
    pub alt: &'static [&'static [&'static str]],
    /// Where in the rule it writes instead when the block does not set the
    /// field and the platform compiles from this shared one.
    pub shared: Option<&'static [&'static str]>,
    /// How a held value becomes the shared field's text, when the platform's
    /// table for the shared field is not the block's.
    pub shared_shape: Option<Shape>,
    /// Paths, in the block (with `[]` as in `block`), that when set make the
    /// compiled field a product of parts (`exclusions`): never written back.
    pub parts: &'static [&'static [&'static str]],
    /// Why the field cannot be written when neither the block nor the shared
    /// field sets it, if more than "an unset key is not added": the code and
    /// the reason.
    pub unset: Option<(&'static str, &'static str)>,
    /// How the held value becomes text.
    pub shape: Shape,
    /// Held numbers whose meaning depends on something the read-back does not
    /// carry (a server version): never written, whichever way they read.
    pub ambiguous: &'static [(i64, &'static str)],
    /// Text the forward mapping would not send as written, with why: see
    /// [`Forbid`].
    pub forbid: Option<(Forbid, &'static str)>,
    /// How the platform reads a held value and the compiled one as equal
    /// where they are written differently (Sysdig's `info` and `INFORMATIONAL`),
    /// applied to both before they are compared.
    pub canon: Option<fn(&Json) -> Json>,
}

pub(crate) const fn text_field(
    id: &'static str,
    forward: &'static str,
    held: &'static [&'static str],
    compiled: &'static [&'static str],
    block: &'static [&'static str],
) -> Field {
    Field {
        id,
        forward,
        held,
        compiled,
        block,
        alt: &[],
        shared: None,
        shared_shape: None,
        parts: &[],
        unset: None,
        shape: Shape::Text,
        ambiguous: &[],
        forbid: None,
        canon: None,
    }
}

const SHARED_SEVERITY: &[&str] = &["response", "alert_severity"];
const SENTINEL_SEVERITY: &[&str] = &["Informational", "Low", "Medium", "High"];
const CROWDSTRIKE_SEVERITY: &[(i64, &str)] = &[
    (10, "Informational"),
    (30, "Low"),
    (50, "Medium"),
    (70, "High"),
    (90, "Critical"),
];
const SPLUNK_SEVERITY: &[(i64, &str)] = &[
    (2, "Informational"),
    (3, "Low"),
    (4, "Medium"),
    (5, "High"),
    (6, "Critical"),
];
const CARBON_BLACK_SEVERITY: &[(i64, &str)] = &[
    (1, "Informational"),
    (3, "Low"),
    (6, "Medium"),
    (8, "High"),
    (10, "Critical"),
];
const GRAYLOG_PRIORITY: &[(i64, &str)] = &[
    (0, "Informational"),
    (1, "Low"),
    (2, "Medium"),
    (3, "High"),
    (4, "Critical"),
];
const BITDEFENDER_SEVERITY: &[(i64, &str)] = &[(1, "Low"), (2, "Medium"), (3, "High")];
const DEFENDER_SEVERITY: &[(&str, &str)] = &[
    ("informational", "Informational"),
    ("low", "Low"),
    ("medium", "Medium"),
    ("high", "High"),
];
const EXABEAM_SEVERITY_SHARED: &[(&str, &str)] = &[
    ("none", "Informational"),
    ("low", "Low"),
    ("medium", "Medium"),
    ("high", "High"),
    ("critical", "Critical"),
];
const EXABEAM_SEVERITY: &[&str] = &["none", "low", "medium", "high", "critical"];
const DATADOG_SEVERITY: &[&str] = &["info", "low", "medium", "high", "critical"];
const SYSDIG_PRIORITY: &[(&str, &str)] = &[
    ("emergency", "EMERGENCY"),
    ("alert", "ALERT"),
    ("critical", "CRITICAL"),
    ("error", "ERROR"),
    ("warning", "WARNING"),
    ("notice", "NOTICE"),
    ("info", "INFORMATIONAL"),
    ("informational", "INFORMATIONAL"),
    ("debug", "DEBUG"),
];
const SYSDIG_PRIORITY_SHARED: &[(&str, &str)] = &[
    ("critical", "Critical"),
    ("error", "High"),
    ("warning", "Medium"),
    ("notice", "Low"),
    ("info", "Informational"),
    ("informational", "Informational"),
];

const SENTINEL: &[Field] = &[
    Field {
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "sentinel::compile_with_warnings",
            &["properties.query"],
            &["properties.query"],
            &["query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Name(SENTINEL_SEVERITY),
        ..text_field(
            "severity",
            "sentinel::compile_with_warnings",
            &["properties.severity"],
            &["properties.severity"],
            &["alert", "severity"],
        )
    },
];

const SPLUNK: &[Field] = &[
    Field {
        forbid: Some((
            Forbid::Trim,
            "Splunk trims the block's query on the way out",
        )),
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "splunk::create_query",
            &["search"],
            &["search", "[].body.search"],
            &["query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shared_shape: Some(Shape::Number(SPLUNK_SEVERITY)),
        shape: Shape::Int(1, 6),
        // An `advanced` setting of `alert.severity` overrides both levels.
        parts: &[&["advanced", "alert.severity"]],
        ..text_field(
            "severity",
            "splunk::compile (`alert.severity`)",
            &["alert\\.severity"],
            &["alert\\.severity", "[].body.alert\\.severity"],
            &["trigger", "severity"],
        )
    },
];

/// Kibana's `severity` for each alert level. `Informational` and `Low` both
/// compile to `low` (with the risk scores 1 and 21), so a held `low` is
/// written as `Low`, which compiles back to it.
const ELASTIC_SEVERITY: &[(&str, &str)] = &[
    ("low", "Low"),
    ("medium", "Medium"),
    ("high", "High"),
    ("critical", "Critical"),
];

/// Every alert level the block's `severity` takes, for a level the planner
/// derives from a held severity and risk score together ([`elastic_level`]).
pub const ELASTIC_LEVELS: &[&str] = &["Informational", "Low", "Medium", "High", "Critical"];

/// Kibana's `severity` and default `risk_score` of each alert level, as the
/// compiler derives them (`elastic::compile`'s `SEVERITY_TABLE`).
const ELASTIC_DERIVED: &[(&str, &str, i64)] = &[
    ("Informational", "low", 1),
    ("Low", "low", 21),
    ("Medium", "medium", 47),
    ("High", "high", 73),
    ("Critical", "critical", 99),
];

/// The alert level whose derived `severity` and `risk_score` are the held
/// ones, when there is one: the level a block that sets no `risk` writes to
/// reproduce both.
#[must_use]
pub fn elastic_level(severity: &str, risk_score: i64) -> Option<&'static str> {
    ELASTIC_DERIVED
        .iter()
        .find(|(_, name, risk)| *name == severity && *risk == risk_score)
        .map(|(level, ..)| *level)
}

/// The risk score Kibana derives for the level a held `severity` names
/// (`Low` for `low`), for a reason that names it.
#[must_use]
pub fn elastic_derived_risk(severity: &str) -> Option<i64> {
    ELASTIC_DERIVED
        .iter()
        .filter(|(_, name, _)| *name == severity)
        .map(|(_, _, risk)| *risk)
        .next_back()
}

const ELASTIC: &[Field] = &[
    Field {
        forbid: Some((
            Forbid::TrimEnd,
            "Elastic trims the end of the block's query on the way out",
        )),
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "elastic::compile",
            &["query"],
            &["payload.query", "query"],
            &["query"],
        )
    },
    Field {
        alt: &[&["severity", "default"]],
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Table(ELASTIC_SEVERITY),
        ..text_field(
            "severity",
            "elastic::alert_level",
            &["severity"],
            &["payload.severity", "severity"],
            &["severity"],
        )
    },
    // A block that sets no `risk` never reaches the field's own target:
    // `elastic_level` plans (or refuses) both fields as one alert level.
    Field {
        alt: &[&["risk", "score"]],
        shape: Shape::Int(0, 100),
        ..text_field(
            "risk_score",
            "elastic::risk_score_of",
            &["risk_score"],
            &["payload.risk_score", "risk_score"],
            &["risk"],
        )
    },
];

const DEFENDER: &[Field] = &[
    Field {
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "microsoft_defender",
            &["queryCondition.queryText"],
            &[
                "queryCondition.queryText",
                "[].body.queryCondition.queryText",
            ],
            &["query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Table(DEFENDER_SEVERITY),
        ..text_field(
            "severity",
            "microsoft_defender::severity",
            &["detectionAction.alertTemplate.severity"],
            &[
                "detectionAction.alertTemplate.severity",
                "[].body.detectionAction.alertTemplate.severity",
            ],
            &["alert", "severity"],
        )
    },
];

const CROWDSTRIKE: &[Field] = &[
    Field {
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "crowdstrike::body",
            &["search.filter"],
            &["search.filter", "[].search.filter", "[].body.search.filter"],
            &["query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Number(CROWDSTRIKE_SEVERITY),
        ..text_field(
            "severity",
            "crowdstrike::severity",
            &["severity"],
            &["severity", "[].severity", "[].body.severity"],
            &["details", "severity"],
        )
    },
];

const SENTINEL_ONE: &[Field] = &[
    Field {
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "sentinel_one::condition_fields",
            &["s1ql"],
            &["data.s1ql", "[].body.data.s1ql", "body.data.s1ql"],
            &["condition", "single_event", "query"],
        )
    },
    Field {
        parts: &[&["exclusions"]],
        ..text_field(
            "sub_query",
            "sentinel_one::condition_fields",
            &["correlationParams.subQueries[].subQuery"],
            &[
                "data.correlationParams.subQueries[@].subQuery",
                "[].body.data.correlationParams.subQueries[@].subQuery",
                "body.data.correlationParams.subQueries[@].subQuery",
            ],
            &["condition", "correlation", "sub_queries", "[]", "query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Name(&["Low", "Medium", "High", "Critical"]),
        ..text_field(
            "severity",
            "sentinel_one::severity",
            &["severity"],
            &[
                "data.severity",
                "[].body.data.severity",
                "body.data.severity",
            ],
            &["details", "severity"],
        )
    },
];

const CARBON_BLACK: &[Field] = &[
    Field {
        // A report holds one query per IOC value: text with a line break
        // splits into several on the way out.
        forbid: Some((
            Forbid::Newline,
            "Carbon Black's forward mapping replaces each line break of a query with a space, so a held query never has one and the text written would not compile back to it",
        )),
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "carbon_black::report",
            &["iocs_v2.*.values[]"],
            &[
                "query",
                "[].body.query",
                "body.query",
                "[].body.iocs_v2[].values[@]",
            ],
            &["query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Number(CARBON_BLACK_SEVERITY),
        ..text_field(
            "severity",
            "carbon_black::severity",
            &["severity"],
            &["severity", "[].body.severity", "body.severity"],
            &[],
        )
    },
];

const GRAYLOG: &[Field] = &[
    Field {
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "graylog::Graylog::compile",
            &["config.query"],
            &[
                "entity.config.query",
                "config.query",
                "body.entity.config.query",
            ],
            &["query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Number(GRAYLOG_PRIORITY),
        ambiguous: &[
            (
                0,
                "Graylog sends Informational as 0 from 7.1 and as 1 before it, so a 0 held is a version 7.1 or later, which the read-back does not carry",
            ),
            (
                1,
                "Graylog sends priority 1 for Informational before server 7.1 and for Low from 7.1, and the read-back carries no server version that settles which",
            ),
        ],
        ..text_field(
            "priority",
            "graylog::derive_priority",
            &["priority"],
            &["entity.priority", "priority", "body.entity.priority"],
            &["priority"],
        )
    },
];

const EXABEAM: &[Field] = &[
    Field {
        forbid: Some((
            Forbid::Trim,
            "Exabeam trims a sequence's query on the way out",
        )),
        parts: &[&["exclusions"]],
        ..text_field(
            "query",
            "exabeam::sequence",
            &["sequencesConfig.sequences[].query"],
            &[
                "sequencesConfig.sequences[@].query",
                "body.sequencesConfig.sequences[@].query",
            ],
            &["sequences", "[]", "query"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shared_shape: Some(Shape::Table(EXABEAM_SEVERITY_SHARED)),
        shape: Shape::Name(EXABEAM_SEVERITY),
        ..text_field(
            "severity",
            "exabeam::derive_severity",
            &["severity"],
            &["severity", "body.severity"],
            &["severity"],
        )
    },
];

const DATADOG: &[Field] = &[
    Field {
        parts: &[&["queries", "[]", "rules"], &["exclusions"]],
        forbid: Some((Forbid::Trim, "Datadog trims a query on the way out")),
        ..text_field(
            "query",
            "datadog::query",
            &["queries[].query"],
            &["queries[@].query", "body.queries[@].query"],
            &["queries", "[]", "query"],
        )
    },
    Field {
        forbid: Some((
            Forbid::Trim,
            "Datadog trims a case's condition on the way out",
        )),
        ..text_field(
            "condition",
            "datadog::case",
            &["cases[].condition"],
            &["cases[@].condition", "body.cases[@].condition"],
            &["cases", "[]", "condition"],
        )
    },
    Field {
        shape: Shape::Name(DATADOG_SEVERITY),
        ..text_field(
            "severity",
            "datadog::case_status",
            &["cases[].status"],
            &["cases[@].status", "body.cases[@].status"],
            &["cases", "[]", "severity"],
        )
    },
];

const BITDEFENDER: &[Field] = &[Field {
    shared: Some(SHARED_SEVERITY),
    shape: Shape::Number(BITDEFENDER_SEVERITY),
    ..text_field(
        "severity",
        "bitdefender::derive_severity",
        &["settings.severity"],
        &["params.settings.severity", "[].params.settings.severity"],
        &["severity"],
    )
}];

/// `harfanglab::global_state`: the agent's response a block's `action` asks for. `disabled` is
/// the status strategy's (`DISABLEMENT`), never an action: it has no row, so it is not written.
const HARFANGLAB_GLOBAL_STATE: &[(&str, &str)] = &[
    ("alert", "Alert"),
    ("block", "Alert & Block"),
    ("quarantine", "Alert, Block & Quarantine"),
];
/// `harfanglab::hl_status`: the block's `maturity`.
const HARFANGLAB_HL_STATUS: &[(&str, &str)] = &[
    ("stable", "Stable"),
    ("testing", "Testing"),
    ("experimental", "Experimental"),
];
/// `document::confidence`: the block's `confidence`.
const HARFANGLAB_CONFIDENCE: &[(&str, &str)] = &[
    ("weak", "Weak"),
    ("moderate", "Moderate"),
    ("strong", "Strong"),
];
/// `document::level`: the rule's `response.alert_severity`.
const HARFANGLAB_LEVEL: &[(&str, &str)] = &[
    ("informational", "Informational"),
    ("low", "Low"),
    ("medium", "Medium"),
    ("high", "High"),
    ("critical", "Critical"),
];

/// A HarfangLab body member's compiled paths: the body, or the body the request carries.
macro_rules! harfanglab_member {
    ($member:literal) => {
        &[
            $member,
            concat!("[].body.", $member),
            concat!("body.", $member),
        ]
    };
}

/// HarfangLab's agent flags, each with where the compiled rule holds it: they follow the block's
/// `action` (`harfanglab::agent_response`), so they are written back only with `global_state`,
/// by the one edit of the action that compiles to all three.
pub const HARFANGLAB_FLAGS: &[(&str, &[&str])] = &[
    ("block_on_agent", harfanglab_member!("block_on_agent")),
    (
        "quarantine_on_agent",
        harfanglab_member!("quarantine_on_agent"),
    ),
];

const HARFANGLAB: &[Field] = &[
    Field {
        unset: Some((
            "compiled_from_parts",
            "the rule is a Sigma rule built from the block's parts, or a YARA rule assembled from `meta`, `strings`, `condition` and `imports`; only a YARA `signature` is sent as written",
        )),
        forbid: Some((
            Forbid::Cr,
            "HarfangLab's read-back normalises line endings to LF",
        )),
        ..text_field(
            "signature",
            "harfanglab::yara_body (`deployed_signature`)",
            &["content"],
            &["content", "[].body.content", "body.content"],
            &["yara", "signature"],
        )
    },
    // `action` compiles to `global_state` and the two agent flags, which follow it
    // (`harfanglab::agent_response`): the planner writes the action once for `global_state` and
    // the flags that differ with it (`HARFANGLAB_FLAGS`); a flag that differs alone is refused
    // (`REFUSED`).
    Field {
        shape: Shape::Table(HARFANGLAB_GLOBAL_STATE),
        ..text_field(
            "action",
            "harfanglab::agent_response",
            &["global_state"],
            harfanglab_member!("global_state"),
            &["action"],
        )
    },
    Field {
        shape: Shape::Table(HARFANGLAB_HL_STATUS),
        ..text_field(
            "maturity",
            "harfanglab::hl_status",
            &["hl_status"],
            harfanglab_member!("hl_status"),
            &["maturity"],
        )
    },
    // An override the author does not set is sent `null` (#4210, #4297). A held override the block
    // does not set is refused (`field_unset`): the planner adds no key the block does not set.
    Field {
        shape: Shape::Table(HARFANGLAB_CONFIDENCE),
        ..text_field(
            "confidence",
            "document::confidence",
            &["rule_confidence_override"],
            harfanglab_member!("rule_confidence_override"),
            &["confidence"],
        )
    },
    Field {
        shared: Some(SHARED_SEVERITY),
        shape: Shape::Table(HARFANGLAB_LEVEL),
        ..text_field(
            "severity",
            "document::level",
            &["rule_level_override"],
            harfanglab_member!("rule_level_override"),
            &[],
        )
    },
];

/// Sysdig's priority names are upper case, `INFO` standing for
/// `INFORMATIONAL`; the API may answer them in any case.
fn sysdig_priority(value: &Json) -> Json {
    match value {
        Json::Str(text) => {
            let upper = text.trim().to_uppercase();
            Json::Str(if upper == "INFO" {
                "INFORMATIONAL".to_owned()
            } else {
                upper
            })
        }
        other => other.clone(),
    }
}

const SYSDIG: &[Field] = &[Field {
    canon: Some(sysdig_priority),
    shared: Some(SHARED_SEVERITY),
    shared_shape: Some(Shape::FoldedTable(SYSDIG_PRIORITY_SHARED)),
    shape: Shape::FoldedTable(SYSDIG_PRIORITY),
    ..text_field(
        "priority",
        "sysdig::derive_priority",
        &["details.priority"],
        &["details.priority", "body.details.priority"],
        &["priority"],
    )
}];

/// A held path whose field is judged not expressible, with the specific code
/// and reason: the platform compiles it from parts, or from one alert level
/// that also feeds another field.
const REFUSED: &[(&str, &str, &str, &str)] = &[
    (
        "google_secops",
        "text",
        "compiled_from_parts",
        "the YARA-L rule is assembled from the block's `events`, `condition` and the other sections plus generated `meta`; its text is not split back into them",
    ),
    (
        "exabeam",
        "sequencesConfig.sequences[].condition",
        "compiled_from_parts",
        "an Exabeam sequence's condition is built from the block's `threshold` parts",
    ),
    (
        "harfanglab",
        "block_on_agent",
        "derived_field",
        "HarfangLab's `block_on_agent` follows the block's `action`: it is written back only with `global_state`, by the action that compiles to both",
    ),
    (
        "harfanglab",
        "quarantine_on_agent",
        "derived_field",
        "HarfangLab's `quarantine_on_agent` follows the block's `action`: it is written back only with `global_state`, by the action that compiles to both",
    ),
    (
        "bitdefender",
        "settings.criteriaList",
        "compiled_from_parts",
        "a Basic rule's criteria are built from the block's `criteria` parts",
    ),
];

/// The `REFUSED` table: platform, path and reason of each entry.
pub fn refused_entries() -> impl Iterator<Item = (&'static str, &'static str, &'static str)> {
    REFUSED
        .iter()
        .map(|(platform, path, _, reason)| (*platform, *path, *reason))
}

/// The platform's fields that have a reverse mapping.
pub fn fields(platform: &str) -> &'static [Field] {
    let Some(platform) = PlatformId::parse(platform) else {
        return &[];
    };
    match platform {
        PlatformId::Sentinel => SENTINEL,
        PlatformId::Splunk => SPLUNK,
        PlatformId::Elastic => ELASTIC,
        PlatformId::MicrosoftDefender => DEFENDER,
        PlatformId::Crowdstrike => CROWDSTRIKE,
        PlatformId::SentinelOne => SENTINEL_ONE,
        PlatformId::CarbonBlackCloud => CARBON_BLACK,
        PlatformId::Graylog => GRAYLOG,
        PlatformId::Exabeam => EXABEAM,
        PlatformId::Datadog => DATADOG,
        PlatformId::Bitdefender => BITDEFENDER,
        PlatformId::Harfanglab => HARFANGLAB,
        PlatformId::Sysdig => SYSDIG,
        // A rule is one text, compiled from the block's parts ([`REFUSED`]).
        // Not deployed yet, so nothing drifts.
        PlatformId::GoogleSecops | PlatformId::Rapid7 => &[],
    }
}

/// The platform's field the held `path` belongs to, with the indexes the
/// path has where the field's body pattern has `[]`.
pub fn lookup(platform: &str, path: &str) -> Option<(&'static Field, Vec<usize>)> {
    fields(platform).iter().find_map(|field| {
        field
            .held
            .iter()
            .find_map(|pattern| match_indexes(pattern, path))
            .map(|indexes| (field, indexes))
    })
}

/// The keys `path` has where `pattern` has `*`: none unless `path` is
/// `pattern`.
pub fn captured_keys(pattern: &str, path: &str) -> Vec<String> {
    if match_indexes(pattern, path).is_none() {
        return Vec::new();
    }
    let (Some(pattern), Some(path)) = (split(pattern, true), split(path, false)) else {
        return Vec::new();
    };
    pattern
        .iter()
        .zip(&path)
        .filter_map(|(pattern, step)| match (pattern, step) {
            (Seg::AnyKey, Seg::Key(key)) => Some(key.clone()),
            _ => None,
        })
        .collect()
}

impl Field {
    /// The keys the held `path` has where the pattern it is has `*`: those of
    /// the one held pattern that `path` matches, never of another.
    #[must_use]
    pub fn keys_of(&self, path: &str) -> Vec<String> {
        self.held
            .iter()
            .find(|pattern| match_indexes(pattern, path).is_some())
            .map(|pattern| captured_keys(pattern, path))
            .unwrap_or_default()
    }
}

/// The specific refusal of a held path the platform's compiler makes from
/// parts or from a shared level (the `REFUSED` table): a path equal to the entry's, or
/// below it.
pub fn refused(platform: &str, path: &str) -> Option<(&'static str, String)> {
    let segs = split(path, false)?;
    REFUSED
        .iter()
        .find(|(name, prefix, ..)| {
            *name == platform
                && split(prefix, true).is_some_and(|prefix| {
                    segs.len() >= prefix.len()
                        && prefix.iter().zip(&segs).all(|(p, s)| step_matches(p, s))
                })
        })
        .map(|(_, _, code, reason)| (*code, (*reason).to_owned()))
}

fn step_matches(pattern: &Seg, path: &Seg) -> bool {
    match (pattern, path) {
        (Seg::AnyIndex | Seg::Bound, Seg::Index(_)) | (Seg::AnyKey, Seg::Key(_)) => true,
        (Seg::Key(a), Seg::Key(b)) => a == b,
        (Seg::Index(a), Seg::Index(b)) => a == b,
        _ => false,
    }
}

/// Whether `path` is `pattern`, where `[]` in the pattern stands for any
/// index.
pub fn matches(pattern: &str, path: &str) -> bool {
    match_indexes(pattern, path).is_some()
}

/// The indexes `path` has where `pattern` has `[]`, when it is `pattern`.
pub fn match_indexes(pattern: &str, path: &str) -> Option<Vec<usize>> {
    let (pattern, path) = (split(pattern, true)?, split(path, false)?);
    if pattern.len() != path.len() {
        return None;
    }
    let mut indexes = Vec::new();
    for (pattern, path) in pattern.iter().zip(&path) {
        if !step_matches(pattern, path) {
            return None;
        }
        if let (Seg::AnyIndex | Seg::Bound, Seg::Index(index)) = (pattern, path) {
            indexes.push(*index);
        }
    }
    Some(indexes)
}

/// A held path that is never written back, whatever else a platform maps:
/// whether the rule is enabled on the tenant follows its status (a person's
/// decision; the block's `enabled` means whether opentide deploys the rule at
/// all), and a platform's own disable (`autoDisabled`) must not become
/// `enabled: false`; a Sysdig rule is compiled from the block's parts and its
/// expanded macros and lists.
pub fn unwritable(platform: &str, path: &str) -> Option<(&'static str, String)> {
    let segs = split(path, false)?;
    let last = segs.iter().rev().find_map(|seg| match seg {
        Seg::Key(name) => Some(name.clone()),
        _ => None,
    })?;
    // `status` is a rule's enabled state only as a member of the body itself:
    // Datadog's `cases[].status` is the case's severity.
    let top_status = segs.len() == 1 && last == "status";
    let own = match (PlatformId::parse(platform), last.as_str()) {
        (_, "autoDisabled") => Some((
            "platform_disabled",
            "the platform disabled the rule itself, which must not become `enabled: false`",
        )),
        (Some(PlatformId::MicrosoftDefender), "status") if top_status => Some((
            "platform_disabled",
            "the platform disabled the rule itself, which must not become `enabled: false`",
        )),
        (_, "enabled" | "isEnabled" | "disabled") => Some((
            "enabled_state",
            "whether the rule is enabled on the tenant follows its status, which choosing is a person's decision",
        )),
        _ if top_status => Some((
            "enabled_state",
            "whether the rule is enabled on the tenant follows its status, which choosing is a person's decision",
        )),
        (Some(PlatformId::Sysdig), "condition") => Some((
            "compiled_from_parts",
            "a Sysdig rule's condition is compiled from the block's parts and its expanded macros and lists",
        )),
        _ => None,
    };
    own.map(|(code, reason)| (code, reason.to_owned()))
}

/// A step of a body path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seg {
    /// A key.
    Key(String),
    /// An index.
    Index(usize),
    /// `[]`, in a pattern: any index.
    AnyIndex,
    /// `[@]`, in a compiled pattern: the next index the held path had.
    Bound,
    /// `*`, in a pattern: any key.
    AnyKey,
}

/// `path` as its steps: keys joined by `.`, an index written `[n]` after its
/// list, `\` escaping the next character of a key. `None` for text that is
/// not a path (an empty step, an unclosed index). `[]` is [`Seg::AnyIndex`]
/// only when `pattern`.
pub fn split(path: &str, pattern: bool) -> Option<Vec<Seg>> {
    let mut segs: Vec<Seg> = Vec::new();
    let mut key = String::new();
    // A `.` came last: a key must follow.
    let mut after_dot = false;
    let mut chars = path.chars();
    while let Some(c) = chars.next() {
        match c {
            '.' => {
                if key.is_empty() {
                    // Only the `.` after an index separates nothing from a key.
                    if after_dot
                        || !matches!(
                            segs.last(),
                            Some(Seg::Index(_) | Seg::AnyIndex | Seg::Bound)
                        )
                    {
                        return None;
                    }
                } else {
                    segs.push(key_seg(std::mem::take(&mut key), pattern));
                }
                after_dot = true;
            }
            '[' => {
                if !key.is_empty() {
                    segs.push(key_seg(std::mem::take(&mut key), pattern));
                } else if after_dot {
                    return None;
                }
                let mut digits = String::new();
                loop {
                    match chars.next()? {
                        ']' => break,
                        d if d.is_ascii_digit() || d == '@' => digits.push(d),
                        _ => return None,
                    }
                }
                if digits == "@" {
                    if !pattern {
                        return None;
                    }
                    segs.push(Seg::Bound);
                } else if digits.is_empty() {
                    if !pattern {
                        return None;
                    }
                    segs.push(Seg::AnyIndex);
                } else {
                    segs.push(Seg::Index(digits.parse().ok()?));
                }
                after_dot = false;
            }
            c => {
                // A key straight after an index needs its `.`.
                if key.is_empty()
                    && !after_dot
                    && matches!(
                        segs.last(),
                        Some(Seg::Index(_) | Seg::AnyIndex | Seg::Bound)
                    )
                {
                    return None;
                }
                key.push(if c == '\\' { chars.next()? } else { c });
                after_dot = false;
            }
        }
    }
    if after_dot {
        return None;
    }
    if !key.is_empty() {
        segs.push(key_seg(key, pattern));
    }
    Some(segs)
}

/// A key's step: `*` alone is any key in a pattern.
fn key_seg(key: String, pattern: bool) -> Seg {
    if pattern && key == "*" {
        Seg::AnyKey
    } else {
        Seg::Key(key)
    }
}

/// The member of `json` at `segs`.
pub fn json_at<'a>(json: &'a Json, segs: &[Seg]) -> Option<&'a Json> {
    let mut at = json;
    for seg in segs {
        at = match seg {
            Seg::Key(name) => at.get(name)?,
            Seg::Index(index) => at.as_array()?.get(*index)?,
            Seg::AnyIndex | Seg::Bound | Seg::AnyKey => return None,
        };
    }
    Some(at)
}

/// The values at the compiled `patterns`, with `[@]` taking `indexes` in
/// turn: the compiled rule's entry at the index the held path had.
pub fn compiled_values<'a>(
    compiled: &'a Json,
    patterns: &[&str],
    indexes: &[usize],
) -> Vec<&'a Json> {
    patterns
        .iter()
        .filter_map(|pattern| split(pattern, true))
        .flat_map(|segs| candidates(compiled, &segs, indexes))
        .collect()
}

/// The members of `json` the steps name: `[]` stands for each index, `[@]`
/// for the next of `bound`.
pub fn candidates<'a>(json: &'a Json, segs: &[Seg], bound: &[usize]) -> Vec<&'a Json> {
    let Some((first, rest)) = segs.split_first() else {
        return vec![json];
    };
    match first {
        Seg::Key(name) => json
            .get(name)
            .map(|next| candidates(next, rest, bound))
            .unwrap_or_default(),
        Seg::AnyKey => json
            .as_object()
            .map(|members| {
                members
                    .iter()
                    .flat_map(|(_, next)| candidates(next, rest, bound))
                    .collect()
            })
            .unwrap_or_default(),
        Seg::Index(index) => json
            .as_array()
            .and_then(|items| items.get(*index))
            .map(|next| candidates(next, rest, bound))
            .unwrap_or_default(),
        Seg::Bound => bound
            .split_first()
            .and_then(|(index, bound)| {
                json.as_array()
                    .and_then(|items| items.get(*index))
                    .map(|next| candidates(next, rest, bound))
            })
            .unwrap_or_default(),
        Seg::AnyIndex => json
            .as_array()
            .map(|items| {
                items
                    .iter()
                    .flat_map(|next| candidates(next, rest, bound))
                    .collect()
            })
            .unwrap_or_default(),
    }
}

/// The whole number a held value stands for: an integer, a float with no
/// fraction, or decimal digits as text (Splunk holds every setting as text;
/// no sign, no white space).
pub fn whole(held: &Json) -> Option<i64> {
    match held {
        Json::Int(number) => Some(*number),
        Json::Float(number) if number.fract() == 0.0 && number.abs() < 9.0e15 =>
        {
            #[expect(clippy::cast_possible_truncation, reason = "a whole number below 2^53")]
            Some(*number as i64)
        }
        Json::Str(text) if !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) => {
            text.parse().ok()
        }
        _ => None,
    }
}

/// Why a held value has no text to write.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    /// The reason's code.
    pub code: &'static str,
    /// In words.
    pub reason: String,
}

impl Field {
    /// The value to write for `held`.
    ///
    /// # Errors
    ///
    /// A [`Refusal`]: the held value is not a string, or is outside the
    /// block's schema.
    pub fn text(&self, held: &Json) -> Result<Value, Refusal> {
        self.text_as(self.shape, held)
    }

    /// The value to write for `held` into the shared field, which the platform
    /// may map with a table of its own.
    ///
    /// # Errors
    ///
    /// As [`Field::text`].
    pub fn shared_text(&self, held: &Json) -> Result<Value, Refusal> {
        self.text_as(self.shared_shape.unwrap_or(self.shape), held)
    }

    fn text_as(&self, shape: Shape, held: &Json) -> Result<Value, Refusal> {
        let outside = |what: &str| Refusal {
            code: "outside_schema",
            reason: format!(
                "the tenant holds {what} for {}, which the platform block's schema does not take",
                self.id
            ),
        };
        let text = |name: &str| Ok(Value::Text(name.to_owned()));
        let whole_number = whole(held);
        if let Some(number) = whole_number
            && let Some((_, reason)) = self.ambiguous.iter().find(|(value, _)| *value == number)
        {
            return Err(Refusal {
                code: "version_dependent",
                reason: format!("{} {number}: {reason}", self.id),
            });
        }
        if let (Some((kind, reason)), Json::Str(held)) = (self.forbid, held)
            && kind.hits(held)
        {
            return Err(Refusal {
                code: "forward_normalises",
                reason: format!("{}: {reason}", self.id),
            });
        }
        match (shape, held) {
            (Shape::Text, Json::Str(held)) => text(held),
            (Shape::Name(names), Json::Str(held)) => names
                .iter()
                .find(|name| **name == held)
                .map_or_else(|| Err(outside("a name")), |name| text(name)),
            (Shape::Table(table), Json::Str(held)) => table
                .iter()
                .find(|(from, _)| from == held)
                .map_or_else(|| Err(outside("a name")), |(_, name)| text(name)),
            (Shape::FoldedTable(table), Json::Str(held)) => table
                .iter()
                .find(|(from, _)| from.eq_ignore_ascii_case(held.trim()))
                .map_or_else(|| Err(outside("a name")), |(_, name)| text(name)),
            (Shape::Number(table), _) if whole_number.is_some() => {
                let number = whole_number.unwrap_or_default();
                table
                    .iter()
                    .find(|(from, _)| *from == number)
                    .map_or_else(|| Err(outside(&number.to_string())), |(_, name)| text(name))
            }
            (Shape::Int(min, max), _) if whole_number.is_some() => {
                let number = whole_number.unwrap_or_default();
                if (min..=max).contains(&number) {
                    Ok(Value::Int(number))
                } else {
                    Err(outside(&number.to_string()))
                }
            }
            _ => Err(outside("a value of another type")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_whole_number_is_an_integer_a_float_without_a_fraction_or_digits() {
        assert_eq!(whole(&Json::Int(-7)), Some(-7));
        assert_eq!(whole(&Json::Float(42.0)), Some(42));
        assert_eq!(whole(&Json::Float(-42.0)), Some(-42));
        assert_eq!(whole(&Json::Float(2.5)), None);
        assert_eq!(whole(&Json::Str("120".into())), Some(120));
        for text in ["", "-1", " 1", "1.0", "99999999999999999999"] {
            assert_eq!(whole(&Json::Str(text.into())), None, "{text:?}");
        }
        assert_eq!(whole(&Json::UInt(u64::MAX)), None);
        assert_eq!(whole(&Json::Bool(true)), None);
    }

    #[test]
    fn a_float_is_whole_only_below_nine_thousand_million_million() {
        assert_eq!(
            whole(&Json::Float(8_999_999_999_999_999.0)),
            Some(8_999_999_999_999_999)
        );
        assert_eq!(
            whole(&Json::Float(-8_999_999_999_999_999.0)),
            Some(-8_999_999_999_999_999)
        );
        assert_eq!(whole(&Json::Float(9.0e15)), None);
        assert_eq!(whole(&Json::Float(-9.0e15)), None);
    }

    #[test]
    fn a_pattern_matches_the_path_it_names() {
        assert!(matches("properties.query", "properties.query"));
        assert!(!matches("properties.query", "properties.queryFrequency"));
        assert!(matches("[].body.search", "[1].body.search"));
        assert!(!matches("[].body.search", "body.search"));
        assert!(!matches("[].body.search", "[1].body.query"));
        assert!(matches("a[0].b", "a[0].b"));
        assert!(!matches("a[0].b", "a[1].b"));
    }

    #[test]
    fn a_path_splits_into_its_steps() {
        assert_eq!(
            split("a.b[2].c", false),
            Some(vec![
                Seg::Key("a".into()),
                Seg::Key("b".into()),
                Seg::Index(2),
                Seg::Key("c".into())
            ])
        );
        assert_eq!(
            split("[0].x", false),
            Some(vec![Seg::Index(0), Seg::Key("x".into())])
        );
        assert_eq!(split("a\\.b", false), Some(vec![Seg::Key("a.b".into())]));
        assert_eq!(split("[]", false), None);
        assert_eq!(split("[]", true), Some(vec![Seg::AnyIndex]));
        assert_eq!(split("a..b", false), None);
        assert_eq!(split("a.", false), None);
        assert_eq!(split("a[1", false), None);
        assert_eq!(split("a[x]", false), None);
        assert_eq!(split("", false), Some(Vec::new()));
    }

    #[test]
    fn a_severity_name_outside_the_schema_is_refused() {
        let field = &SENTINEL[1];
        assert_eq!(
            field.text(&Json::Str("High".into())),
            Ok(Value::Text("High".into()))
        );
        let refusal = field.text(&Json::Str("Critical".into())).unwrap_err();
        assert_eq!(refusal.code, "outside_schema");
        assert!(field.text(&Json::Int(3)).is_err());
    }

    #[test]
    fn a_severity_number_is_the_name_the_forward_table_maps_to_it() {
        let field = &CROWDSTRIKE[1];
        assert_eq!(field.text(&Json::Int(70)), Ok(Value::Text("High".into())));
        assert_eq!(
            field.text(&Json::Int(10)),
            Ok(Value::Text("Informational".into()))
        );
        assert!(field.text(&Json::Int(71)).is_err());
    }

    #[test]
    fn only_the_fields_of_the_platforms_written_back_have_a_mapping() {
        for (platform, fields) in [
            ("sentinel", 2),
            ("splunk", 2),
            ("elastic", 3),
            ("microsoft_defender", 2),
            ("crowdstrike", 2),
            ("sentinel_one", 3),
            ("carbon_black_cloud", 2),
            ("graylog", 2),
            ("exabeam", 2),
            ("datadog", 3),
            ("bitdefender", 1),
            ("harfanglab", 5),
            ("sysdig", 1),
        ] {
            assert_eq!(fields_of(platform), fields, "{platform}");
        }
        for platform in ["google_secops", "nope", ""] {
            assert_eq!(fields_of(platform), 0, "{platform}");
        }
    }

    fn fields_of(platform: &str) -> usize {
        fields(platform).len()
    }

    #[test]
    fn a_path_finds_the_field_it_belongs_to() {
        assert_eq!(
            lookup("sentinel", "properties.query").map(|f| f.0.id),
            Some("query")
        );
        assert_eq!(
            lookup("sentinel", "properties.severity").map(|f| f.0.id),
            Some("severity")
        );
        assert_eq!(
            lookup("crowdstrike", "severity").map(|f| f.0.id),
            Some("severity")
        );
        assert_eq!(
            lookup("crowdstrike", "search.filter").map(|f| f.0.id),
            Some("query")
        );
        // The paths the connectors' differences name, with the indexes they
        // carry.
        let found = |platform: &str, path: &str| {
            lookup(platform, path).map(|(field, indexes)| (field.id, indexes))
        };
        assert_eq!(found("sentinel_one", "s1ql"), Some(("query", vec![])));
        assert_eq!(
            found("sentinel_one", "severity"),
            Some(("severity", vec![]))
        );
        assert_eq!(
            found("sentinel_one", "correlationParams.subQueries[1].subQuery"),
            Some(("sub_query", vec![1]))
        );
        assert_eq!(
            found("bitdefender", "settings.severity"),
            Some(("severity", vec![]))
        );
        assert_eq!(
            found(
                "carbon_black_cloud",
                "iocs_v2.11111111-2222-4333-8444-555555555555.values[0]"
            ),
            Some(("query", vec![0]))
        );
        assert_eq!(
            found("carbon_black_cloud", "severity"),
            Some(("severity", vec![]))
        );
        // A wrapper is not how a difference names a path.
        assert_eq!(found("splunk", "[1].body.search"), None);
        assert_eq!(found("bitdefender", "params.settings.severity"), None);
        assert_eq!(
            lookup("sentinel", "properties.queryFrequency").map(|f| f.0.id),
            None
        );
        assert_eq!(lookup("splunk", "properties.query").map(|f| f.0.id), None);
        assert_eq!(lookup("nope", "properties.query").map(|f| f.0.id), None);
    }

    #[test]
    fn what_a_platform_decides_or_disables_itself_is_never_written() {
        let code = |platform: &str, path: &str| unwritable(platform, path).map(|(code, _)| code);
        assert_eq!(
            code("microsoft_defender", "status"),
            Some("platform_disabled")
        );
        assert_eq!(code("exabeam", "autoDisabled"), Some("platform_disabled"));
        assert_eq!(
            code("sentinel", "properties.enabled"),
            Some("enabled_state")
        );
        assert_eq!(code("datadog", "isEnabled"), Some("enabled_state"));
        assert_eq!(code("splunk", "disabled"), Some("enabled_state"));
        assert_eq!(code("elastic", "status"), Some("enabled_state"));
        assert_eq!(
            code("sysdig", "details.condition.condition"),
            Some("compiled_from_parts")
        );
        assert_eq!(code("sentinel", "properties.query"), None);
        assert_eq!(code("sentinel", ""), None);
        assert_eq!(code("sentinel", "a..b"), None);
        // The last key decides, past an index.
        assert_eq!(code("sentinel", "items[0]"), None);
        assert_eq!(code("sentinel", "rules[2].enabled"), Some("enabled_state"));
    }

    #[test]
    fn a_member_is_read_at_its_steps() {
        let json = Json::parse(r#"{"a":[{"b":"x"},{"b":"y"}],"c":3}"#).unwrap();
        let at = |path: &str| split(path, false).and_then(|segs| json_at(&json, &segs));
        assert_eq!(at("a[1].b"), Some(&Json::Str("y".into())));
        assert_eq!(at("c"), Some(&Json::Int(3)));
        assert_eq!(at(""), Some(&json));
        assert_eq!(at("a[2].b"), None);
        assert_eq!(at("c.d"), None);
        assert_eq!(at("a.b"), None);
        assert_eq!(json_at(&json, &[Seg::AnyIndex]), None);
    }

    #[test]
    fn a_held_value_of_the_wrong_type_is_outside_the_schema() {
        let text = &SPLUNK[0];
        assert_eq!(
            text.text(&Json::Str("q".into())),
            Ok(Value::Text("q".into()))
        );
        for held in [
            Json::Int(1),
            Json::Null,
            Json::Bool(true),
            Json::Array(Vec::new()),
        ] {
            assert_eq!(text.text(&held).unwrap_err().code, "outside_schema");
        }
        assert!(
            SENTINEL[1].text(&Json::Str("high".into())).is_err(),
            "names are exact"
        );
        assert!(
            CROWDSTRIKE[1].text(&Json::Str("High".into())).is_err(),
            "a number, not a name"
        );
    }

    #[test]
    fn more_paths_split_and_do_not() {
        assert_eq!(
            split("a[0][1]", false),
            Some(vec![Seg::Key("a".into()), Seg::Index(0), Seg::Index(1)])
        );
        assert_eq!(split("a[0]b", false), None);
        assert_eq!(split(".a", false), None);
        assert_eq!(split("a.[0]", false), None);
        assert_eq!(split("a\\", false), None);
        assert_eq!(split("[0]", false), Some(vec![Seg::Index(0)]));
        assert_eq!(
            split("a[]", true),
            Some(vec![Seg::Key("a".into()), Seg::AnyIndex])
        );
        assert_eq!(
            split("a[].b", true),
            Some(vec![
                Seg::Key("a".into()),
                Seg::AnyIndex,
                Seg::Key("b".into())
            ])
        );
        assert_eq!(
            split("a[10]", false),
            Some(vec![Seg::Key("a".into()), Seg::Index(10)])
        );
        assert!(!matches("a..b", "a.b"));
        assert!(!matches("a.b", "a..b"));
        assert!(matches("a\\.b", "a\\.b"));
        assert!(!matches("a", "b"));
    }

    #[test]
    fn the_indexes_of_a_path_are_those_the_pattern_has_a_gap_at() {
        assert_eq!(match_indexes("a[].b[].c", "a[3].b[1].c"), Some(vec![3, 1]));
        assert_eq!(match_indexes("a.b", "a.b"), Some(vec![]));
        assert_eq!(match_indexes("a[].b", "a[3].c"), None);
        assert_eq!(match_indexes("a[].b", "a.b"), None);
        assert_eq!(match_indexes("a[1].b", "a[2].b"), None);
        assert_eq!(match_indexes("a[].b", "a[3].b.c"), None);
        assert_eq!(match_indexes("a[", "a[3]"), None);
        assert_eq!(
            lookup("datadog", "queries[2].query").map(|f| f.1),
            Some(vec![2])
        );
        assert!(lookup("datadog", "queries[x].query").is_none());
    }

    #[test]
    fn a_derived_or_assembled_field_has_its_own_refusal() {
        let code = |platform: &str, path: &str| refused(platform, path).map(|(code, _)| code);
        // Elastic's `severity` and `risk_score` have mappings now: the planner
        // decides each rule (a block that sets `risk`, or one that does not).
        assert_eq!(code("elastic", "severity"), None);
        assert_eq!(code("elastic", "risk_score"), None);
        assert_eq!(code("google_secops", "text"), Some("compiled_from_parts"));
        assert_eq!(
            code("exabeam", "sequencesConfig.sequences[2].condition.value"),
            Some("compiled_from_parts")
        );
        assert_eq!(code("exabeam", "sequencesConfig.sequences[2].query"), None);
        assert_eq!(
            code("exabeam", "sequencesConfig.sequences[x].condition"),
            None
        );
        assert_eq!(code("sentinel", "severity"), None);
        assert_eq!(code("elastic", "severity_x"), None);
        assert_eq!(code("elastic", ""), None);
        assert!(refused("google_secops", "text").unwrap().1.len() > 40);
    }

    #[test]
    fn tables_and_integers_map_as_the_forward_mapping_does() {
        let priority = &SYSDIG[0];
        assert_eq!(
            priority.text(&Json::Str("info".into())),
            Ok(Value::Text("INFORMATIONAL".into()))
        );
        assert_eq!(
            priority.shared_text(&Json::Str("info".into())),
            Ok(Value::Text("Informational".into()))
        );
        assert_eq!(
            priority.shared_text(&Json::Str("error".into())),
            Ok(Value::Text("High".into()))
        );
        assert_eq!(
            priority.text(&Json::Str("error".into())),
            Ok(Value::Text("ERROR".into()))
        );
        assert!(
            priority
                .shared_text(&Json::Str("emergency".into()))
                .is_err(),
            "no shared name gives it"
        );
        assert!(priority.text(&Json::Int(1)).is_err());
        let severity = &SPLUNK[1];
        assert_eq!(severity.text(&Json::Int(1)), Ok(Value::Int(1)));
        assert_eq!(severity.text(&Json::Int(6)), Ok(Value::Int(6)));
        assert!(severity.text(&Json::Int(0)).is_err());
        // An integer out of range says which one, not that it is "another type".
        let out = severity.text(&Json::Int(7)).unwrap_err();
        assert_eq!(out.code, "outside_schema");
        assert!(out.reason.contains("holds 7 for"), "{}", out.reason);
        // Splunk holds every setting as text: decimal digits are the number.
        assert_eq!(severity.text(&Json::Str("5".into())), Ok(Value::Int(5)));
        assert_eq!(
            severity.text(&Json::Str("7".into())).unwrap_err().code,
            "outside_schema"
        );
        for not_a_number in ["+5", " 5", "5 ", "-5", "5.0", "", "five", "٥"] {
            let refusal = severity.text(&Json::Str(not_a_number.into())).unwrap_err();
            assert!(
                refusal.reason.contains("another type"),
                "{not_a_number:?}: {}",
                refusal.reason
            );
        }
        assert_eq!(severity.text(&Json::Float(5.0)), Ok(Value::Int(5)));
        assert!(severity.text(&Json::Float(5.5)).is_err());
        assert_eq!(
            severity.shared_text(&Json::Int(2)),
            Ok(Value::Text("Informational".into()))
        );
        assert!(severity.shared_text(&Json::Int(1)).is_err());
        // A field with no shared table of its own reads the shared one as it reads its own.
        assert_eq!(
            SENTINEL[1].shared_text(&Json::Str("Low".into())),
            Ok(Value::Text("Low".into()))
        );
    }

    #[test]
    fn a_value_that_is_no_whole_number_is_never_looked_up_in_a_numbered_table() {
        // Graylog's table holds 0: a value that is no number must not read as it.
        let priority = &GRAYLOG[1];
        for held in [
            Json::Bool(true),
            Json::Null,
            Json::Float(2.5),
            Json::Str("high".into()),
        ] {
            let refusal = priority.text(&held).unwrap_err();
            assert_eq!(refusal.code, "outside_schema", "{held:?}");
            assert!(
                refusal.reason.contains("a value of another type"),
                "{held:?}: {}",
                refusal.reason
            );
        }
        // A whole number the table lacks says which one.
        let refusal = priority.text(&Json::Int(9)).unwrap_err();
        assert!(refusal.reason.contains("holds 9 for"), "{}", refusal.reason);
        // The same through a shared table of numbers (Splunk's), and an
        // integer range (its own).
        let severity = &SPLUNK[1];
        assert!(
            severity
                .shared_text(&Json::Bool(false))
                .unwrap_err()
                .reason
                .contains("a value of another type")
        );
        assert!(
            severity
                .text(&Json::Bool(false))
                .unwrap_err()
                .reason
                .contains("a value of another type")
        );
    }

    #[test]
    fn a_sysdig_priority_reads_as_its_upper_case_name_with_info_for_informational() {
        let canon = SYSDIG[0].canon.expect("Sysdig's priority has a reading");
        let text = |held: &str| canon(&Json::Str(held.into()));
        assert_eq!(text("info"), Json::Str("INFORMATIONAL".into()));
        assert_eq!(text(" Info "), Json::Str("INFORMATIONAL".into()));
        assert_eq!(text("informational"), Json::Str("INFORMATIONAL".into()));
        assert_eq!(text("INFORMATIONAL"), Json::Str("INFORMATIONAL".into()));
        assert_eq!(text(" warning\t"), Json::Str("WARNING".into()));
        assert_eq!(text("Error"), Json::Str("ERROR".into()));
        // Only `INFO` is another name: a text that holds it is not it.
        assert_eq!(text("infos"), Json::Str("INFOS".into()));
        // What is not text is left as it is.
        assert_eq!(canon(&Json::Int(3)), Json::Int(3));
        assert_eq!(canon(&Json::Null), Json::Null);
    }

    #[test]
    fn a_status_is_an_enabled_state_only_at_the_top() {
        let code = |platform: &str, path: &str| unwritable(platform, path).map(|(code, _)| code);
        assert_eq!(code("datadog", "cases[0].status"), None);
        assert_eq!(code("datadog", "status"), Some("enabled_state"));
        assert_eq!(code("datadog", "options.status"), None);
        assert_eq!(code("microsoft_defender", "detectionAction.status"), None);
        assert_eq!(code("sysdig", "details.priority"), None);
    }

    #[test]
    fn a_number_whose_meaning_depends_on_the_server_version_is_never_written() {
        let priority = &GRAYLOG[1];
        let refusal = priority.text(&Json::Int(1)).unwrap_err();
        assert_eq!(refusal.code, "version_dependent");
        assert!(refusal.reason.contains("7.1"), "{}", refusal.reason);
        assert_eq!(
            priority.shared_text(&Json::Int(1)).unwrap_err().code,
            "version_dependent"
        );
        // The others mean one thing at every version.
        assert_eq!(
            priority.text(&Json::Int(0)).unwrap_err().code,
            "version_dependent"
        );
        for (number, name) in [(2, "Medium"), (3, "High"), (4, "Critical")] {
            assert_eq!(
                priority.text(&Json::Int(number)),
                Ok(Value::Text(name.into()))
            );
        }
        assert_eq!(
            priority.text(&Json::Int(9)).unwrap_err().code,
            "outside_schema"
        );
    }

    #[test]
    fn keys_are_captured_only_from_the_pattern_the_path_is() {
        // A path that is not the pattern captures nothing, though its first
        // steps line up with it.
        assert!(captured_keys("iocs_v2.*.values[]", "iocs_v2.abc.other").is_empty());
        assert_eq!(
            captured_keys("iocs_v2.*.values[]", "iocs_v2.abc.values[0]"),
            ["abc"]
        );
        // And of a field's patterns, only the one that matched is read.
        let field = Field {
            ..text_field("k", "t", &["k.*.v", "*.w"], &["x"], &["x"])
        };
        assert_eq!(field.keys_of("z.w"), ["z"]);
        assert_eq!(field.keys_of("k.a.v"), ["a"]);
        assert!(field.keys_of("k.a.other").is_empty());
    }

    #[test]
    fn each_kind_of_forbidden_text_hits_what_the_forward_mapping_changes() {
        assert!(Forbid::Newline.hits("a\nb") && Forbid::Newline.hits("a\rb"));
        assert!(!Forbid::Newline.hits("a b"));
        assert!(Forbid::Cr.hits("a\r\nb") && !Forbid::Cr.hits("a\nb"));
        assert!(Forbid::Trim.hits(" a") && Forbid::Trim.hits("a "));
        assert!(Forbid::TrimEnd.hits("a ") && !Forbid::TrimEnd.hits(" a"));
        assert!(!Forbid::Trim.hits("a b"));
    }

    #[test]
    fn a_table_name_is_matched_without_its_surrounding_white_space() {
        let priority = &SYSDIG[0];
        assert_eq!(
            priority.text(&Json::Str(" warning ".into())),
            Ok(Value::Text("WARNING".into()))
        );
        assert_eq!(
            priority.shared_text(&Json::Str("\tERROR\n".into())),
            Ok(Value::Text("High".into()))
        );
        // Only Sysdig's names are read that way: the other platforms'
        // connectors do not trim or fold, so a padded or re-cased value is
        // not the held one.
        let defender = &DEFENDER[1];
        assert!(defender.text(&Json::Str("high".into())).is_ok());
        for held in [" high ", "High", "HIGH"] {
            assert_eq!(
                defender.text(&Json::Str(held.into())).unwrap_err().code,
                "outside_schema",
                "{held:?}"
            );
        }
        let exabeam = &EXABEAM[1];
        assert_eq!(
            exabeam
                .shared_text(&Json::Str(" low".into()))
                .unwrap_err()
                .code,
            "outside_schema"
        );
        assert!(priority.text(&Json::Str("war ning".into())).is_err());
    }

    #[test]
    fn a_refusal_never_echoes_the_held_text() {
        let held = Json::Str("s3cr3t-tenant-text-that-is-long-enough-to-be-cut-by-nobody".into());
        for field in [&SENTINEL[1], &DEFENDER[1], &SYSDIG[0]] {
            let refusal = field.text(&held).unwrap_err();
            assert_eq!(refusal.code, "outside_schema");
            assert!(!refusal.reason.contains("s3cr3t"), "{}", refusal.reason);
        }
    }

    #[test]
    fn an_index_holds_digits_only() {
        // `usize` parsing alone would read `+1` as 1.
        assert_eq!(split("a[+1]", false), None);
        assert_eq!(split("a[+1]", true), None);
        assert_eq!(split("a[x]", false), None);
        assert_eq!(split("a[1x]", false), None);
        assert_eq!(
            split("a[12]", false),
            Some(vec![Seg::Key("a".into()), Seg::Index(12)])
        );
    }

    #[test]
    fn the_refused_table_is_listed_whole() {
        let entries: Vec<_> = refused_entries().collect();
        assert_eq!(entries.len(), REFUSED.len());
        assert_eq!(entries.len(), 5);
        assert_eq!(
            entries[0],
            (
                "google_secops",
                "text",
                "the YARA-L rule is assembled from the block's `events`, `condition` and the other sections plus generated `meta`; its text is not split back into them"
            )
        );
        let paths: Vec<(&str, &str)> = entries.iter().map(|(p, path, _)| (*p, *path)).collect();
        assert_eq!(
            paths,
            [
                ("google_secops", "text"),
                ("exabeam", "sequencesConfig.sequences[].condition"),
                ("harfanglab", "block_on_agent"),
                ("harfanglab", "quarantine_on_agent"),
                ("bitdefender", "settings.criteriaList"),
            ]
        );
        for (platform, path, reason) in entries {
            assert!(split(path, true).is_some(), "{path}");
            assert!(reason.len() > 20, "{platform} {path}");
            if !path.contains("[]") {
                assert_eq!(
                    refused(platform, path).map(|(_, why)| why),
                    Some(reason.to_owned())
                );
            }
        }
    }
}

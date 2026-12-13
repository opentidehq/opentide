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
}

/// One field with a reverse mapping.
#[derive(Clone, Copy, Debug)]
pub struct Field {
    /// The field's name, as a report and a fixture name it.
    pub id: &'static str,
    /// The module whose forward mapping this inverts.
    pub forward: &'static str,
    /// The paths of the held body it reads, as patterns: `[]` is any index.
    pub body: &'static [&'static str],
    /// Where in the platform's block it writes.
    pub block: &'static [&'static str],
    /// Where in the rule it writes instead when the block does not set the
    /// field and the platform compiles from this shared one.
    pub shared: Option<&'static [&'static str]>,
    /// A key of the block that, when it is set, makes the compiled field a
    /// product of parts (`exclusions`): never written back.
    pub parts: &'static [&'static str],
    /// How the held value becomes text.
    pub shape: Shape,
}

const SENTINEL_SEVERITY: &[&str] = &["Informational", "Low", "Medium", "High"];
const CROWDSTRIKE_SEVERITY: &[(i64, &str)] = &[
    (10, "Informational"),
    (30, "Low"),
    (50, "Medium"),
    (70, "High"),
    (90, "Critical"),
];

const SENTINEL: &[Field] = &[
    Field {
        id: "query",
        forward: "sentinel::compile_with_warnings",
        body: &["properties.query"],
        block: &["query"],
        shared: None,
        parts: &["exclusions"],
        shape: Shape::Text,
    },
    Field {
        id: "severity",
        forward: "sentinel::compile_with_warnings",
        body: &["properties.severity"],
        block: &["alert", "severity"],
        shared: Some(&["response", "alert_severity"]),
        parts: &[],
        shape: Shape::Name(SENTINEL_SEVERITY),
    },
];

const SPLUNK: &[Field] = &[Field {
    id: "query",
    forward: "splunk::create_query",
    body: &["search", "[].body.search"],
    block: &["query"],
    shared: None,
    parts: &[],
    shape: Shape::Text,
}];

const ELASTIC: &[Field] = &[Field {
    id: "query",
    forward: "elastic::compile",
    body: &["payload.query", "query"],
    block: &["query"],
    shared: None,
    parts: &[],
    shape: Shape::Text,
}];

const DEFENDER: &[Field] = &[Field {
    id: "query",
    forward: "microsoft_defender",
    body: &[
        "queryCondition.queryText",
        "[].body.queryCondition.queryText",
    ],
    block: &["query"],
    shared: None,
    parts: &["exclusions"],
    shape: Shape::Text,
}];

const CROWDSTRIKE: &[Field] = &[
    Field {
        id: "query",
        forward: "crowdstrike::body",
        body: &["search.filter", "[].search.filter", "[].body.search.filter"],
        block: &["query"],
        shared: None,
        parts: &[],
        shape: Shape::Text,
    },
    Field {
        id: "severity",
        forward: "crowdstrike::severity",
        body: &["severity", "[].severity", "[].body.severity"],
        block: &["details", "severity"],
        shared: Some(&["response", "alert_severity"]),
        parts: &[],
        shape: Shape::Number(CROWDSTRIKE_SEVERITY),
    },
];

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
    let own = match (platform, last.as_str()) {
        (_, "autoDisabled") => Some((
            "platform_disabled",
            "the platform disabled the rule itself, which must not become `enabled: false`",
        )),
        ("microsoft_defender", "status") if top_status => Some((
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
        ("sysdig", _) => Some((
            "compiled_from_parts",
            "a Sysdig rule's condition is compiled from the block's parts and its expanded macros and lists",
        )),
        _ => None,
    };
    own.map(|(code, reason)| (code, reason.to_owned()))
}

/// The platform's fields that have a reverse mapping.
pub fn fields(platform: &str) -> &'static [Field] {
    match platform {
        "sentinel" => SENTINEL,
        "splunk" => SPLUNK,
        "elastic" => ELASTIC,
        "microsoft_defender" => DEFENDER,
        "crowdstrike" => CROWDSTRIKE,
        _ => &[],
    }
}

/// The platform's field the held `path` belongs to.
pub fn lookup(platform: &str, path: &str) -> Option<&'static Field> {
    fields(platform)
        .iter()
        .find(|field| field.body.iter().any(|pattern| matches(pattern, path)))
}

/// Whether `path` is `pattern`, where `[]` in the pattern stands for any
/// index.
pub fn matches(pattern: &str, path: &str) -> bool {
    let (Some(pattern), Some(path)) = (split(pattern, true), split(path, false)) else {
        return false;
    };
    pattern.len() == path.len()
        && pattern
            .iter()
            .zip(&path)
            .all(|(pattern, path)| match (pattern, path) {
                (Seg::AnyIndex, Seg::Index(_)) => true,
                (Seg::Key(a), Seg::Key(b)) => a == b,
                (Seg::Index(a), Seg::Index(b)) => a == b,
                _ => false,
            })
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
                    if after_dot || !matches!(segs.last(), Some(Seg::Index(_) | Seg::AnyIndex)) {
                        return None;
                    }
                } else {
                    segs.push(Seg::Key(std::mem::take(&mut key)));
                }
                after_dot = true;
            }
            '[' => {
                if !key.is_empty() {
                    segs.push(Seg::Key(std::mem::take(&mut key)));
                } else if after_dot {
                    return None;
                }
                let mut digits = String::new();
                loop {
                    match chars.next()? {
                        ']' => break,
                        d if d.is_ascii_digit() => digits.push(d),
                        _ => return None,
                    }
                }
                if digits.is_empty() {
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
                    && matches!(segs.last(), Some(Seg::Index(_) | Seg::AnyIndex))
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
        segs.push(Seg::Key(key));
    }
    Some(segs)
}

/// The member of `json` at `segs`.
pub fn json_at<'a>(json: &'a Json, segs: &[Seg]) -> Option<&'a Json> {
    let mut at = json;
    for seg in segs {
        at = match seg {
            Seg::Key(name) => at.get(name)?,
            Seg::Index(index) => at.as_array()?.get(*index)?,
            Seg::AnyIndex => return None,
        };
    }
    Some(at)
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
        let outside = |what: &str| Refusal {
            code: "outside_schema",
            reason: format!(
                "the tenant holds {what} for {}, which the platform block's schema does not take",
                self.id
            ),
        };
        match (self.shape, held) {
            (Shape::Text, Json::Str(text)) => Ok(Value::Text(text.clone())),
            (Shape::Name(names), Json::Str(text)) => names
                .iter()
                .find(|name| **name == text)
                .map(|name| Value::Text((*name).to_owned()))
                .ok_or_else(|| outside(&format!("`{text}`"))),
            (Shape::Number(table), Json::Int(number)) => table
                .iter()
                .find(|(held, _)| held == number)
                .map(|(_, name)| Value::Text((*name).to_owned()))
                .ok_or_else(|| outside(&number.to_string())),
            _ => Err(outside("a value of another type")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
            ("splunk", 1),
            ("elastic", 1),
            ("microsoft_defender", 1),
            ("crowdstrike", 2),
        ] {
            assert_eq!(fields_of(platform), fields, "{platform}");
        }
        for platform in [
            "sysdig",
            "graylog",
            "carbon_black_cloud",
            "datadog",
            "nope",
            "",
        ] {
            assert_eq!(fields_of(platform), 0, "{platform}");
        }
    }

    fn fields_of(platform: &str) -> usize {
        fields(platform).len()
    }

    #[test]
    fn a_path_finds_the_field_it_belongs_to() {
        assert_eq!(
            lookup("sentinel", "properties.query").map(|f| f.id),
            Some("query")
        );
        assert_eq!(
            lookup("sentinel", "properties.severity").map(|f| f.id),
            Some("severity")
        );
        assert_eq!(
            lookup("crowdstrike", "[0].body.severity").map(|f| f.id),
            Some("severity")
        );
        assert_eq!(
            lookup("crowdstrike", "[0].search.filter").map(|f| f.id),
            Some("query")
        );
        assert_eq!(
            lookup("splunk", "[1].body.search").map(|f| f.id),
            Some("query")
        );
        assert_eq!(
            lookup("sentinel", "properties.queryFrequency").map(|f| f.id),
            None
        );
        assert_eq!(lookup("splunk", "properties.query").map(|f| f.id), None);
        assert_eq!(lookup("nope", "properties.query").map(|f| f.id), None);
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
    fn a_status_is_an_enabled_state_only_at_the_top_of_the_body() {
        let code = |platform: &str, path: &str| unwritable(platform, path).map(|(code, _)| code);
        // Datadog's `cases[].status` is the case's severity, not whether the rule runs.
        assert_eq!(code("datadog", "cases[0].status"), None);
        assert_eq!(code("datadog", "options.status"), None);
        assert_eq!(code("datadog", "status"), Some("enabled_state"));
        assert_eq!(
            code("microsoft_defender", "status"),
            Some("platform_disabled")
        );
        assert_eq!(code("microsoft_defender", "detectionAction.status"), None);
        assert_eq!(code("exabeam", "autoDisabled"), Some("platform_disabled"));
    }
}

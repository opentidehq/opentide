//! Platform block schema metadata for editor schemas and templates: which
//! keys each block requires besides
//! what its model requires, the titles and `tide.*` keys of the shared
//! properties, and the `schema` identifiers a block offers.

use serde_json::{Value, json};

use crate::objects::platform::{PLATFORM_CONFIG_MODELS, Registered};
use crate::platforms::PlatformId;

/// The keys a platform block requires, by its key under
/// `configurations`. Not Splunk's `scheduling`: a correlation search has
/// nothing to schedule, so the model, the deployer and the template all leave
/// it optional. A key that is no built-in platform's requires `status` and
/// `query`.
pub fn required(platform: &str) -> &'static [&'static str] {
    PlatformId::parse(platform).map_or(&["status", "query"], required_by)
}

/// [`required`] for a built-in platform: a platform added to the registry
/// fails to compile here until it says what its block requires.
const fn required_by(platform: PlatformId) -> &'static [&'static str] {
    match platform {
        PlatformId::Splunk => &["status", "query"],
        PlatformId::Sentinel => &["status", "query", "scheduling", "alert"],
        PlatformId::MicrosoftDefender => &[
            "status",
            "query",
            "alert",
            "impacted_entities",
            "scheduling",
        ],
        PlatformId::SentinelOne => &["status", "condition"],
        PlatformId::Crowdstrike => &["status", "query", "details", "schedule"],
        PlatformId::Harfanglab
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender => &["status"],
        PlatformId::Exabeam => &["status", "sequences"],
        PlatformId::GoogleSecops => &["status", "events", "condition"],
        PlatformId::Datadog => &["status", "queries", "cases"],
        PlatformId::CarbonBlackCloud | PlatformId::Graylog | PlatformId::Rapid7 => {
            &["status", "query"]
        }
    }
}

/// `platform_schema_identifiers`: the `schema` identifiers a block accepts,
/// its registered one first (the default offered, which a template writes)
/// and then its earlier revisions, newest first.
pub fn schema_identifiers(entry: &Registered) -> Vec<&'static str> {
    let mut identifiers = vec![entry.schema];
    identifiers.extend(entry.earlier.iter().rev());
    identifiers
}

/// The block's root-level schema extras, `required`
/// and `property_extras` (`status`, `contributors`, `tenants` and `schema`),
/// keyed by YAML key. `schema` offers and accepts only the identifiers the
/// model registers, and `null`, which validation accepts too.
pub fn root_extras(entry: &Registered) -> Value {
    let identifiers = schema_identifiers(entry);
    let mut choices: Vec<Value> = identifiers.iter().map(|id| json!(id)).collect();
    choices.push(Value::Null);
    let platform = entry.schema.split("::").nth(1).unwrap_or(entry.key);
    json!({
        "required": required(entry.key),
        "property_extras": {
            "status": {"title": "Status of the use-case", "tide.config.statuses": true},
            "contributors": {"title": "Development Contributors"},
            "tenants": {"title": "Target Tenants", "tide.config.system.tenants": platform},
            "schema": {
                "title": "Schema identifier and version",
                "enum": choices,
                "default": identifiers.first().copied(),
            },
        },
    })
}

/// [`root_extras`] for every block, by key.
pub fn all_root_extras() -> Vec<(&'static str, Value)> {
    PLATFORM_CONFIG_MODELS
        .iter()
        .map(|entry| (entry.key, root_extras(entry)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn platform_root_extras_hold_each_platforms_keys() {
        let extras = all_root_extras();
        assert_eq!(extras.len(), crate::platforms::COUNT);
        let sentinel = &extras[0].1;
        assert_eq!(
            sentinel["required"],
            json!(["status", "query", "scheduling", "alert"])
        );
        assert_eq!(
            sentinel["property_extras"]["schema"],
            json!({
                "title": "Schema identifier and version",
                "enum": ["platform::sentinel::1.0", null],
                "default": "platform::sentinel::1.0",
            })
        );
        assert_eq!(
            sentinel["property_extras"]["tenants"]["tide.config.system.tenants"],
            "sentinel"
        );
        let carbon = extras
            .iter()
            .find(|(key, _)| *key == "carbon_black_cloud")
            .unwrap();
        assert_eq!(carbon.1["required"], json!(["status", "query"]));
        assert_eq!(
            carbon.1["property_extras"]["tenants"]["tide.config.system.tenants"],
            "carbon_black_cloud"
        );
    }

    /// Every block's required keys, one entry per platform: a Bitdefender
    /// block (a detection or a YARA rule) and a Google SecOps block (YARA-L
    /// sections) have no `query`.
    #[test]
    fn every_block_requires_its_keys() {
        let expected: &[(&str, &[&str])] = &[
            ("sentinel", &["status", "query", "scheduling", "alert"]),
            (
                "microsoft_defender",
                &[
                    "status",
                    "query",
                    "alert",
                    "impacted_entities",
                    "scheduling",
                ],
            ),
            ("splunk", &["status", "query"]),
            ("sentinel_one", &["status", "condition"]),
            ("crowdstrike", &["status", "query", "details", "schedule"]),
            ("harfanglab", &["status"]),
            ("carbon_black_cloud", &["status", "query"]),
            ("elastic", &["status"]),
            ("sysdig", &["status"]),
            ("bitdefender", &["status"]),
            ("graylog", &["status", "query"]),
            ("exabeam", &["status", "sequences"]),
            ("google_secops", &["status", "events", "condition"]),
            ("datadog", &["status", "queries", "cases"]),
            ("rapid7", &["status", "query"]),
        ];
        assert_eq!(expected.len(), crate::platforms::COUNT);
        for (key, keys) in expected {
            assert_eq!(required(key), *keys, "{key}");
        }
        // A key that is no built-in platform's (a plugin's) requires the
        // common two.
        assert_eq!(required("a_plugin"), ["status", "query"]);
    }
}

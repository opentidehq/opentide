//! What the generators draw from: real platform blocks, and the bundled
//! vocabularies' values.
//!
//! A block is the `configurations.<platform>` of a rule the repository's own
//! fixtures hold (each is valid for the models and compiles), read once and
//! kept by platform. [`vocabulary`] lists a bundled vocabulary's names.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use opentide_core::json::Json;
use opentide_schema::node;
use opentide_schema::vocab::Vocabularies;

macro_rules! fixture {
    ($path:literal) => {
        include_str!(concat!("../../../../tests/fixtures/", $path))
    };
}

/// The rule files whose `configurations` feed [`blocks`], and the template
/// rule of the `semantic` target. The template is a saved input of `semantic`:
/// its first byte is the raw mode's `\0`, which [`blocks`] skips (#3584).
const RULES: &[&str] = &[
    include_str!("../../seeds/semantic/template.yaml"),
    fixture!("bitdefender/rule-bitdefender-detection-1.0.yaml"),
    fixture!("bitdefender/rule-bitdefender-yara-1.0.yaml"),
    fixture!("datadog/rule-datadog-anomaly-1.0.yaml"),
    fixture!("datadog/rule-datadog-distinct-1.0.yaml"),
    fixture!("datadog/rule-datadog-impossible-travel-1.0.yaml"),
    fixture!("datadog/rule-datadog-minimal-1.0.yaml"),
    fixture!("datadog/rule-datadog-new-value-1.0.yaml"),
    fixture!("datadog/rule-datadog-threshold-1.0.yaml"),
    fixture!("elastic/rule-eql.yaml"),
    fixture!("elastic/rule-esql.yaml"),
    fixture!("elastic/rule-ml.yaml"),
    fixture!("elastic/rule-new-terms.yaml"),
    fixture!("elastic/rule-query.yaml"),
    fixture!("elastic/rule-template.yaml"),
    fixture!("elastic/rule-threat.yaml"),
    fixture!("elastic/rule-threshold.yaml"),
    fixture!("exabeam/rule-exabeam-sequence-1.0.yaml"),
    fixture!("exabeam/rule-exabeam-threshold-1.0.yaml"),
    fixture!("google_secops/rule-google-secops-process-1.0.yaml"),
    fixture!("google_secops/rule-google-secops-spray-1.0.yaml"),
    fixture!("graylog/rule-graylog-aggregation-1.0.yaml"),
    fixture!("graylog/rule-graylog-filter-1.1.yaml"),
    fixture!("harfanglab/harfanglab-sigma.yaml"),
    fixture!("harfanglab/harfanglab-yara-signature.yaml"),
    fixture!("harfanglab/harfanglab-yara.yaml"),
    fixture!("microsoft_defender/microsoft-defender-complete.yaml"),
    fixture!("microsoft_defender/microsoft-defender-minimal.yaml"),
    fixture!("microsoft_defender/microsoft-defender.yaml"),
    fixture!("rapid7/rule-rapid7-complete-1.0.yaml"),
    fixture!("rapid7/rule-rapid7-minimal-1.0.yaml"),
    fixture!("sysdig/rule-sysdig-1.0.yaml"),
    fixture!("sysdig/rule-sysdig-tuning-1.0.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0001-sentinel-kql.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0002-defender-kql.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0003-splunk-spl.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0004-sentinel-one-s1ql.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0005-carbon-black-lucene.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0006-crowdstrike-deploy-only.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0007-harfanglab-deploy-only.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0009-elastic-kql.yaml"),
    fixture!("tide_corpus/current/objects/rules/rule-0013-sysdig-falco.yaml"),
];

/// Every platform's blocks, by the platform's identifier.
pub fn blocks() -> &'static BTreeMap<String, Vec<Json>> {
    static BLOCKS: OnceLock<BTreeMap<String, Vec<Json>>> = OnceLock::new();
    BLOCKS.get_or_init(|| {
        let mut blocks: BTreeMap<String, Vec<Json>> = BTreeMap::new();
        for text in RULES {
            // A seed's mode byte is not YAML: with it the template never loaded, and its
            // blocks (the Splunk lookback among them) were never drawn (#3584).
            let text = text.strip_prefix('\0').unwrap_or(text);
            let Ok(document) = node::load(text) else {
                continue;
            };
            let Some(root) = document.root_node() else {
                continue;
            };
            let Json::Object(rule) = Json::from_node(root) else {
                continue;
            };
            let Some(Json::Object(configurations)) = rule.get("configurations") else {
                continue;
            };
            for (platform, block) in configurations {
                if matches!(block, Json::Object(_)) {
                    blocks
                        .entry(platform.clone())
                        .or_default()
                        .push(block.clone());
                }
            }
        }
        blocks
    })
}

/// The blocks of one platform (empty for a name that is not one).
pub fn blocks_of(platform: &str) -> &'static [Json] {
    blocks().get(platform).map_or(&[], Vec::as_slice)
}

/// The names a bundled vocabulary holds, in its order (empty when the field
/// has none).
pub fn vocabulary(field: &str) -> &'static [String] {
    static NAMES: OnceLock<BTreeMap<String, Vec<String>>> = OnceLock::new();
    let cache = NAMES.get_or_init(|| {
        let bundle = Vocabularies::bundled();
        bundle
            .fields()
            .into_iter()
            .map(|field| {
                let names = bundle
                    .get(field)
                    .map(|vocabulary| {
                        vocabulary
                            .entries
                            .values()
                            .map(|entry| entry.name.clone())
                            .collect()
                    })
                    .unwrap_or_default();
                (field.to_owned(), names)
            })
            .collect()
    });
    cache.get(field).map_or(&[], Vec::as_slice)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_built_in_platform_has_a_block() {
        for platform in opentide_schema::platforms::PLATFORMS {
            assert!(
                !blocks_of(platform.id).is_empty(),
                "no block for {}",
                platform.id
            );
        }
    }

    /// Every file of [`RULES`] gives its blocks: none is skipped for not loading, the template
    /// (a seed, behind its mode byte) included, and the template's Splunk lookback is drawn
    /// (#3584: without it, `semantic` could not find #1928).
    #[test]
    fn every_rule_file_feeds_the_pool() {
        let total: usize = blocks().values().map(Vec::len).sum();
        let mut expected = 0;
        for text in RULES {
            let text = text.strip_prefix('\0').unwrap_or(text);
            let document = node::load(text).expect("a rule file of the pool loads");
            let Json::Object(rule) = Json::from_node(document.root_node().expect("a root")) else {
                panic!("a rule file of the pool is a mapping");
            };
            let Some(Json::Object(configurations)) = rule.get("configurations") else {
                panic!("a rule file of the pool has configurations");
            };
            expected += configurations.len();
        }
        assert_eq!(total, expected);
        assert!(
            blocks_of("splunk").iter().any(|block| {
                ["scheduling", "timerange", "lookback"]
                    .iter()
                    .try_fold(block, |at, key| at.get(key))
                    .is_some()
            }),
            "no Splunk block of the pool has a lookback"
        );
    }

    #[test]
    fn the_vocabularies_the_objects_use_have_names() {
        for field in [
            "tlp",
            "impact",
            "leverage",
            "viability",
            "criticality",
            "killchain",
        ] {
            assert!(!vocabulary(field).is_empty(), "{field}");
        }
        assert!(vocabulary("no such field").is_empty());
    }

    #[test]
    fn the_blocks_of_a_platform_are_the_objects_of_the_pool() {
        for platform in opentide_schema::platforms::PLATFORMS {
            let of = blocks_of(platform.id);
            assert_eq!(Some(of), blocks().get(platform.id).map(Vec::as_slice));
            assert!(
                of.iter()
                    .all(|block| matches!(block, Json::Object(map) if !map.is_empty()))
            );
        }
        assert!(blocks_of("no such platform").is_empty());
    }
}

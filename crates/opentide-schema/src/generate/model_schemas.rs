//! The models' JSON Schemas as schemars derives them, before any of opentide's own changes: compiled
//! in as text rather than derived where they are read.
//!
//! The code schemars' derive writes to build a schema is a function for every model and field type,
//! about a tenth of the WASI language server's code, which every start of the module loads (#4263).
//! The schemas themselves are constant, so `cargo xtask codegen` derives them ([`derived`]) and
//! writes one file each under `data/catalogs/tide/models/`; a program reads those ([`schema`]), and
//! the linker drops the deriving code from it. A test here and `cargo xtask codegen --check` fail
//! when a file is not what its model derives.
//!
//! So a program must not reach a model's `JsonSchema` itself: ask here. The Python extension alone
//! still derives them, for `model_json_schema` on each of its classes.
//!
//! A new model needs its row in [`NAMES`], `text` and [`derived`], and a file for the build script
//! to find: write `{}` in it, then run `cargo xtask codegen`.
//!
//! Verus: out of scope (rule 3): a finite table, each row's file held to its model by a test

use schemars::generate::SchemaSettings;
use schemars::{JsonSchema, Schema};
use serde_json::Value;

use crate::configuration::backtest::BacktestConfiguration;
use crate::configuration::exclusions::ExclusionsConfiguration;
use crate::configuration::models::{
    BitdefenderConfiguration, CarbonBlackCloudConfiguration, CrowdstrikeConfiguration,
    DatadogConfiguration, DeploymentConfiguration, DocumentationConfiguration,
    ElasticConfiguration, ExabeamConfiguration, GoogleSecopsConfiguration, GraylogConfiguration,
    HarfangLabConfiguration, MicrosoftDefenderConfiguration, PathsConfiguration,
    PlatformConfiguration, Rapid7Configuration, SentinelConfiguration, SentinelOneConfiguration,
    SharingConfiguration, SplunkConfiguration, SysdigConfiguration, VisibilityConfig,
};
use crate::objects::objective::{ObjectiveV1_0, ObjectiveV1_1};
use crate::objects::platform::{
    BitdefenderConfig, CarbonBlackConfig, CrowdstrikeConfig, DatadogConfig, ElasticConfig,
    ExabeamConfig, GoogleSecopsConfig, GraylogConfig, HarfangLabConfig, MicrosoftDefenderConfig,
    Rapid7Config, SentinelConfig, SentinelOneConfig, SplunkConfig, SysdigConfig,
};
use crate::objects::rule::{RuleConfigurations, RuleV1_0, RuleV1_1};
use crate::objects::threat::{ThreatVectorV1_0, ThreatVectorV1_1};

/// Where the files are, relative to the repository.
pub const FOLDER: &str = "data/catalogs/tide/models";

/// Every schema's name: an object revision's identifier, `configurations` (a rule's platform
/// blocks), `platform::<id>` (one block), and a configuration file's router key.
pub const NAMES: [&str; 45] = [
    "rule::1.0",
    "rule::1.1",
    "threat::1.0",
    "threat::1.1",
    "objective::1.0",
    "objective::1.1",
    "configurations",
    "platform::sentinel",
    "platform::microsoft_defender",
    "platform::splunk",
    "platform::sentinel_one",
    "platform::crowdstrike",
    "platform::harfanglab",
    "platform::carbon_black_cloud",
    "platform::elastic",
    "platform::sysdig",
    "platform::bitdefender",
    "platform::graylog",
    "platform::exabeam",
    "platform::google_secops",
    "platform::datadog",
    "platform::rapid7",
    "paths.toml",
    "deployment.toml",
    "visibility.toml",
    "documentation.toml",
    "sharing.toml",
    "backtest.toml",
    "exclusions.toml",
    "platforms/sentinel.toml",
    "platforms/microsoft_defender.toml",
    "platforms/splunk.toml",
    "platforms/sentinel_one.toml",
    "platforms/crowdstrike.toml",
    "platforms/harfanglab.toml",
    "platforms/carbon_black_cloud.toml",
    "platforms/elastic.toml",
    "platforms/sysdig.toml",
    "platforms/bitdefender.toml",
    "platforms/graylog.toml",
    "platforms/exabeam.toml",
    "platforms/google_secops.toml",
    "platforms/datadog.toml",
    "platforms/rapid7.toml",
    "platforms/*.toml",
];

/// The file of the schema `name` under [`FOLDER`].
#[must_use]
pub fn file_name(name: &str) -> String {
    let stem = match name.strip_suffix(".toml") {
        Some(file) => format!(
            "configuration.{}",
            file.trim_end_matches("/*").replace('/', ".")
        ),
        None => name.replace("::", "."),
    };
    format!("{stem}.json")
}

/// The compiled-in text of the schema `name`, or `None` for a name not in [`NAMES`].
#[expect(
    clippy::too_many_lines,
    reason = "one row a schema: the build script reads each path as a literal"
)]
fn text(name: &str) -> Option<&'static str> {
    Some(match name {
        "rule::1.0" => opentide_dataset::text!("data/catalogs/tide/models/rule.1.0.json"),
        "rule::1.1" => opentide_dataset::text!("data/catalogs/tide/models/rule.1.1.json"),
        "threat::1.0" => opentide_dataset::text!("data/catalogs/tide/models/threat.1.0.json"),
        "threat::1.1" => opentide_dataset::text!("data/catalogs/tide/models/threat.1.1.json"),
        "objective::1.0" => opentide_dataset::text!("data/catalogs/tide/models/objective.1.0.json"),
        "objective::1.1" => opentide_dataset::text!("data/catalogs/tide/models/objective.1.1.json"),
        "configurations" => {
            opentide_dataset::text!("data/catalogs/tide/models/configurations.json")
        }
        "platform::sentinel" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.sentinel.json")
        }
        "platform::microsoft_defender" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.microsoft_defender.json")
        }
        "platform::splunk" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.splunk.json")
        }
        "platform::sentinel_one" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.sentinel_one.json")
        }
        "platform::crowdstrike" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.crowdstrike.json")
        }
        "platform::harfanglab" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.harfanglab.json")
        }
        "platform::carbon_black_cloud" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.carbon_black_cloud.json")
        }
        "platform::elastic" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.elastic.json")
        }
        "platform::sysdig" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.sysdig.json")
        }
        "platform::bitdefender" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.bitdefender.json")
        }
        "platform::graylog" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.graylog.json")
        }
        "platform::exabeam" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.exabeam.json")
        }
        "platform::google_secops" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.google_secops.json")
        }
        "platform::rapid7" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.rapid7.json")
        }
        "platform::datadog" => {
            opentide_dataset::text!("data/catalogs/tide/models/platform.datadog.json")
        }
        "paths.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.paths.json")
        }
        "deployment.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.deployment.json")
        }
        "visibility.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.visibility.json")
        }
        "documentation.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.documentation.json")
        }
        "sharing.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.sharing.json")
        }
        "backtest.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.backtest.json")
        }
        "exclusions.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.exclusions.json")
        }
        "platforms/sentinel.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.sentinel.json"
        ),
        "platforms/microsoft_defender.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.microsoft_defender.json"
        ),
        "platforms/splunk.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.platforms.splunk.json")
        }
        "platforms/sentinel_one.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.sentinel_one.json"
        ),
        "platforms/crowdstrike.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.crowdstrike.json"
        ),
        "platforms/harfanglab.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.harfanglab.json"
        ),
        "platforms/carbon_black_cloud.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.carbon_black_cloud.json"
        ),
        "platforms/elastic.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.elastic.json"
        ),
        "platforms/sysdig.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.platforms.sysdig.json")
        }
        "platforms/bitdefender.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.bitdefender.json"
        ),
        "platforms/graylog.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.graylog.json"
        ),
        "platforms/exabeam.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.exabeam.json"
        ),
        "platforms/google_secops.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.google_secops.json"
        ),
        "platforms/datadog.toml" => opentide_dataset::text!(
            "data/catalogs/tide/models/configuration.platforms.datadog.json"
        ),
        "platforms/rapid7.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.platforms.rapid7.json")
        }
        "platforms/*.toml" => {
            opentide_dataset::text!("data/catalogs/tide/models/configuration.platforms.json")
        }
        _ => return None,
    })
}

/// The schema `name`; `None` for a name not in [`NAMES`].
///
/// Read from its compiled-in text, except with the `reflect` feature (`cargo xtask codegen`), where
/// it is derived: what codegen writes follows the models, never the files its last run left.
#[must_use]
pub fn schema(name: &str) -> Option<Schema> {
    if cfg!(feature = "reflect") {
        derived(name)
    } else {
        compiled(name)
    }
}

/// The schema `name` read from its compiled-in text.
fn compiled(name: &str) -> Option<Schema> {
    let value: Value = serde_json::from_str(text(name)?).ok()?;
    Schema::try_from(value).ok()
}

/// The schema of `platform`'s rule block, as [`schema`] reads it.
#[must_use]
pub fn platform_schema(platform: &str) -> Option<Schema> {
    schema(&format!("platform::{platform}"))
}

/// The schema `name` derived from its model, which is what its file holds. Only `cargo xtask
/// codegen` (and `reflect` builds) and the tests call it: it is the code [`schema`] keeps out of a program.
#[must_use]
pub fn derived(name: &str) -> Option<Schema> {
    Some(match name {
        "rule::1.0" => derive::<RuleV1_0>(),
        "rule::1.1" => derive::<RuleV1_1>(),
        "threat::1.0" => derive::<ThreatVectorV1_0>(),
        "threat::1.1" => derive::<ThreatVectorV1_1>(),
        "objective::1.0" => derive::<ObjectiveV1_0>(),
        "objective::1.1" => derive::<ObjectiveV1_1>(),
        "configurations" => derive::<RuleConfigurations>(),
        "platform::sentinel" => derive::<SentinelConfig>(),
        "platform::microsoft_defender" => derive::<MicrosoftDefenderConfig>(),
        "platform::splunk" => derive::<SplunkConfig>(),
        "platform::sentinel_one" => derive::<SentinelOneConfig>(),
        "platform::crowdstrike" => derive::<CrowdstrikeConfig>(),
        "platform::harfanglab" => derive::<HarfangLabConfig>(),
        "platform::carbon_black_cloud" => derive::<CarbonBlackConfig>(),
        "platform::elastic" => derive::<ElasticConfig>(),
        "platform::sysdig" => derive::<SysdigConfig>(),
        "platform::bitdefender" => derive::<BitdefenderConfig>(),
        "platform::graylog" => derive::<GraylogConfig>(),
        "platform::exabeam" => derive::<ExabeamConfig>(),
        "platform::google_secops" => derive::<GoogleSecopsConfig>(),
        "platform::datadog" => derive::<DatadogConfig>(),
        "platform::rapid7" => derive::<Rapid7Config>(),
        "paths.toml" => derive::<PathsConfiguration>(),
        "deployment.toml" => derive::<DeploymentConfiguration>(),
        "visibility.toml" => derive::<VisibilityConfig>(),
        "documentation.toml" => derive::<DocumentationConfiguration>(),
        "sharing.toml" => derive::<SharingConfiguration>(),
        "backtest.toml" => derive::<BacktestConfiguration>(),
        "exclusions.toml" => derive::<ExclusionsConfiguration>(),
        "platforms/sentinel.toml" => derive::<SentinelConfiguration>(),
        "platforms/microsoft_defender.toml" => derive::<MicrosoftDefenderConfiguration>(),
        "platforms/splunk.toml" => derive::<SplunkConfiguration>(),
        "platforms/sentinel_one.toml" => derive::<SentinelOneConfiguration>(),
        "platforms/crowdstrike.toml" => derive::<CrowdstrikeConfiguration>(),
        "platforms/harfanglab.toml" => derive::<HarfangLabConfiguration>(),
        "platforms/carbon_black_cloud.toml" => derive::<CarbonBlackCloudConfiguration>(),
        "platforms/elastic.toml" => derive::<ElasticConfiguration>(),
        "platforms/sysdig.toml" => derive::<SysdigConfiguration>(),
        "platforms/bitdefender.toml" => derive::<BitdefenderConfiguration>(),
        "platforms/graylog.toml" => derive::<GraylogConfiguration>(),
        "platforms/exabeam.toml" => derive::<ExabeamConfiguration>(),
        "platforms/google_secops.toml" => derive::<GoogleSecopsConfiguration>(),
        "platforms/datadog.toml" => derive::<DatadogConfiguration>(),
        "platforms/rapid7.toml" => derive::<Rapid7Configuration>(),
        "platforms/*.toml" => derive::<PlatformConfiguration>(),
        _ => return None,
    })
}

/// The schemars schema of `T`, draft 2020-12.
fn derive<T: JsonSchema>() -> Schema {
    SchemaSettings::draft2020_12()
        .into_generator()
        .into_root_schema_for::<T>()
}

/// The text of a schema's file: indented, its keys in order, a final newline.
#[must_use]
pub fn file_text(schema: &Schema) -> String {
    let mut text = serde_json::to_string_pretty(schema).unwrap_or_default();
    text.push('\n');
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::configuration::file_keys;
    use crate::generate::workspace::{CORE_OBJECT_TYPES, identifiers_for_families};
    use crate::objects::platform::PLATFORM_CONFIG_MODELS;

    #[test]
    fn every_schema_is_the_one_its_model_derives() {
        for name in NAMES {
            assert!(
                compiled(name) == derived(name) && compiled(name).is_some(),
                "{FOLDER}/{} is not what the model derives: run `cargo xtask codegen`",
                file_name(name)
            );
            assert_eq!(
                text(name).unwrap(),
                file_text(&derived(name).unwrap()),
                "{name}"
            );
        }
        assert!(compiled("rule::9.9").is_none());
        assert!(derived("rule::9.9").is_none());
    }

    #[test]
    fn every_model_a_program_asks_for_has_a_schema() {
        let mut wanted: Vec<String> = identifiers_for_families(&CORE_OBJECT_TYPES)
            .iter()
            .map(ToString::to_string)
            .collect();
        wanted.push("configurations".to_owned());
        wanted.extend(
            PLATFORM_CONFIG_MODELS
                .iter()
                .map(|entry| format!("platform::{}", entry.key)),
        );
        wanted.extend(file_keys());
        wanted.sort();
        let mut names = NAMES.map(str::to_owned).to_vec();
        names.sort();
        assert_eq!(names, wanted);
        for entry in PLATFORM_CONFIG_MODELS {
            let schema = platform_schema(entry.key).unwrap();
            assert_eq!(schema.get("title").unwrap(), entry.model);
        }
    }

    #[test]
    fn a_schema_s_file_is_named_after_it() {
        assert_eq!(file_name("rule::1.0"), "rule.1.0.json");
        assert_eq!(file_name("configurations"), "configurations.json");
        assert_eq!(file_name("platform::sentinel"), "platform.sentinel.json");
        assert_eq!(file_name("paths.toml"), "configuration.paths.json");
        assert_eq!(
            file_name("platforms/sentinel.toml"),
            "configuration.platforms.sentinel.json"
        );
        assert_eq!(
            file_name("platforms/*.toml"),
            "configuration.platforms.json"
        );
    }
}

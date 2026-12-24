//! The language crates map a platform's name to a dialect, and `opentide-core`
//! to the kind of dataset its log sources declare. They sit below
//! `opentide-schema` in `xtask/layers.toml`, so they cannot take a
//! `PlatformId`: each matches the name as text, with a default for every other
//! platform (#1948). This test holds each map to the registry's own account
//! of what a platform checks offline, so a platform added to the registry that
//! one of them has to know about fails here instead of getting the default.

use opentide_core::datasets::DatasetKind;
use opentide_schema::platforms::PLATFORMS;

/// Whether the registry lists `language` among what the platform checks
/// offline.
fn checks(platform: &opentide_schema::platforms::Platform, language: &str) -> bool {
    platform.offline_languages.contains(&language)
}

/// A platform checked as YARA has a YARA dialect, and no other does.
#[test]
fn a_yara_dialect_belongs_to_each_platform_that_checks_yara() {
    for platform in PLATFORMS {
        assert_eq!(
            opentide_yara::Dialect::for_platform(platform.id).is_some(),
            checks(platform, "yara"),
            "{}",
            platform.id
        );
    }
}

/// A platform that checks only Lucene has the Lucene dialect of its own
/// (Carbon Black Cloud, Graylog); every platform that checks Lucene beside
/// other languages (Elastic), and every platform that does not, takes
/// Elastic's.
#[test]
fn a_lucene_dialect_of_its_own_belongs_to_each_lucene_only_platform() {
    for platform in PLATFORMS {
        let own = opentide_lucene::Dialect::for_platform(platform.id)
            != opentide_lucene::Dialect::Elastic;
        assert_eq!(
            own,
            platform.offline_languages == ["lucene"],
            "{}",
            platform.id
        );
    }
}

/// A platform that checks KQL has the KQL dialect that names it back
/// (`Dialect::platform` is `for_platform`'s inverse), and no platform that
/// does not check KQL is Defender's.
#[test]
fn each_kql_platform_has_the_dialect_that_names_it() {
    for platform in PLATFORMS {
        let dialect = opentide_kql::Dialect::for_platform(platform.id);
        if checks(platform, "kql") {
            assert_eq!(dialect.platform().as_str(), platform.id, "{}", platform.id);
        } else {
            assert_ne!(
                dialect,
                opentide_kql::Dialect::Defender,
                "{} does not check KQL",
                platform.id
            );
        }
    }
}

/// The platforms whose log sources declare datasets are the ones that check
/// KQL, SPL or ES|QL.
#[test]
fn a_dataset_kind_belongs_to_each_platform_that_checks_kql_spl_or_esql() {
    for platform in PLATFORMS {
        assert_eq!(
            DatasetKind::of_system(platform.id).is_some(),
            ["kql", "spl", "esql"]
                .iter()
                .any(|language| checks(platform, language)),
            "{}",
            platform.id
        );
    }
}

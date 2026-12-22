//! Verus: out of scope (rule 3): a match over six platforms, each arm held by a unit test
//!
//! The address a deploy derives for a rule on the platforms that keep no id in
//! deployment state (deployment-state, "Inflight id record"): what names the
//! rule on the tenant, computed from the rule and, for Splunk, the tenant.

use opentide_schema::platforms::PlatformId;

use crate::Rule;
use crate::config::Tenant;
use crate::{microsoft_defender, splunk};

/// The address a deploy to `tenant` gives `rule` on `platform`:
///
/// | `platform` | Address |
/// |---|---|
/// | `sentinel` | the analytics rule id, the rule's uuid |
/// | `microsoft_defender` | the detection-rule id ([`microsoft_defender::rule_id`]) |
/// | `splunk` | the saved-search name ([`splunk::saved_search_name`]) |
/// | `harfanglab` | a Sigma rule's id, the rule's uuid (a YARA file has none: its id is kept in state) |
/// | `carbon_black_cloud` | the IOC id, the rule's uuid |
/// | `elastic` | the `rule_id`, the rule's uuid |
///
/// `rule` is the rule as `tenant` is sent it, its `[[modifiers]]` applied
/// ([`crate::modifiers::rule_for_tenant`]): a modifier can set Splunk's
/// `correlation_search`. Only Splunk reads `tenant`
/// (`setup.enterprise_security`). The address is relative to the tenant: its
/// Sentinel workspace, Splunk app or Elastic space is not part of it. It does
/// not depend on the rule's status, so a deletion has the same one.
///
/// `None` for any other platform, for a rule with no block for this one, for a
/// rule whose uuid (for Splunk, name) is blank, and for a Splunk rule whose
/// block leaves `correlation_search` to a tenant whose `enterprise_security`
/// is not a switch, which a deploy refuses.
#[must_use]
pub fn derived_address(platform: &str, rule: &Rule, tenant: &Tenant) -> Option<String> {
    let id = PlatformId::parse(platform)?;
    let block = rule.block(platform).filter(|block| block.is_filled())?;
    let uuid = || Some(rule.uuid.clone()).filter(|uuid| !uuid.trim().is_empty());
    match id {
        PlatformId::Sentinel | PlatformId::CarbonBlackCloud | PlatformId::Elastic => uuid(),
        // A YARA file's id is HarfangLab's own, kept in state (deployment-state
        // 1.24): only a Sigma rule's id is its uuid.
        PlatformId::Harfanglab => (crate::harfanglab::Kind::of(rule)
            == Some(crate::harfanglab::Kind::Sigma))
        .then(uuid)
        .flatten(),
        PlatformId::MicrosoftDefender => uuid().map(|_| microsoft_defender::rule_id(rule)),
        PlatformId::Splunk => {
            if rule.name.trim().is_empty() {
                return None;
            }
            let correlation = splunk::correlation_search(Some(block), tenant).ok()?;
            Some(splunk::saved_search_name(&rule.name, correlation))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::Json;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
    const DERIVED: [&str; 6] = [
        "sentinel",
        "microsoft_defender",
        "splunk",
        "harfanglab",
        "carbon_black_cloud",
        "elastic",
    ];

    fn rule_of(text: &str) -> Rule {
        let document = opentide_schema::node::load(text).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    /// A rule named `name` with uuid `uuid` and a block for each of `platforms`.
    fn rule(name: &str, uuid: &str, platforms: &[&str]) -> Rule {
        let blocks: String = platforms
            .iter()
            .map(|platform| {
                // A HarfangLab block names its kind: a Sigma rule here.
                let kind = if *platform == "harfanglab" {
                    "    sigma: 'title: Loader'\n"
                } else {
                    ""
                };
                ["  ", platform, ":\n    status: STAGING\n", kind].concat()
            })
            .collect();
        rule_of(&format!(
            "name: '{name}'\nmetadata:\n  uuid: '{uuid}'\nconfigurations:\n{blocks}"
        ))
    }

    fn tenant(setup: &str) -> Tenant {
        let text = format!(r#"{{"name": "staging", "setup": {{{setup}}}}}"#);
        Tenant::from_json(&serde_json::from_str::<Json>(&text).unwrap()).unwrap()
    }

    fn address(platform: &str, rule: &Rule) -> Option<String> {
        derived_address(platform, rule, &tenant(""))
    }

    #[test]
    fn each_platform_has_its_address() {
        let rule = rule("  Loader ", &UUID.to_uppercase(), &DERIVED);
        for platform in ["sentinel", "harfanglab", "carbon_black_cloud", "elastic"] {
            assert_eq!(
                address(platform, &rule).as_deref(),
                Some(UUID),
                "{platform}"
            );
        }
        assert_eq!(
            address("microsoft_defender", &rule).unwrap(),
            format!("opentide-{UUID}")
        );
        assert_eq!(address("splunk", &rule).unwrap(), "Loader");
    }

    /// A HarfangLab YARA file's id is the platform's own, kept in state: it
    /// has no derived address. A block of neither kind has none either.
    #[test]
    fn only_a_harfanglab_sigma_rule_has_a_derived_address() {
        for (kind, expected) in [
            ("    sigma: 'title: Loader'\n", Some(UUID)),
            ("    yara: 'rule Loader { condition: true }'\n", None),
            ("", None),
        ] {
            let rule = rule_of(&format!(
                "name: Loader\nmetadata:\n  uuid: {UUID}\nconfigurations:\n  harfanglab:\n    \
                 status: STAGING\n{kind}"
            ));
            assert_eq!(address("harfanglab", &rule).as_deref(), expected, "{kind}");
        }
    }

    #[test]
    fn a_splunk_correlation_search_is_named_as_one() {
        let inherits = rule("Loader", UUID, &["splunk"]);
        let es = tenant(r#""enterprise_security": true"#);
        assert_eq!(
            derived_address("splunk", &inherits, &es).unwrap(),
            "Loader - Rule"
        );
        // The block's own switch wins over the tenant's, either way.
        for (set, setup, name) in [
            (true, "", "Loader - Rule"),
            (false, r#""enterprise_security": true"#, "Loader"),
            (false, r#""enterprise_security": "yes""#, "Loader"),
        ] {
            let rule = rule_of(&format!(
                "name: Loader\nmetadata:\n  uuid: {UUID}\nconfigurations:\n  splunk:\n    \
                 correlation_search: {set}\n"
            ));
            let got = derived_address("splunk", &rule, &tenant(setup));
            assert_eq!(got.as_deref(), Some(name), "{set} {setup}");
        }
        let unreadable = tenant(r#""enterprise_security": "yes""#);
        assert_eq!(derived_address("splunk", &inherits, &unreadable), None);
    }

    #[test]
    fn another_platform_or_a_missing_block_has_no_address() {
        let every = rule("Loader", UUID, &["crowdstrike", "sentinel_one", "a_plugin"]);
        for platform in ["crowdstrike", "sentinel_one", "a_plugin", "unknown", ""] {
            assert_eq!(address(platform, &every), None, "{platform}");
        }
        let none = rule("Loader", UUID, &["crowdstrike"]);
        for platform in DERIVED {
            assert_eq!(address(platform, &none), None, "{platform}");
        }
        let empty = rule_of(&format!(
            "name: Loader\nmetadata:\n  uuid: {UUID}\nconfigurations:\n  sentinel:\n"
        ));
        assert_eq!(address("sentinel", &empty), None);
    }

    #[test]
    fn a_blank_address_is_none() {
        let blank = rule(" ", " ", &DERIVED);
        for platform in DERIVED {
            assert_eq!(address(platform, &blank), None, "{platform}");
        }
    }
}

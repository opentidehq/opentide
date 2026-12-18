//! The base of a changed rule (`specs/backtest.md`, Adopting the gate,
//! Execution plans): whether the change left what the deploy sends a tenant
//! alone, and which base a run measures.

use opentide_compile::{Json, Rule, modifiers};
use opentide_schema::platforms::PlatformKey;

/// The block of `rule` as the deploy sends it to `tenant`, after the platform's
/// `[[modifiers]]`; `None` when the rule has no block for the platform or a
/// modifier cannot apply (which the head reports on its own).
pub fn sent_block(
    modifiers: &modifiers::Modifiers,
    key: &PlatformKey,
    rule: &Rule,
    tenant: &str,
) -> Option<Json> {
    let sent = modifiers::rule_for_tenant(modifiers, key, rule, tenant).ok()?;
    sent.block(key.as_str()).cloned()
}

/// Whether the block and query text the deploy would send `tenant` are
/// byte-identical on the base and the head: the tenant's result is then
/// `skipped` (`unchanged`) and no query is sent. The check is on the text
/// (`specs/backtest.md`, 4.6): a query that differs by one blank is a change,
/// and a block the base does not have is one too.
pub fn unchanged(
    modifiers: &modifiers::Modifiers,
    key: &PlatformKey,
    head: &Rule,
    base: &Rule,
    tenant: &str,
) -> bool {
    match (
        sent_block(modifiers, key, head, tenant),
        sent_block(modifiers, key, base, tenant),
    ) {
        (Some(head), Some(base)) => head.to_compact() == base.to_compact(),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_schema::configuration::modifiers::{Scope, read};
    use opentide_schema::platforms::PlatformId;

    fn rule(block: &str) -> Rule {
        let text = format!(
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8047-000000000001\nconfigurations:\n  sentinel:\n{block}"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    fn none() -> modifiers::Modifiers {
        modifiers::Modifiers::default()
    }

    fn key() -> PlatformKey {
        PlatformKey::from(PlatformId::Sentinel)
    }

    const BLOCK: &str = "    status: PRODUCTION\n    query: |\n      SecurityEvent\n      | where EventID == 4688\n";

    #[test]
    fn a_block_with_the_same_text_is_unchanged() {
        assert!(unchanged(
            &none(),
            &key(),
            &rule(BLOCK),
            &rule(BLOCK),
            "prod"
        ));
    }

    /// The check is bytes: one blank in the query is a change.
    #[test]
    fn one_blank_in_the_query_is_a_change() {
        let spaced = BLOCK.replace("EventID ==", "EventID  ==");
        assert!(!unchanged(
            &none(),
            &key(),
            &rule(&spaced),
            &rule(BLOCK),
            "prod"
        ));
        let trailing = BLOCK.replace("4688\n", "4688 \n");
        assert!(!unchanged(
            &none(),
            &key(),
            &rule(&trailing),
            &rule(BLOCK),
            "prod"
        ));
    }

    #[test]
    fn a_changed_key_of_the_block_is_a_change() {
        let staged = BLOCK.replace("PRODUCTION", "STAGING");
        assert!(!unchanged(
            &none(),
            &key(),
            &rule(&staged),
            &rule(BLOCK),
            "prod"
        ));
    }

    /// What is outside the block (a description, a tag) is not compared.
    #[test]
    fn a_change_outside_the_block_is_not_one() {
        let head = rule(BLOCK);
        let mut other = rule(BLOCK);
        other.name = "Another name".into();
        assert!(unchanged(&none(), &key(), &head, &other, "prod"));
    }

    #[test]
    fn a_block_the_base_does_not_have_is_a_change() {
        let base = {
            let document = opentide_schema::node::load(
                "name: R\nconfigurations:\n  splunk:\n    status: PRODUCTION\n",
            )
            .unwrap();
            Rule::new(document.root_node().unwrap(), None)
        };
        assert!(!unchanged(&none(), &key(), &rule(BLOCK), &base, "prod"));
        assert!(!unchanged(&none(), &key(), &base, &rule(BLOCK), "prod"));
    }

    /// The comparison is of what this tenant is sent: a modifier that makes
    /// two different blocks the same for `lab` makes them unchanged there only.
    #[test]
    fn the_comparison_is_per_tenant() {
        let json: Json = serde_json::from_str(
            r#"[{"conditions": {"tenants": ["lab"]}, "set": {"query": "SecurityEvent"}}]"#,
        )
        .unwrap();
        let (read, findings) = read(
            &json,
            Scope {
                platform: Some(PlatformId::Sentinel),
                ..Scope::default()
            },
        );
        assert!(findings.is_empty(), "{findings:?}");
        let modifiers = modifiers::Modifiers::new(read);
        let other = BLOCK.replace("4688", "4689");
        assert!(unchanged(
            &modifiers,
            &key(),
            &rule(BLOCK),
            &rule(&other),
            "lab"
        ));
        assert!(!unchanged(
            &modifiers,
            &key(),
            &rule(BLOCK),
            &rule(&other),
            "prod"
        ));
    }
}

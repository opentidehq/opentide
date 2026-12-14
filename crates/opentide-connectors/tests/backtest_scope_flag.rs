//! Which platforms' backtesters count the sources a rule's block names
//! (`Backtester::counts_scope_source`): Elastic and Graylog, and no other. The
//! default is held too, so a platform that has not said it reads a scope is
//! never sent one.

use opentide_connectors::builtin;

#[test]
fn only_elastic_and_graylog_count_a_scope_and_every_other_platform_does_not() {
    let registry = builtin();
    let ids = registry.ids();
    assert!(ids.len() >= 14, "{ids:?}");
    for id in ids {
        let platform = registry.get(id).unwrap();
        let counts = platform
            .backtester()
            .is_some_and(|backtester| backtester.counts_scope_source());
        assert_eq!(counts, matches!(id, "elastic" | "graylog"), "{id}");
    }
}

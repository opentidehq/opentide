//! The trees of a few queries, as snapshots: what a contract fixes of the grammar's shape.

#[test]
fn trees() {
    for (name, query) in [
        (
            "rule",
            "from(event_type = ingress_auth)\nwhere(result ISTARTS-WITH \"FAILED\" AND service = \"VPN\")",
        ),
        (
            "search",
            "where(a, b NOT IN [x] OR NOT (c/ d)) groupby(e) calculate(unique:f) having(unique:f > 20)",
        ),
        ("broken", "where(a = ) groupby("),
    ] {
        insta::assert_snapshot!(name, opentide_leql::debug_tree(query));
    }
}

//! The checks inside the subqueries of `fork`, `partition`, `mv-apply` and
//! `facet` (#4774): a fault is reported there as in a plain query, and what a
//! plain query does not report is not reported there either.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::codes;
use opentide_kql::{Dialect, analyze};

/// `stages` over the rows of `table`, in every form that takes a subquery.
fn nested(table: &str, stages: &str) -> Vec<String> {
    vec![
        format!("{table} | fork ({stages}) (count)"),
        format!("{table} | fork (count) named = ({stages})"),
        format!("{table} | partition by {{KEY}} ({stages})"),
        format!("{table} | partition hint.strategy=native by {{KEY}} ({stages})"),
        format!("{table} | partition by {{KEY}} {{ {table} | {stages} }}"),
        format!("{table} | mv-apply item = dynamic([1, 2]) on ({stages})"),
        format!("{table} | facet by {{KEY}} with ({stages})"),
        format!("{table} | fork (fork ({stages}) (count)) (count)"),
        format!("{table} | partition by {{KEY}} (mv-apply item = dynamic([1]) on ({stages}))"),
        format!("let rows = {table} | fork ({stages}) (count); rows"),
        format!("union ({table} | fork ({stages}) (count)), Heartbeat"),
    ]
    .into_iter()
    .map(|query| {
        let key = if table.starts_with("_Im") {
            "SrcIpAddr"
        } else {
            "Account"
        };
        query.replace("{KEY}", key)
    })
    .collect()
}

/// Each finding of `query`: its code, and the text it stands on.
fn found(query: &str) -> Vec<(String, String)> {
    analyze(query, Dialect::Sentinel)
        .diagnostics
        .into_iter()
        .map(|d| {
            let at = |p: opentide_core::Position| usize::try_from(p.character).unwrap();
            let text = query.get(at(d.range.start)..at(d.range.end)).unwrap();
            (d.code, text.to_owned())
        })
        .collect()
}

#[test]
fn a_fault_is_reported_in_every_nested_form_as_in_a_plain_query() {
    for (code, table, stages, at) in [
        (
            codes::KQL_WHERE_NOT_FIRST,
            "SecurityEvent",
            "sort by TimeGenerated | where EventID == 1",
            "where EventID == 1",
        ),
        (
            codes::KQL_JOIN_SUMMARIZE_BEFORE_PROJECT,
            "SecurityEvent",
            "join kind=inner (SigninLogs) on $left.Account == $right.UserPrincipalName | project Account",
            "join kind=inner (SigninLogs) on $left.Account == $right.UserPrincipalName",
        ),
        (
            codes::KQL_UNKNOWN_COLUMN,
            "SecurityEvent",
            "where Acount == \"a\"",
            "Acount",
        ),
        (
            codes::KQL_TYPE_MISMATCH,
            "SecurityEvent",
            "where EventID has \"a\"",
            "has",
        ),
        (
            codes::KQL_UNKNOWN_VALUE,
            "_Im_NetworkSession",
            "where EventResult == \"Sucess\"",
            "\"Sucess\"",
        ),
    ] {
        let expected = vec![(code.to_owned(), at.to_owned())];
        assert_eq!(found(&format!("{table} | {stages}")), expected);
        for query in nested(table, stages) {
            assert_eq!(found(&query), expected, "{query}");
        }
    }
}

#[test]
fn a_sound_subquery_has_no_finding() {
    for stages in [
        // The key, the table's columns, and what the subquery makes.
        "where EventID == 4625 | extend Name = tolower(Account) | where Name has \"a\"",
        "summarize Failures = count() by Account | where Failures > 5",
        // The rows picked first, then a question about them: a filter moved
        // before `top` asks another one.
        "top 1 by TimeGenerated desc | where EventID == 4625",
        "take 10 | where EventID == 4625",
        "order by TimeGenerated asc | serialize | extend Before = prev(EventID) | where Before == 4625",
    ] {
        for query in nested("SecurityEvent", stages) {
            assert_eq!(found(&query), [], "{query}");
        }
    }
    for query in [
        // A braced query reads its own table, and the key as a value.
        "SecurityEvent | partition hint.strategy=legacy by IpAddress { SigninLogs | where IPAddress == IpAddress }",
        "range x from 1 to 2 step 1 | partition hint.strategy=legacy by x { SecurityEvent | where x == EventID }",
        "range x from 1 to 3 step 1 | partition by x { print y = x }",
        "SecurityEvent | partition by Computer { SigninLogs | where Identity == toscalar(Computer) }",
        // What `mv-apply` expands is a column of its subquery.
        "SecurityEvent | mv-apply item = dynamic([1, 2]) to typeof(long) on (where item == 1)",
        "SecurityEvent | mv-apply with_itemindex=i item = dynamic([1, 2]) on (where i > 0 | sort by i)",
        "SecurityEvent | extend Extra = 1 | fork (where Extra == 1) (count)",
        "AuditLogs | mv-apply Target = TargetResources on (where Target.type == \"User\" | extend Upn = tostring(Target.userPrincipalName)) | where Upn has \"a\"",
        // Nothing is known of the columns after a `fork` or a `partition`.
        "SecurityEvent | partition by Account (summarize Total = count()) | where Total > 1",
        // The columns of an open source stay open inside.
        "SecurityEvent | evaluate pivot(Account) | partition by Acount (where Anything == 1)",
    ] {
        assert_eq!(found(query), [], "{query}");
    }
}

/// The filter-first advice is about the source's rows: an operator before the
/// `fork` has read them all already, or filtered them.
#[test]
fn a_filter_is_first_only_over_the_rows_of_the_source() {
    for query in [
        "SecurityEvent | where EventID == 1 | fork (sort by TimeGenerated | where Account == \"a\") (count)",
        "SecurityEvent | summarize Total = count() by Account | fork (sort by Total | where Account == \"a\") (count)",
        "print a = 1 | fork (sort by a | where a == 1) (count)",
    ] {
        assert_eq!(found(query), [], "{query}");
    }
}

#[test]
fn the_message_names_the_place() {
    let query = "SecurityEvent | fork (sort by TimeGenerated | where EventID == 1) (count)";
    let found = analyze(query, Dialect::Sentinel).diagnostics;
    assert!(
        found[0]
            .message
            .starts_with("`where` is not the first operator of its subquery; filter before later"),
        "{found:?}"
    );
}

/// `prev()` and its like need the rows in order, and all of them.
#[test]
fn a_filter_on_the_rows_order_is_not_moved() {
    for stages in [
        "sort by TimeGenerated asc | where EventID == 4625 and prev(EventID) == 4624",
        "sort by TimeGenerated asc | where next(EventID) == 4624",
        "sort by TimeGenerated asc | where row_number() == 1",
        "sort by TimeGenerated asc | extend p = prev(EventID) | where EventID == 4625 | where p == 4624",
        "serialize n = row_number() | where EventID == 4625",
        "sort by TimeGenerated asc | where row_cumsum(EventID) > 1",
        "sort by TimeGenerated asc | scan with (step s: EventID == 1;) | where EventID == 1",
    ] {
        assert_eq!(found(&format!("SecurityEvent | {stages}")), [], "{stages}");
        for query in nested("SecurityEvent", stages) {
            assert_eq!(found(&query), [], "{query}");
        }
    }
    // A call after the filter reads the rows it left.
    let query =
        "SecurityEvent | sort by TimeGenerated asc | where EventID == 1 | extend m = prev(EventID)";
    assert_eq!(found(query).len(), 1);
}

/// A plain query's filter after an operator that picks rows is not one to
/// move first either.
#[test]
fn a_filter_on_the_rows_picked_is_not_moved() {
    for picks in [
        "take 5",
        "limit 5",
        "top 5 by TimeGenerated",
        "sample 5",
        "sort by TimeGenerated | take 5",
    ] {
        let query = format!("SecurityEvent | {picks} | where EventID == 1");
        assert_eq!(found(&query), [], "{query}");
    }
    let query = "SecurityEvent | sort by TimeGenerated | where EventID == 1 | take 5";
    assert_eq!(found(query).len(), 1);
}

#[test]
fn the_keys_of_partition_and_facet_are_columns() {
    for query in [
        "SecurityEvent | partition by Acount (take 1)",
        "SecurityEvent | facet by Account, Acount",
        "SecurityEvent | facet by Acount with take 1",
        "SecurityEvent | facet by Account with where Acount == \"a\"",
    ] {
        assert_eq!(
            found(query),
            [(codes::KQL_UNKNOWN_COLUMN.to_owned(), "Acount".to_owned())],
            "{query}"
        );
    }
}

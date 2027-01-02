//! A module as text, and what an author has to know of it: `opentide_lower::explain`.

use std::fmt::Write as _;

use opentide_kql::Dialect;
use opentide_lower::explain::{notes, text};
use opentide_lower::kql;
use opentide_mir::Checked;

fn module(query: &str) -> Checked {
    kql::lower(query, Dialect::Sentinel)
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .module
}

/// One query for each thing the text says in its own way.
#[test]
fn a_query_as_text() {
    let mut page = String::new();
    for query in [
        "T | where a > 1 | project a, b = a + 1",
        "T | where s startswith 'svc-' and s !startswith_cs 'x' or not(s has 'y' and n != 2)",
        "T | where d has 'word' or d has_cs 'word' or d contains '4624'",
        "search 'word'",
        "T | where * !startswith 'svc-' and * has '4624'",
        "T | where s in~ ('aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa', 'bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb', \
         'cccccccccccccccccccccccccccccc')",
        "T | where s !in ('a', 'b') and s matches regex 'x.*'",
        "T | summarize n = count(), ips = make_set(ip) by user, bin(t, 5m) | where n > 10",
        "T | summarize count()",
        "T | extend r = geo_info_from_ip_address('1.1.1.1'), k = iff(a == 1, 'x', 'y')",
        "T | top 5 by a",
        "T | take 5",
        "T | join kind=leftanti (U | where b == 2) on a",
        "union T, U | where a == 1",
        "let u = T | where a == 1; u | join kind=inner u on a",
    ] {
        let _ = writeln!(page, "## {query}\n{}", text(module(query).json()));
    }
    insta::with_settings!({ snapshot_path => "snapshots", prepend_module_to_snapshot => false, omit_expression => true }, {
        insta::assert_snapshot!("explain", page);
    });
}

/// What a test says beside its values is never lost where the values are many.
#[test]
fn a_long_list_keeps_its_options() {
    let long: Vec<String> = (0..40).map(|n| format!("'value-{n}'")).collect();
    let page = text(module(&format!("T | where s !in~ ({})", long.join(", "))).json());
    let line = page.lines().find(|line| line.contains("is not any of"));
    assert!(line.is_some_and(|line| line.contains("any case")), "{page}");
    assert!(
        page.lines().all(|line| line.chars().count() < 120),
        "{page}"
    );
}

/// A column as it stands is named as any other column.
#[test]
fn a_held_column_has_its_name() {
    let module = opentide_mir::read(
        r#"{"mir":"1.0","language":"test","profile":"test/1","plans":{"main":{"node":"map","input":{"node":"source","name":"events"},"set":[["n",{"call":"size","args":[{"held":"d"}]}]]}},"alert":null}"#,
    )
    .unwrap();
    let page = text(module.json());
    assert!(page.contains("size(d)"), "{page}");
}

#[test]
fn the_notes_say_what_the_query_does_not() {
    let query = "T | summarize ips = make_set(ip) by u | extend r = geo_info_from_ip_address(u)";
    let found = notes(module(query).json());
    assert_eq!(found.closed.len(), 1);
    assert_eq!(found.closed[0].name, "geo_info_from_ip_address");
    assert_eq!(found.closed[0].why, "closed");
    assert!(!found.closed[0].conversion);
    let (from, to) = found.closed[0].at.unwrap_or_default();
    assert_eq!(query.get(from..to), Some("geo_info_from_ip_address(u)"));
    assert_eq!(found.added.len(), 1);
    assert_eq!(found.added[0].of, "set max");
    assert_eq!(found.added[0].value, "1048576");
    assert_eq!(found.added[0].from, "default");

    let plain = notes(module("T | where a == 1").json());
    assert_eq!(plain.open, []);
    let closed: Vec<_> = plain
        .closed
        .iter()
        .map(|of| (&*of.name, of.conversion))
        .collect();
    assert_eq!(closed, [("tolong", true)]);
    assert_eq!(plain.added, []);
}

/// A stage nobody can compute is named before what it reads.
#[test]
fn a_box_is_named_before_its_inputs() {
    let page = text(module("T | invoke mystage()").json());
    let named = page.find("mystage").expect("the box has its name");
    let input = page.find("rows of T").expect("the box has its input");
    assert!(named < input, "{page}");
}

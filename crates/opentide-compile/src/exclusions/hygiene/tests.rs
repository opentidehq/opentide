use super::*;

fn today() -> Date {
    jiff::civil::date(2027, 1, 10)
}

fn held(name: &str, expires: Option<&str>, content: &str) -> Applied {
    applied(vec![Compiled {
        name: name.to_owned(),
        expires: expires.map(str::to_owned),
        content: content.to_owned(),
        workspace: false,
    }])
    .remove(0)
}

#[test]
fn an_unchanged_record_is_not_stale_and_a_new_expiry_is_no_difference() {
    let recorded = [held("a", Some("2027-01-09"), "x"), held("b", None, "y")];
    let renewed = [held("a", Some("2028-01-01"), "x"), held("b", None, "y")];
    assert_eq!(differences(&recorded, &recorded, today()), []);
    assert_eq!(differences(&recorded, &renewed, today()), []);
}

#[test]
fn each_way_a_record_differs_is_named() {
    let recorded = [
        held("deleted", Some("2027-01-10"), "x"),
        held("edited", Some("2028-01-01"), "x"),
        held("ran-out", Some("2027-01-09"), "x"),
    ];
    let now = [
        held("edited", Some("2028-01-01"), "z"),
        held("new", None, "y"),
    ];
    assert_eq!(
        differences(&recorded, &now, today()),
        [
            ("deleted".to_owned(), Change::Removed),
            ("edited".to_owned(), Change::Changed),
            ("new".to_owned(), Change::Added),
            ("ran-out".to_owned(), Change::Expired),
        ]
    );
    // With no record at all, every applicable entry is new.
    assert_eq!(
        differences(&[], &now, today()),
        [
            ("edited".to_owned(), Change::Added),
            ("new".to_owned(), Change::Added)
        ]
    );
}

#[test]
fn entries_are_warned_about_by_owner_at_the_edges_of_each_window() {
    let entry = |owner: &str, name: &str, expires: Option<&str>| Entry {
        owner: owner.to_owned(),
        expires: expires.map(str::to_owned),
        name: name.to_owned(),
        rule: None,
        platform: None,
    };
    let found = warned(
        vec![
            entry("soc", "last-day", Some("2027-01-10")),
            entry("blue", "edge", Some("2027-01-24")),
            entry("soc", "later", Some("2027-01-25")),
            entry("soc", "gone", Some("2027-01-09")),
            entry("soc", "a-year", Some("2028-01-10")),
            entry("soc", "too-long", Some("2028-01-11")),
            entry("soc", "forever", None),
        ],
        today(),
        Settings::default(),
    );
    let names = |entries: &[Entry]| {
        entries
            .iter()
            .map(|entry| format!("{}/{}", entry.owner, entry.name))
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&found.expiring), ["blue/edge", "soc/last-day"]);
    assert_eq!(names(&found.expired), ["soc/gone"]);
    assert_eq!(names(&found.over_lifetime), ["soc/too-long"]);
}

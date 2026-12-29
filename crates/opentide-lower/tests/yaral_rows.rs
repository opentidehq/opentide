//! YARA-L: what a variable holds when conditions say that variables are equal, how deep a
//! comparison reads, and what a grouped field of a search stands for.

use opentide_lower::yaral::lower;

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered = lower(query).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// A module without where its parts are, which depends on how the query is written.
fn without_places(module: &str) -> String {
    let mut out = String::new();
    let mut rest = module;
    while let Some(start) = rest.find("\"at\":[") {
        out.push_str(&rest[..start]);
        let end = rest[start..]
            .find(']')
            .map_or(rest.len(), |end| start + end + 1);
        rest = &rest[end..];
    }
    out + rest
}

/// Every order of some lines.
fn orders(lines: &[&str]) -> Vec<Vec<String>> {
    if lines.len() <= 1 {
        return vec![lines.iter().map(|&line| line.to_owned()).collect()];
    }
    let mut all = Vec::new();
    for (n, first) in lines.iter().enumerate() {
        let mut rest = lines.to_vec();
        rest.remove(n);
        for mut order in orders(&rest) {
            order.insert(0, (*first).to_owned());
            all.push(order);
        }
    }
    all
}

/// Variables that a condition says are equal have one type and one zero value, whichever line comes
/// first: a copy of a variable that a later line defines is what that line makes it.
#[test]
fn variables_that_are_equal_have_the_same_type_in_any_order_of_the_lines() {
    let chains = [
        // A number, copied twice, and tested as a number.
        (
            [
                "$a.metadata.event_type = \"A\"",
                "$x = $a.principal.port",
                "$y = $x",
                "$z = $y",
            ],
            "$z > 5",
        ),
        // A text, copied twice, and tested as a text.
        (
            [
                "$a.metadata.event_type = \"A\"",
                "$x = $a.principal.hostname",
                "$y = $x",
                "$z = $y",
            ],
            "$z != \"h\"",
        ),
    ];
    for (lines, last) in chains {
        let mut modules = std::collections::BTreeSet::new();
        for order in orders(&lines) {
            let query = format!(
                "rule r {{ events: {}\n{last} match: $z by 5m condition: $a }}",
                order.join("\n")
            );
            modules.insert(without_places(&module(&query)));
        }
        assert_eq!(modules.len(), 1, "{lines:?} {last}");
    }
}

/// How many levels of calls a comparison reads: `inner` stands under `calls` calls of `math.abs`.
fn nested(calls: usize, inner: &str) -> String {
    format!("{}{inner}{}", "math.abs(".repeat(calls), ")".repeat(calls))
}

/// A rule that has one condition on an event beside its type.
fn rule(condition: &str) -> String {
    format!(
        "rule r {{ meta: a = \"b\" events: $e.metadata.event_type = \"X\" {condition} condition: $e }}"
    )
}

/// Every level of an expression is one deeper than what it is in; one that stands past ten is a box
/// of its text. A comparison reads each of its sides, and a test of a list its value, a level down.
#[test]
fn a_comparison_reads_nine_calls_and_the_ninth_is_a_box() {
    let port = "$e.principal.port";
    let name = |calls: usize| {
        format!(
            "{}$e.principal.hostname{}",
            "strings.to_lower(".repeat(calls),
            ")".repeat(calls)
        )
    };
    let forms: [(&str, &dyn Fn(usize) -> String); 4] = [
        ("the right side", &|n| {
            format!("$e.network.sent_bytes = {}", nested(n, port))
        }),
        ("the left side", &|n| format!("{} = 5", nested(n, port))),
        ("a regular expression", &|n| format!("{} = /a.*/", name(n))),
        ("a list", &|n| format!("{} in %hosts", name(n))),
    ];
    for (label, condition) in forms {
        let boxed = |n: usize| module(&rule(&condition(n))).contains("\"box\":\"");
        assert!(!boxed(8), "{label}: 8 calls");
        assert!(boxed(9), "{label}: 9 calls");
    }
}

/// A grouped field of a search is any of the fields it stands for: `user` is nine.
#[test]
fn the_user_of_a_search_is_any_of_nine_fields() {
    let made = module("user = \"bob\"");
    assert!(!made.contains("\"box\":\""), "{made}");
    // One of them is under a list, which is read where it is.
    assert!(made.contains("[\"about\",{\"call\":\"coalesce\""), "{made}");
    for field in [
        "observer.user.userid",
        "principal.user.user_display_name",
        "principal.user.userid",
        "principal.user.windows_sid",
        "src.user.userid",
        "target.user.user_display_name",
        "target.user.userid",
        "target.user.windows_sid",
    ] {
        let read = format!("[\"{field}\",{{\"call\":\"coalesce\"");
        assert!(made.contains(&read), "{field}: {made}");
    }
}

/// A row sent to a table with no column is the rows as they are, written; one with columns is
/// written with them, and the columns are taken off again.
#[test]
fn a_row_written_with_no_column_is_written_as_it_is() {
    let query =
        |args: &str| format!("metadata.event_type = \"A\"\nexport:\n  %out.write_row({args})");
    let bare = module(&query(""));
    assert!(bare.contains("\"node\":\"write\""), "{bare}");
    assert!(!bare.contains("\"drop\""), "{bare}");
    let with = module(&query("user: principal.hostname"));
    assert!(with.contains("\"node\":\"write\""), "{with}");
    assert!(with.contains("\"drop\":[\"%out.user\"]"), "{with}");
}

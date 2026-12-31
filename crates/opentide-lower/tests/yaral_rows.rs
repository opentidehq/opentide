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
    let mut parts = module.split("\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        out.push_str(part.split_once(']').map_or("", |(_, after)| after));
    }
    out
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

/// Each grouped field of a search is that many fields, as the search syntax reference lists them.
#[test]
fn a_grouped_field_of_a_search_is_every_field_the_reference_lists() {
    let words = [
        ("domain", 10),
        ("email", 6),
        ("file_path", 6),
        ("hash", 13),
        ("hostname", 8),
        ("ip", 11),
        ("namespace", 3),
        ("process_id", 8),
        ("user", 9),
    ];
    for (word, fields) in words {
        let made = module(&format!("{word} = \"x\""));
        assert!(!made.contains("\"box\":\""), "{word}: {made}");
        assert_eq!(
            made.matches("\"values\":[{\"const\":\"x\"").count(),
            fields,
            "{word}"
        );
    }
}

/// What a condition says of a variable that is no definition of it: an event variable, an
/// outcome, a text, or the variable itself in what it is set to. None of them gives the variable a
/// value of a column.
#[test]
fn a_condition_that_names_a_variable_is_no_definition_unless_it_gives_a_value() {
    let rule = |events: &str, rest: &str| {
        format!(
            "rule r {{ events: $e.metadata.event_type = \"X\"\n{events} {rest} condition: $e }}"
        )
    };
    for (events, rest) in [
        ("$e = $e.principal.hostname", ""),
        (
            "$o = $e.principal.hostname",
            "match: $o by 5m outcome: $o = count($e.metadata.id)",
        ),
        ("$h = \"x\"", "match: $h by 5m"),
        ("$h = strings.to_lower($h)", "match: $h by 5m"),
    ] {
        let made = module(&rule(events, rest));
        assert!(!made.contains("$ph."), "{events}: {made}");
    }
}

/// A condition of two variables that two events define is a key of the join of those events, and so
/// is one of a variable and a field of the other.
#[test]
fn a_condition_that_reads_a_variable_of_each_event_is_a_join() {
    let rule = |condition: &str| {
        format!(
            "rule r {{ events: $a.metadata.event_type = \"A\"\n$b.metadata.event_type = \"B\"\n$x = $a.principal.hostname\n$y = $b.principal.hostname\n{condition}\n match: $x by 5m condition: $a and $b }}"
        )
    };
    for condition in [
        "strings.to_lower($x) = strings.to_lower($y)",
        "strings.to_lower($a.target.hostname) = strings.to_lower($y)",
    ] {
        let made = module(&rule(condition));
        assert!(
            made.contains("\"on\":[[{\"call\":\"lower\""),
            "{condition}: {made}"
        );
    }
}

/// How many filters a module has.
fn filters(module: &str) -> usize {
    module.matches("\"node\":\"filter\"").count()
}

/// A variable that is equal to a text or a number is also what that says: a condition of a variable
/// and a literal is a test, and is no definition, whichever line of the variable's definitions it is
/// beside; nor is `$h = f($h)`. All of them have the filter of the event type, the filter that the
/// condition makes and the one that tells the zero value of the variable from a value.
#[test]
fn a_variable_that_is_equal_to_a_literal_or_to_itself_is_still_defined_by_its_field() {
    let rule = |events: &str| {
        format!(
            "rule r {{ events: $e.metadata.event_type = \"X\"\n{events} match: $v by 5m condition: $e }}"
        )
    };
    for events in [
        "$v = 5\n$v = $e.principal.port",
        "$v = $e.principal.port\n$v = 5",
        "$v = \"x\"\n$v = $e.principal.hostname",
        "$v = $e.principal.hostname\n$v = \"x\"",
        "$v = strings.to_lower($v)\n$v = $e.principal.hostname",
        "$v = $e.principal.hostname\n$v = strings.to_lower($v)",
    ] {
        let made = module(&rule(events));
        assert_eq!(filters(&made), 3, "{events}: {made}");
    }
}

/// What a variable holds, its type and its zero value, is the same for those that conditions say
/// are equal, whichever way round they are written: the zero value of the last is not one of its
/// values, so it has a filter that leaves that out.
#[test]
fn a_variable_copied_from_a_later_line_has_the_zero_value_of_what_it_ends_in() {
    let rule = |events: &str| {
        format!(
            "rule r {{ events: $e.metadata.event_type = \"X\"\n{events} match: $z by 5m condition: $e }}"
        )
    };
    for events in [
        "$z = $y\n$y = $x\n$x = $e.metadata.event_type\n$z < \"USER_LOGIN\"",
        "$z = $y\n$y = $x\n$x = $e.principal.port\n$z > 5",
        "$z = $y\n$y = $x\n$x = $e.principal.port\n$x = $e.target.port\n$z > 5",
        "$z = $y\n$y = $x\n$x = $e.principal.hostname\n$x = strings.to_lower($e.target.hostname)\n$z != \"a\"",
        "$z = $y\n$y = $x\n$x = strings.to_lower($e.target.hostname)\n$x = $e.principal.hostname\n$z != \"a\"",
    ] {
        let made = module(&rule(events));
        assert!(made.contains("\"from\":\"engine\""), "{events}: {made}");
    }
}

/// A condition of a field of one event and a variable that both define is a condition of one event.
#[test]
fn a_condition_of_a_field_and_a_variable_of_two_events_reads_the_events_of_both() {
    let rule = |condition: &str| {
        format!(
            "rule r {{ events: $a.metadata.event_type = \"A\"\n$b.metadata.event_type = \"B\"\n$x = $a.principal.hostname\n$x = $b.principal.hostname\n{condition}\n match: $x by 5m condition: $a and $b }}"
        )
    };
    for condition in ["$b.target.hostname != $x", "$a.target.hostname != $x"] {
        let made = module(&rule(condition));
        assert_eq!(filters(&made), 4, "{condition}: {made}");
    }
}

/// A parenthesis in a class of characters is no capture group, so a pattern with one group beside
/// such a class is a capture and no box.
#[test]
fn a_parenthesis_in_a_class_is_no_group() {
    for pattern in ["[(]a(b)", "a[)](x)", "[a(]b(c)"] {
        let made = module(&rule(&format!(
            "re.capture($e.principal.hostname, \"{pattern}\") = \"b\""
        )));
        assert!(!made.contains("\"box\":\""), "{pattern}: {made}");
    }
}

/// A format of a time is one that `strftime` reads as GoogleSQL does, or the call, and only the
/// call, is a box.
#[test]
fn a_format_with_an_element_that_strftime_does_not_have_is_a_box() {
    let made = |format: &str| {
        module(&rule(&format!(
            "timestamp.get_timestamp($e.metadata.event_timestamp.seconds, \"{format}\") = \"b\""
        )))
    };
    let known = made("%Y-%d");
    assert!(known.contains("\"format_time\""), "{known}");
    let unknown = made("%Y-%q");
    assert!(!unknown.contains("\"format_time\""), "{unknown}");
    assert!(unknown.contains("\"box\":\"yaral\""), "{unknown}");
    // The box is that of the call: the rest of the rule is read.
    assert!(!unknown.contains("\"node\":\"box\""), "{unknown}");
}

/// An aggregate reads the rows of a group, where no element of a list stands, so an `any` under it
/// is not the test's: the comparison is one box, with no quantifier around it.
#[test]
fn an_any_under_an_aggregate_is_not_quantified() {
    let made = module(&rule("count(any $e.principal.ip) > 1"));
    assert!(
        made.contains("\"where\":{\"truth\":{\"box\":\"yaral\""),
        "{made}"
    );
}

/// `graph.` before a field of an entity is the source and not a part of the name; `graph` alone is
/// a name.
#[test]
fn graph_before_a_field_of_an_entity_is_not_part_of_its_name() {
    let columns = |field: &str| {
        let made = module(&format!(
            "rule r {{ events: $e.metadata.event_type = \"X\"\n$e.principal.hostname = $h\n$g.graph.entity.hostname = $h\n$g.{field} = \"x\" match: $h by 5m condition: $e and $g }}"
        ));
        let columns = made.split("\"name\":\"graph\",\"columns\":[").nth(1);
        let columns = columns.and_then(|rest| rest.split(']').next());
        columns.unwrap_or_default().to_owned()
    };
    let stripped = columns("graph.metadata.entity_type");
    assert!(stripped.contains("\"metadata.entity_type\""), "{stripped}");
    assert!(!stripped.contains("\"graph."), "{stripped}");
    let alone = columns("graph");
    assert!(alone.contains("\"graph\""), "{alone}");
}

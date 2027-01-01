//! yaral.

use opentide_lower::yaral::{lower, profile};
use opentide_yaral::catalog::Functions;
use serde_json::{Map, Value};

use crate::common::{self, root};

/// What the profile has a row for beside the functions.
const OTHERS: &[(&str, &[&str])] = &[
    (
        "operator",
        &[
            "=",
            "!=",
            "<",
            "<=",
            ">",
            ">=",
            "bare field beside an event variable",
            "enum order",
            "nocase",
            "/regex/",
            "in %list",
            "in regex %list",
            "in cidr %list",
            "and",
            "or",
            "not",
            "any",
            "all",
            "[n]",
            "[\"key\"]",
            "+ - * / %",
            "if",
            "placeholder",
            "event exists",
            "event absent",
            "event count",
            "any of [..]",
        ],
    ),
    ("window", &["over", "by", "before", "after"]),
    (
        "section",
        &[
            "meta",
            "events",
            "match",
            "outcome",
            "condition",
            "options",
            "export",
            "dedup",
            "order",
            "limit",
            "select",
            "unselect",
            "setup",
            "stage",
            "cross join",
            "left join",
            "right join",
        ],
    ),
    (
        "setup",
        &["graph_exclude", "graph_append", "graph_override"],
    ),
    ("option", &["allow_zero_values", "suppression_window"]),
];

#[test]
fn census() {
    let functions = Functions::cached()
        .all()
        .map(|f| ("function", f.name.clone()));
    let others = OTHERS
        .iter()
        .flat_map(|(of, names)| names.iter().map(|n| (*of, (*n).to_owned())));
    common::census(profile().unwrap(), functions.chain(others), &[]);
}

#[test]
fn cases() {
    common::cases(profile().unwrap(), |case| lower(&case.query));
}

/// An outer join is never read as an inner one, wherever it is written.
#[test]
fn an_outer_join_is_a_box_in_every_section() {
    let events = "$e.metadata.event_type = \"USER_LOGIN\"\n$h = $e.principal.hostname\n$h = $f.principal.hostname\n";
    let join = "left join $e.principal.hostname = $f.principal.hostname\n";
    for query in [
        format!("{events}{join}match:\n $h over 1h\noutcome:\n $c = count($e.metadata.id)\n"),
        format!("{events}match:\n $h over 1h\noutcome:\n $c = count($e.metadata.id)\n {join}"),
        format!(
            "{events}match:\n $h over 1h\noutcome:\n $c = count($e.metadata.id)\ncondition:\n {join}"
        ),
    ] {
        let lowered = lower(&query).unwrap();
        let module = lowered.module.write();
        assert!(module.contains("yaral.outer_join"), "{query}\n{module}");
    }
}

/// No page has a duration in an expression, so one there is a box, never a
/// duration beside a number. A window's is read.
#[test]
fn a_duration_in_an_expression_is_a_box() {
    for events in [
        "$e.principal.port < 5m",
        "$e.principal.port = $f.principal.port\n$e.metadata.event_timestamp.seconds - $f.metadata.event_timestamp.seconds < 5m",
    ] {
        let query = format!("rule r {{ events:\n{events}\n condition: $e }}");
        let module = lower(&query).unwrap().module.write();
        assert!(
            !module.contains(r#""type":"duration""#),
            "{query}\n{module}"
        );
        assert!(module.contains(r#""box":"yaral""#), "{query}\n{module}");
    }
    let query = "rule r { events: $h = $e.principal.hostname match: $h over 5m condition: $e }";
    let module = lower(query).unwrap().module.write();
    assert!(module.contains(r#""5m""#), "{query}\n{module}");
}

#[test]
fn corpus() {
    let mut queries = Vec::new();
    for dir in [
        "crates/testdata/corpus/yaral",
        "crates/testdata/conformance/external/yaral",
        "crates/testdata/conformance/google-yaral",
    ] {
        let mut paths: Vec<_> = std::fs::read_dir(root().join(dir))
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        paths.sort();
        for path in paths {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let query = path
                .extension()
                .is_some_and(|x| x.eq_ignore_ascii_case("yaral"))
                && !name.contains(".broken.")
                && !name.contains("__invalid.");
            if query {
                queries.push((name, std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    common::corpus(profile().unwrap(), &queries, lower);
}

/// The parser allows about a thousand levels. Each long or deep shape is
/// lowered on a stack of 1 MB, so nothing overflows or is given up on.
#[test]
fn deep() {
    let rule = |events: &str, outcome: &str| {
        format!("rule r {{ events: {events} match: $h by 1h outcome: {outcome} condition: $e0 }}")
    };
    let lines =
        |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<Vec<_>>().join("\n");
    let around = |n: usize, open: &str, mid: &str, close: &str| {
        format!("{}{mid}{}", open.repeat(n), close.repeat(n))
    };
    let count = "$c = count($e0.metadata.id)";
    let one = "$e0.principal.hostname = $h";
    let mut shapes = Vec::new();
    for n in [6, 30, 1000] {
        shapes.push(lines(n, &|_| "principal.ip = \"a\"".to_owned()));
        let joins = lines(n, &|i| format!("$e{i}.principal.hostname = $h"));
        shapes.push(rule(&joins, count));
        let chained = lines(n, &|i| match i {
            0 => count.to_owned(),
            _ => format!("$c{i} = $c + {i}"),
        });
        shapes.push(rule(one, &chained.replace("$c +", "$c1 +")));
        let not = format!("{}$e0.principal.ip = \"a\"", "not ".repeat(n));
        shapes.push(rule(&format!("{one}\n{not}"), count));
        let both_open = "($e0.target.ip = \"a\" and ($e0.src.ip = \"b\" or not ";
        let both = around(n.min(30), both_open, "$e0.principal.ip = \"c\"", "))");
        let calls = around(n.min(30), "math.abs(", "$e0.network.sent_bytes", ")");
        shapes.push(rule(
            &format!("{joins}\n{both}"),
            &format!("$m = max({calls})"),
        ));
        let sum = vec!["1"; n.min(40)].join(" + ");
        let compared = format!("$e0.principal.port = {sum}");
        let around_sum = around(n.min(3), both_open, &compared, "))");
        shapes.push(rule(
            &format!("{one}\n{around_sum}"),
            &format!("$m = max({sum})"),
        ));
    }
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            for query in shapes {
                if let Ok(lowered) = lower(&query) {
                    assert_eq!(lowered.gave_up, None, "{query}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// The module of a query that nothing is given up on.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn module_of(query: &str) -> Value {
    let lowered = lower(query).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    serde_json::from_str(&lowered.module.write()).unwrap()
}

/// Every object of a module that has the member `key`, in order.
fn having<'m>(of: &'m Value, key: &str) -> Vec<&'m Map<String, Value>> {
    let mut found = Vec::new();
    let mut todo = vec![of];
    while let Some(one) = todo.pop() {
        match one {
            Value::Object(members) => {
                if members.contains_key(key) {
                    found.push(members);
                }
                todo.extend(members.values().rev());
            }
            Value::Array(items) => todo.extend(items.iter().rev()),
            _ => {}
        }
    }
    found
}

/// The names of a module's boxes.
fn boxes(of: &Value) -> Vec<&str> {
    having(of, "box")
        .iter()
        .filter_map(|o| o["box"].as_str())
        .collect()
}

/// Whether a module reads the rows of the table or list `name`.
fn reads(of: &Value, name: &str) -> bool {
    having(of, "node")
        .iter()
        .any(|o| o["node"] == "reference" && o["name"] == name)
}

/// Whether a module counts into a column `name`.
fn counts(of: &Value, name: &str) -> bool {
    having(of, "agg")
        .iter()
        .any(|o| o["agg"] == "count" && o["name"] == name)
}

/// A column left of `in` is read by the `in` itself: its table is no input. In
/// parentheses it is not right under the `in`, and its table is one.
#[test]
fn a_column_right_under_in_makes_no_input_of_its_table() {
    assert!(!reads(&module_of("%t.c in %l"), "t"));
    assert!(reads(&module_of("(%t.c) in %l"), "t"));
}

/// `!a` is no value, though `not a` is one.
#[test]
fn a_bang_in_a_value_is_a_box_and_a_not_is_a_bool() {
    let bang = module_of("$x = !$e.principal.ip");
    assert_eq!(boxes(&bang), ["yaral"]);
    assert_eq!(
        having(&bang, "box")[0]["args"][1]["const"],
        "!$e.principal.ip"
    );
    let not = module_of("$x = not $e.principal.ip");
    assert_eq!(boxes(&not), [""; 0]);
    assert!(!having(&not, "bool").is_empty());
}

/// Whether the comparison of a stage's outcome with a text ignores a case that
/// the vendor leaves open. The outcome is `leaf` in `if`s past the depth that
/// the reader follows: a column of text may ignore it, any other has none.
#[expect(clippy::expect_used, reason = "a test helper: a panic fails the test")]
fn stage_column_may_fold(leaf: &str) -> bool {
    let outcome = format!("{}{leaf}{}", "if($e.c = 1, ".repeat(33), ", 0)".repeat(33));
    let module = module_of(&format!(
        "stage s {{ $e.principal.hostname = $h match: $h by 1h outcome: $o = {outcome} }}\n\
         $s.o = \"a\""
    ));
    let tests = having(&module, "test");
    let test = tests
        .iter()
        .find(|t| t["test"]["field"] == "o")
        .expect("the comparison of `$s.o`");
    test.get("case")
        .is_some_and(|c| c["id"] == "yaral:search_case")
}

#[test]
fn a_deep_outcome_has_the_type_of_the_field_it_ends_in() {
    assert!(!stage_column_may_fold("$e.principal.port"));
    assert!(stage_column_may_fold("$e.principal.hostname"));
}

#[test]
fn a_deep_outcome_that_ends_in_a_number_has_a_plain_type() {
    assert!(!stage_column_may_fold("1"));
    assert!(stage_column_may_fold("\"x\""));
}

/// The path of an `any` can be past the depth that the reader follows where the
/// `any` is not. The test is still of some element of it.
#[test]
fn an_any_quantifies_its_path_however_deep_it_stands() {
    let query = format!(
        "{}any $e.principal.ip{} = \"a\"",
        "math.abs(".repeat(30),
        ")".repeat(30)
    );
    let module = module_of(&query);
    let some = having(&module, "some");
    assert!(!some.is_empty(), "{module}");
    assert_eq!(some[0]["some"]["field"], "principal.ip");
}

/// How many entities there are is known only as none or some, which a `0` asks. Any other way
/// to write the number is a box. The rows of a data table are counted.
#[test]
fn only_a_written_zero_asks_whether_there_is_an_entity() {
    let rule = |other: &str, count: &str| {
        format!("rule r {{ events: $e.principal.ip = {other} condition: $e and {count} }}")
    };
    let entity = |zero: &str| module_of(&rule("$g.graph.entity.ip", &format!("#g > {zero}")));
    assert_eq!(boxes(&entity("0")), [""; 0]);
    assert_eq!(boxes(&entity("00")), ["yaral.count"]);
    assert_eq!(boxes(&module_of(&rule("%t.c", "#t > 00"))), [""; 0]);
}

/// A comparison in parentheses defines no outcome.
#[test]
fn an_outcome_in_parentheses_assigns_nothing() {
    let rule = |outcome: &str| {
        format!(
            "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
             outcome: {outcome} condition: $e }}"
        )
    };
    let bare = rule("$n = count($e.metadata.id)");
    assert!(counts(&module_of(&bare), "n"));
    let wrapped = rule("($n = count($e.metadata.id))");
    assert!(!counts(&module_of(&wrapped), "n"));
    let left_out = lower(&wrapped).unwrap().left_out;
    assert!(
        left_out
            .iter()
            .any(|l| l.because == "an outcome statement that assigns nothing changes no row"),
        "{left_out:?}"
    );
}

/// A call in parentheses is no write: the export is a box.
#[test]
fn a_write_in_parentheses_is_a_box() {
    let written = |module: &Value| {
        having(module, "node")
            .iter()
            .any(|o| o["node"] == "write" && o["target"] == "t")
    };
    let bare = module_of("$x = $e.a\nexport: %t.write_row(a: $x)");
    assert!(written(&bare));
    assert_eq!(boxes(&bare), [""; 0]);
    let wrapped = module_of("$x = $e.a\nexport: (%t.write_row(a: $x))");
    assert!(!written(&wrapped));
    assert_eq!(boxes(&wrapped), ["export"]);
    // It gives a row for each, and does not say that they are the same rows.
    assert_eq!(having(&wrapped, "box")[0]["rows"], "each");
}

/// What is written to a table is not less for what the query shows, wherever
/// the sections stand.
#[test]
fn a_write_has_the_columns_that_select_leaves_out() {
    for query in [
        "$x = $e.a\nexport: %t.write_row(a: $e.b)\nselect: $e.c",
        "$x = $e.a\nselect: $e.c\nexport: %t.write_row(a: $e.b)",
        "$x = $e.a\nexport: %t.write_row(a: $e.b)\nunselect: $e.b",
    ] {
        let module = module_of(query);
        let nodes = having(&module, "node");
        let write = nodes.iter().find(|o| o["node"] == "write").unwrap();
        // The column that is sent, read where nothing is left out yet.
        let input = write["input"].as_object().unwrap();
        assert_eq!(input["set"][0][0], "%t.a", "{query}: {module}");
        let before = Value::Object(input.clone()).to_string();
        assert!(!before.contains("\"drop\""), "{query}: {module}");
    }
}

/// The columns that a join with the table made stand aside for a write to it:
/// where there is no such column, nothing does.
#[test]
fn a_write_puts_aside_what_a_join_made_alone() {
    let aside = |query: &str| module_of(query).to_string().contains("$joined.");
    let write = "export: %t.write_row(c: $p)\nselect: $p";
    let joined = "$e.principal.hostname = %t.a\noutcome: $p = $e.principal.port\n";
    assert!(aside(&format!("{joined}{write}, %t.c")));
    let module = module_of(&format!("{joined}{write}, %t.c"));
    let dropped = having(&module, "drop");
    assert!(
        dropped
            .iter()
            .any(|o| o["drop"] == serde_json::json!(["$joined.%t.c"])),
        "{module}"
    );
    // Nothing reads the column, so the join does not have it.
    assert!(!aside(&format!("{joined}{write}")));
    // The table that is joined is another one.
    let other = joined.replace("%t", "%u");
    assert!(!aside(&format!("{other}{write}, %u.c")));
    // The groups have no column of the table.
    let grouped = "$e.principal.hostname = %t.a\n$e.principal.ip = %t.c\n\
                   match: $e.principal.port\noutcome: $p = count($e.metadata.id)\n";
    assert!(!aside(&format!("{grouped}{write}")));
}

/// `dedup` reads each copy of an event, and the event is there once before
/// `limit` counts, in the order that it cuts, and before a write.
#[test]
fn a_search_gives_an_event_once_between_dedup_and_limit() {
    let module = module_of(
        "principal.ip != \"\"\ndedup: target.hostname\norder: principal.ip desc\nlimit: 2\n\
         export: %t.write_row(a: principal.hostname)",
    );
    let nodes = having(&module, "node");
    let steps: Vec<(&str, usize)> = nodes
        .iter()
        .filter(|o| o["node"] == "keep" || o["node"] == "write")
        .map(|o| {
            let sorted = o.get("order").and_then(Value::as_array).map_or(0, Vec::len);
            let by = match o.get("per").and_then(|per| per.get(0)) {
                Some(key) if key["field"] == "$id" => "event",
                Some(_) => "dedup",
                None if o["node"] == "write" => "write",
                None => "limit",
            };
            (by, sorted)
        })
        .collect();
    let last_first = [("write", 0), ("limit", 1), ("event", 1), ("dedup", 0)];
    assert_eq!(steps, last_first, "{module}");
    // What unnests nothing has each event once already.
    let module =
        module_of("$e.principal.hostname = $f.principal.hostname\nall $e.principal.ip != \"\"");
    let nodes = having(&module, "node");
    assert!(nodes.iter().all(|o| o["node"] != "keep"), "{module}");
}

/// A condition on a variable that several events have is said of one of them,
/// and a variable made of an outcome, which is of no event, is still defined.
#[test]
fn a_condition_on_a_shared_variable_is_said_once() {
    let rule = |line: &str| {
        module_of(&format!(
            "rule r {{\n events:\n $x = $a.principal.hostname\n $x = $b.principal.hostname\n {line}\n \
             match:\n $x by 5m\n outcome:\n $o = \"q\"\n condition:\n $a and $b\n}}"
        ))
    };
    let module = rule("$x != \"h\"");
    let nodes = having(&module, "node");
    let said = nodes
        .iter()
        .filter(|o| o["node"] == "filter" && o["where"]["values"][0]["const"] == "h");
    assert_eq!(said.count(), 1, "{module}");
    let module = rule("$y = strings.concat($o, $b.target.hostname)\n $y != \"k\"");
    let unread = having(&module, "box");
    assert!(
        !unread.is_empty() && unread.iter().all(|o| o["args"][0]["const"] == "$o"),
        "{module}"
    );
}

/// `unselect` leaves out the column of the event that it names, not that of
/// another one.
#[test]
fn unselect_leaves_out_the_columns_of_its_event() {
    let dropped = |of: &str| {
        let module = module_of(&format!(
            "$e.principal.hostname = $f.principal.hostname\n$e.principal.ip[0] = \"1\"\n\
             $f.principal.ip[0] = \"1\"\nunselect: {of}"
        ));
        module["plans"]["main"]["drop"].clone()
    };
    assert_eq!(
        dropped("$e.principal.ip[0]"),
        serde_json::json!(["e.principal.ip[0]", "e.principal.ip"])
    );
    assert_eq!(
        dropped("$f.principal.hostname"),
        serde_json::json!(["f.principal.hostname"])
    );
    // Above the groups it is the column that `match` made.
    let grouped = "$e.principal.hostname\nmatch: $e.principal.hostname by 5m";
    let module = module_of(&format!(
        "$f.principal.hostname = {grouped}\nunselect: $e.principal.hostname"
    ));
    assert_eq!(
        module["plans"]["main"]["drop"],
        serde_json::json!(["principal.hostname"])
    );
    // A field of an event that `match` does not name is no column there.
    let module = module_of(&format!(
        "$f.principal.hostname = {grouped}\nunselect: $f.principal.hostname"
    ));
    assert_eq!(module["plans"]["main"]["drop"], serde_json::json!([]));
    // A bracket in a key ends no place, and a place may stand inside a path.
    for (of, whole) in [
        (r#"additional.fields["a]b[c"]"#, "additional.fields"),
        ("about[0].ip[1]", "about.ip"),
    ] {
        let module = module_of(&format!("{of} = \"1\"\nunselect: {of}"));
        assert_eq!(
            module["plans"]["main"]["drop"],
            serde_json::json!([of, whole])
        );
    }
}

/// Two columns of one name would be one of them, and no page says what several
/// sections show.
#[test]
fn a_column_selected_twice_makes_the_query_a_box() {
    let two = "$e.principal.hostname = $f.principal.hostname";
    let twice = "a column selected twice";
    // An outcome variable and a field of one name are two columns.
    let named = "$e.b = 1\noutcome: $intermediary = $e.a\nselect: $intermediary, intermediary[0]";
    assert_boxed_whole(&named.replace("$e.", ""), "yaral.select", twice);
    let several = "several `select` or `unselect` sections";
    let boxed = [
        ("select: $e.a, $e.a", twice),
        ("select: $e.a, $f.a", twice),
        (
            r#"select: $e.additional.fields["a"], $f.additional.fields["b"]"#,
            twice,
        ),
        ("select: $e.principal.ip, $f.principal.ip[0]", twice),
        (
            r#"select: $e.additional.fields["a"], $e.additional.fields["a"]"#,
            twice,
        ),
        ("select: $e.a\nselect: $e.b", several),
        ("select: $e.a\nunselect: $e.b", several),
        ("unselect: $e.a\nunselect: $e.b", several),
    ];
    for (rest, why) in boxed {
        assert_boxed_whole(&format!("{two}\n{rest}"), "yaral.select", why);
    }
    for rest in [
        "select: $e.a, $f.b",
        "select: $e.principal.ip, $f.target.ip",
        r#"select: $e.additional.fields["a"], $e.additional.fields["b"]"#,
        "match: $e.principal.ip, $f.principal.ip by 5m\nselect: $e.principal.ip, $f.principal.ip",
    ] {
        let module = module_of(&format!("{two}\n{rest}"));
        assert_eq!(boxes(&module), [""; 0], "{rest}");
    }
}

/// That the whole query is one box, which says why.
fn assert_boxed_whole(query: &str, name: &str, why: &str) {
    let module = module_of(query);
    let main = &module["plans"]["main"];
    assert_eq!(main["box"], name, "{query}");
    assert_eq!(main["args"][0]["const"], why, "{query}");
}

/// Events that may be absent are joined in each order where they are tested
/// against each other, and once where an event that has to be there has all that
/// they share.
#[test]
fn absent_events_are_joined_in_each_order_where_they_are_tested() {
    // Each group is the names of events that share a variable no other has.
    let rule = |groups: &[&str], tied: bool| {
        let mut events = "$x = $z.principal.hostname\n".to_owned();
        let mut condition = "$z".to_owned();
        for (n, group) in groups.iter().enumerate() {
            for (m, name) in group.chars().enumerate() {
                if tied || m == 0 {
                    events += &format!("$x = ${name}.principal.hostname\n");
                }
                events += &format!("$y{n} = ${name}.target.hostname\n");
                condition += &format!(" and !${name}");
            }
        }
        format!("rule r {{ events: {events} match: $x by 5m condition: {condition} }}")
    };
    let joins = |groups: &[&str]| {
        let module = module_of(&rule(groups, true));
        assert_eq!(boxes(&module), [""; 0], "{groups:?}");
        let nodes = having(&module, "node");
        nodes.iter().filter(|o| o["node"] == "join").count()
    };
    assert_eq!(joins(&["a", "b", "c"]), 3);
    assert_eq!(joins(&["ab"]), 4);
    assert_eq!(joins(&["ab", "c"]), 5);
    assert_eq!(joins(&["abc"]), 9);
    // What the second group is joined to is there once in each of its orders.
    assert_eq!(joins(&["ab", "cd"]), 12);
    assert_eq!(joins(&["ab", "cde"]), 21);
    let many = "many absent events joined with each other";
    for groups in [&["abcd"][..], &["abc", "def"], &["ab", "cd", "ef"]] {
        assert_boxed_whole(&rule(groups, true), "yaral.condition", many);
    }
    let apart = "an absent event joined only with one that may be absent";
    assert_boxed_whole(&rule(&["ab"], false), "yaral.condition", apart);
    // `$d` is joined with `$c` alone, though `$c` is tested against `$a`.
    let rule = "rule r { events: $x = $a.principal.hostname $x = $c.principal.hostname \
                $d.principal.hostname = $c.target.hostname \
                $a.src.hostname != $c.src.hostname match: $x by 5m \
                condition: $a and #c >= 0 and #d >= 0 }";
    assert_boxed_whole(rule, "yaral.condition", apart);
    // The time of an entity is no such condition.
    let time = "rule r { events: $x = $c.principal.hostname $x = $b.principal.hostname \
                $g.graph.metadata.entity_type = \"ASSET\" match: $x by 5m \
                condition: $c and #g >= 0 and #b >= 0 }";
    assert_eq!(boxes(&module_of(time)), [""; 0]);
}

/// A variable of absent events only that is made of two others has a value where
/// events that are there have one each, which the joins do not give it.
#[test]
fn a_variable_that_only_an_absent_event_can_make_is_a_box() {
    let rule = |lines: &[&str], condition: &str| {
        let events = lines.join(" ");
        format!("rule r {{ events: {events} match: $x by 5m condition: {condition} }}")
    };
    let x = [
        "$x = $a.principal.hostname",
        "$x = $b.principal.hostname",
        "$x = $c.principal.hostname",
    ];
    let y = ["$y = $a.target.hostname", "$y = $b.target.hostname"];
    let z = ["$z = $b.src.hostname", "$z = $c.src.hostname"];
    let q = ["$q = strings.concat($y, $z)", "$q != \"rr\""];
    let apart = "a variable of absent events that others can make without them";
    let mut lines = [&x[..], &y, &z, &q].concat();
    let condition = "$c and !$a and #b >= 0";
    assert_boxed_whole(&rule(&lines, condition), "yaral.condition", apart);
    lines.reverse();
    assert_boxed_whole(&rule(&lines, condition), "yaral.condition", apart);
    // `$q` is also a field of an absent event, so one of the two lines gives it
    // there and the other tests it.
    let field = ["$q = $b.principal.userid"];
    let mut lines = [&x[..], &y, &z, &q, &field].concat();
    assert_boxed_whole(&rule(&lines, condition), "yaral.condition", apart);
    lines.reverse();
    assert_boxed_whole(&rule(&lines, condition), "yaral.condition", apart);
    // Other events that have to be there have `$x` and `$y`, one each.
    let apiece = [
        "$x = $a.principal.hostname",
        "$x = $c.principal.hostname",
        "$y = $a.target.hostname",
        "$y = $d.target.hostname",
        "$q = strings.concat($x, $y)",
        "$q != $c.src.hostname",
    ];
    let two = rule(&apiece, "$c and $d and !$a");
    assert_boxed_whole(&two, "yaral.condition", apart);
    // Two events that have to be there make `$q` of their fields.
    let made = "$q = strings.concat($c.target.hostname, $d.src.hostname)";
    let lines = [apiece[0], apiece[1], made, "$q = $a.target.hostname", q[1]];
    let two = rule(&lines, "$c and $d and !$a");
    assert_boxed_whole(&two, "yaral.condition", apart);
    // Two such definitions have to agree, though nothing else reads `$q`.
    let lines = [apiece[0], apiece[1], made, "$q = $a.target.hostname"];
    let twice = [&lines[..], &["$q = strings.concat($d.src.hostname, $x)"]].concat();
    let two = rule(&twice, "$c and $d and !$a");
    assert_boxed_whole(&two, "yaral.condition", apart);
    // A copy of `$q` reads it.
    let copy = ["$q = $r", "$r = $a.target.hostname", "$r != \"rr\""];
    let copied = [&lines[..3], &copy].concat();
    let two = rule(&copied, "$c and $d and !$a");
    assert_boxed_whole(&two, "yaral.condition", apart);
    // Each section that can read it.
    let events = lines.join(" ");
    for (matched, rest) in [
        ("$x, $q by 5m", "condition: $c and $d and !$a"),
        (
            "$x by 5m",
            "outcome: $n = count($q) condition: $c and $d and !$a",
        ),
        ("$x by 5m", "condition: $c and $d and !$a and #q >= 0"),
    ] {
        let read = format!("rule r {{ events: {events} match: {matched} {rest} }}");
        assert_boxed_whole(&read, "yaral.condition", apart);
    }
    // Every event may be absent: the rule is a box already.
    let any = rule(&[&x[..], &y, &z, &q].concat(), "$a or $b or $c");
    assert_boxed_whole(&any, "yaral.condition", "an event absent in one branch");

    let joined = |lines: &[&str], condition: &str| {
        let module = module_of(&rule(lines, condition));
        assert_eq!(boxes(&module), [""; 0], "{lines:?}");
    };
    // Nothing reads `$q` but its definitions.
    joined(&lines, "$c and $d and !$a");
    // One of the two that make `$q` has it too.
    let lines = [apiece[0], apiece[1], made, "$q = $c.src.hostname", q[1]];
    joined(&lines, "$c and $d and !$a");
    // An event that has to be there has `$q`.
    let field = ["$q = $c.principal.userid"];
    joined(&[&x[..], &y, &z, &q, &field].concat(), condition);
    // No other event has `$y` or `$z`.
    let own = ["$y = $b.target.hostname", "$z = $b.src.hostname"];
    joined(&[&x[..], &own, &q].concat(), condition);
    // One variable, and every event may be absent.
    let one = ["$q = strings.to_lower($x)"];
    joined(&[&x[..2], &one].concat(), "$a or $b");
}

/// `$a.x` would be a column of either stage.
#[test]
fn two_stages_of_one_name_make_the_query_a_box() {
    assert_boxed_whole(
        "stage a { $e.a = 1 } stage a { $a.x = 2 } $a.x = 1",
        "yaral.stage",
        "two stages of one name",
    );
    let apart = module_of("stage a { $e.a = 1 } stage b { $a.x = 2 } $b.x = 1");
    assert!(!boxes(&apart).contains(&"yaral.stage"), "{apart}");
}

/// A match variable and a window bound are columns of the result already.
#[test]
fn an_outcome_named_as_another_column_makes_the_query_a_box() {
    let why = "an outcome variable named as another column";
    for name in ["$h", "$window_start", "$window_end"] {
        let rule = format!(
            "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
             outcome: {name} = count($e.metadata.id) condition: $e }}"
        );
        assert_boxed_whole(&rule, "yaral.outcome", why);
    }
    // Where no window is, none has that column.
    let search = module_of("$x = principal.ip outcome: $window_start = 1");
    assert!(!boxes(&search).contains(&"yaral.outcome"), "{search}");
}

/// Whether a module asks the open value `name`.
fn asks_open(of: &Value, name: &str) -> bool {
    having(of, "open")
        .iter()
        .any(|o| o.get("id").is_some_and(|id| id == name))
}

/// What `any` gives on an empty list is open wherever the test can tell. Only
/// where the side of the comparison is the `any` itself, and the text is not
/// empty, does an empty list meet the text no more than nothing does.
#[test]
fn an_any_inside_a_call_leaves_the_empty_list_open() {
    let empty = "yaral:empty_list";
    for query in [
        r#"any $e.principal.ip = "x""#,
        r#""x" = any $e.principal.ip"#,
    ] {
        let module = module_of(query);
        assert!(!asks_open(&module, empty), "{query}\n{module}");
    }
    for query in [
        // An empty list padded with its zero is the empty text.
        r#"any $e.principal.ip = """#,
        // The zero of an enum is a name.
        r#"any $e.security_result.severity = "UNKNOWN_SEVERITY""#,
        r#"all $e.security_result.severity != "UNKNOWN_SEVERITY""#,
        r#"not all $e.principal.ip = "x""#,
        r#"strings.coalesce(any $e.principal.ip, "x") = "x""#,
        r#"strings.concat(any $e.principal.ip, "a") = "a""#,
        r#""x" = strings.coalesce(any $e.principal.ip, "x")"#,
        r#"strings.concat(all $e.principal.ip, "a") != "a""#,
    ] {
        let module = module_of(query);
        assert!(asks_open(&module, empty), "{query}\n{module}");
    }
}

/// `open`, then `n` times `item`, then `close`.
fn listing(open: &str, item: &dyn Fn(usize) -> String, n: usize, close: &str) -> String {
    let items: Vec<String> = (0..n).map(item).collect();
    format!("{open}{}{close}", items.join(", "))
}

/// The arguments of the one box of a query's module.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn box_of(query: &str) -> Vec<Value> {
    let module = module_of(query);
    assert_eq!(boxes(&module), ["yaral"], "{query}");
    having(&module, "box")[0]["args"]
        .as_array()
        .unwrap()
        .clone()
}

/// A call of more than 32 arguments, `any of` more than 100 parts and an array
/// of more than 1,000 items are a box as a whole, whose text says all of them:
/// none of them is dropped.
#[test]
fn a_part_too_long_to_lower_is_a_box_with_all_its_text() {
    let empty = |_: usize| "\"\"".to_owned();
    for name in [
        "strings.coalesce",
        "strings.concat",
        "hash.fingerprint2011",
        "nobody.knows",
    ] {
        let long = listing(&format!("{name}("), &empty, 33, ")");
        let args = box_of(&format!("$e.a = {long}"));
        assert_eq!(args[0]["const"], long, "{name}");
    }
    let one = |i: usize| i.to_string();
    let array = listing("[", &one, 1001, "]");
    assert_eq!(box_of(&format!("$e.a = {array}"))[0]["const"], array);
    let part = |i: usize| format!("($e.principal.hostname = \"h{i}\" and $e.a = {i})");
    let of = listing("any of [", &part, 101, "]");
    let args = box_of(&of);
    // Each field, in the order written, and then the text.
    assert_eq!(args.len(), 203);
    assert_eq!(args[0]["field"], "principal.hostname");
    assert_eq!(args[1]["field"], "a");
    assert_eq!(args[202]["const"], of);
    // One fewer is lowered.
    for whole in [
        listing("strings.concat(", &empty, 32, ")"),
        listing("[", &one, 1000, "]"),
        listing("any of [", &part, 100, "]"),
    ] {
        let query = if whole.starts_with("any") {
            whole
        } else {
            format!("$e.a = {whole}")
        };
        assert_eq!(boxes(&module_of(&query)), [""; 0], "{query}");
    }
}

/// A grouped field of Search is lowered for `=` and `!=` with a text that is
/// not empty, the group on the left, beside a regular expression, and in a
/// list. Any other test of one asks a box.
#[test]
fn a_grouped_field_is_lowered_beside_a_text_a_pattern_and_a_list() {
    for query in [
        r#"ip = "a""#,
        r#"ip != "a""#,
        "ip = /a/",
        "/a/ != ip",
        "email = /a/ nocase",
        "ip in %l",
        "ip in cidr %l",
        "not ip in regex %l",
    ] {
        assert_eq!(boxes(&module_of(query)), [""; 0], "{query}");
    }
    for query in [r#"ip = """#, r#"ip != """#, r#""" = ip"#, r#""a" = ip"#] {
        let module = module_of(query);
        assert_eq!(boxes(&module), ["yaral"], "{query}");
        let args = &having(&module, "box")[0]["args"];
        assert_eq!(args[0]["const"], "ip", "{query}");
    }
    assert_eq!(boxes(&module_of("ip < /a/")), ["yaral"]);
}

/// `!=` with a pattern is `not =`: it holds of a missing value.
#[test]
fn not_a_pattern_holds_of_a_missing_value() {
    for (query, holds) in [
        ("$e.graph.metadata.entity_type != /USER/", true),
        ("/USER/ != $e.graph.metadata.entity_type", true),
        ("$e.graph.metadata.entity_type = /USER/", false),
        ("not $e.graph.metadata.entity_type = /USER/", false),
    ] {
        let module = module_of(query);
        let tests = having(&module, "test");
        assert_eq!(tests.len(), 1, "{query}");
        assert_eq!(tests[0]["op"], "regex", "{query}");
        assert_eq!(tests[0]["missing"], holds, "{query}");
        let negated = tests[0].get("negated").is_some_and(|n| n == true);
        assert_eq!(negated, holds, "{query}");
    }
}

/// An outcome that has the name of a data table is tested for its own value: the
/// table's rows, which the rule needs, do not make it true.
#[test]
fn an_outcome_is_no_data_table() {
    let of = |name: &str| {
        module_of(&format!(
            "rule r {{ events: $e.principal.ip = %t.c $e.principal.hostname = $h \
             match: $h over 5m outcome: ${name} = max($e.principal.port) \
             condition: $e and ${name} }}"
        ))
        .to_string()
    };
    assert_eq!(of("t"), of("s").replace("\"s\"", "\"t\""));
}

/// `n of [..]`: at least n of the parts hold. `0 of` is always true, and more
/// than there are parts never. None of them is a box.
#[test]
fn n_of_counts_the_parts_that_hold() {
    let parts = "[$e.a = 1, $e.b = 2]";
    for n in ["0", "3", "99999999999999999999"] {
        let module = module_of(&format!("{n} of {parts}"));
        assert_eq!(boxes(&module), [""; 0], "{n}");
    }
    // A number past what the reader holds is more than the most parts that are
    // lowered, too: they are counted against one more than those, not taken
    // for `all`.
    let part = |_: usize| "$e.a = 1".to_owned();
    let query = listing("99999999999999999999 of [", &part, 100, "]");
    let module = module_of(&query);
    let counted: Vec<Option<i64>> = having(&module, "op")
        .iter()
        .filter(|test| test["op"] == "ge")
        .map(|test| test["values"][0]["const"].as_i64())
        .collect();
    assert_eq!(counted, [Some(101)], "{query}\n{module}");
}

/// `left = ` and then `inner` as the argument of nine calls, which puts it past
/// the ten levels that are lowered.
fn past_ten(left: &str, inner: &str) -> String {
    format!("{left} = {}{inner}{}", "math.abs(".repeat(9), ")".repeat(9))
}

/// The box of `inner` in a query, which is the first whose text it is.
#[expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test helper: a panic fails the test"
)]
fn box_in(query: &str, inner: &str) -> Map<String, Value> {
    let module = module_of(query);
    let found = having(&module, "box").into_iter().find(|b| {
        let args = b["args"].as_array().unwrap();
        args.last()
            .is_some_and(|a| a.get("const").is_some_and(|text| text == inner))
    });
    found.expect("a box with that text").clone()
}

fn deep_box(inner: &str) -> Map<String, Value> {
    box_in(&past_ten("$e.q", inner), inner)
}

/// What a box is asked of: each argument's column, or its text.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn asked_of(of: &Map<String, Value>) -> Vec<String> {
    of["args"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| {
            ["field", "const", "element", "box"]
                .iter()
                .find_map(|key| a.get(key).and_then(Value::as_str))
                .unwrap_or("?")
                .to_owned()
        })
        .collect()
}

/// What a box says of its answer.
fn declared(of: &Map<String, Value>) -> [Option<&str>; 3] {
    ["reads", "same_answer", "on_failure"].map(|key| of.get(key).and_then(Value::as_str))
}

/// What a box of a part declares where its arguments are all it reads.
const DECLARED: [Option<&str>; 3] = [Some("args"), Some("always"), Some("missing")];

/// A box of a part is asked of every field, data table column, variable and
/// count in it, in the order written, and then of its text. A part past ten
/// levels is such a box too, and one that is a field alone is asked of it.
#[test]
fn the_box_of_a_part_is_asked_of_all_that_it_reads() {
    let fields: Vec<String> = (0..12).map(|i| format!("$e.f{i}")).collect();
    let array = format!("[{}]", fields.join(", "));
    let of = deep_box(&array);
    let mut names: Vec<String> = (0..12).map(|i| format!("f{i}")).collect();
    names.push(array);
    assert_eq!(asked_of(&of), names);
    assert_eq!(declared(&of), DECLARED);
    let field = deep_box("$e.principal.hostname");
    assert_eq!(
        asked_of(&field),
        ["principal.hostname", "$e.principal.hostname"]
    );
    assert_eq!(declared(&field), DECLARED);
    // A box of its own says no more than the profile does: not what its value is
    // where it fails.
    let call = "hash.fingerprint2011($e.a)";
    assert_eq!(
        declared(&deep_box(call)),
        [Some("args"), Some("always"), None]
    );
    // A search's field has no event variable, and is one all the same.
    let inner = "[principal.hostname, principal.port]";
    let bare = box_in(&past_ten("principal.q", inner), inner);
    assert_eq!(
        asked_of(&bare)[..2],
        ["principal.hostname", "principal.port"]
    );
    assert_eq!(declared(&bare), DECLARED);
    // A test past ten levels is asked of the field it is, as a value is.
    let inner = "$e.network.tls.established";
    let query = format!("{}{inner}", "not ".repeat(10));
    let test = box_in(&query, inner);
    assert_eq!(
        asked_of(&test),
        ["network.tls.established", inner],
        "{query}"
    );
    assert_eq!(declared(&test), DECLARED, "{query}");
    // A data table's column is asked of like a field.
    let inner = "[%t.c, $e.a]";
    let query = format!("$e.principal.ip = %t.c {}", past_ten("$e.q", inner));
    let column = box_in(&query, inner);
    assert_eq!(asked_of(&column), ["%t.c", "e.a", inner], "{query}");
    assert_eq!(declared(&column), DECLARED, "{query}");
    // So is a count of events, which declares nothing: the meaning tells the
    // box of `#e` also whether its event is there, which the box is not asked.
    let query = format!(
        "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
         condition: $e and {}#e > 3 }}",
        "not ".repeat(10)
    );
    let count = box_in(&query, "not #e > 3");
    assert_eq!(asked_of(&count), ["$count.e", "not #e > 3"], "{query}");
    assert_eq!(declared(&count), [None, None, None], "{query}");
}

/// Where something in a part reads the event another way than its arguments
/// say, its box declares nothing.
#[test]
fn a_box_that_is_not_asked_of_all_it_reads_declares_nothing() {
    for inner in [
        "[ip, $e.a]",
        "[$e.a, strings.to_lower(any $e.principal.ip)]",
        "[$e.a, strings.to_lower(all $e.principal.ip)]",
        "count($e.a)",
        "max($e.a)",
        "[$e.a in %l]",
        "[$e.a in cidr %t.c]",
        "[%l]",
        "arrays.length($e.principal.ip)",
        "group($e.principal.ip, $e.target.ip)",
        "nobody.knows($e.a)",
        "math.random($e.a)",
        "window.mode($e.a)",
        "strings.extract_domain($e.a)",
        "cast.as_uint($e.a)",
        "metrics.auth_attempts_total(period: 1d)",
        "math.abs(period: $e.a)",
        "timestamp.now()",
        "timestamp.current_seconds()",
        "[$e.a, window_start]",
        "[$e.a, $nobody]",
        "[$e.a, $e.additional.fields[\"a\\x\"]]",
        "[%t.write_row(a: $e.a)]",
        // A number past what the reader holds.
        "[$e.a, 99999999999999999999]",
        // Deeper than the reader follows.
        &format!("{}$e.a + 1{}", "math.abs(".repeat(31), ")".repeat(31)),
    ] {
        let of = deep_box(inner);
        assert_eq!(declared(&of), [None; 3], "{inner}: {of:?}");
    }
    // Above the group there are no events to read a field of.
    let sum = vec!["$e.target.port"; 42].join(" + ");
    let query = format!(
        "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
         outcome: $o = {sum} condition: $e }}"
    );
    let grouped = box_in(&query, &sum);
    let mut asked = vec!["yaral.grouped_field"; 42];
    asked.push(&sum);
    assert_eq!(asked_of(&grouped), asked, "{query}");
    assert_eq!(declared(&grouped), [None; 3], "{query}");
    // Nor any row of a data table.
    let sum = vec!["%t.c"; 42].join(" + ");
    let query = format!(
        "rule r {{ events: $e.principal.hostname = $h $e.principal.ip = %t.c \
         match: $h over 5m outcome: $o = {sum} condition: $e }}"
    );
    assert_eq!(declared(&box_in(&query, &sum)), [None; 3], "{query}");
    // In a rule a field without an event variable names no field.
    let inner = "[principal.hostname, principal.port]";
    let query = format!(
        "rule r {{ events: {} condition: $e }}",
        past_ten("principal.q", inner)
    );
    assert_eq!(declared(&box_in(&query, inner)), [None; 3], "{query}");
    // How many entities there are is not in the count of the joined rows.
    let query = "rule r { events: $g.graph.entity.ip = $e.principal.ip condition: $e and #g > 00 }";
    let count = box_in(query, "#g > 00");
    assert_eq!(declared(&count), [None; 3], "{query}");
}

/// A field that a part reads under `any` is read as its whole list: the box
/// unnests nothing that the query does not.
#[test]
fn a_box_unnests_nothing_that_is_under_any() {
    let module = module_of("$e.q = 1 (any $e.principal.ip = \"a\") = false");
    assert_eq!(boxes(&module), ["yaral"]);
    assert!(
        !having(&module, "node")
            .iter()
            .any(|n| n["node"] == "expand"),
        "{module}"
    );
}

/// Where the path has a repeated field in another, the box is asked of the
/// outer list, once: a copy of the event for each of its messages would be more
/// events than the query has.
#[test]
fn a_box_is_asked_of_the_outermost_list_that_is_under_any() {
    let inner = "any $e.about.ip = \"a\"";
    let module = module_of(&format!("$e.q = 1 ({inner}) = false"));
    let of = having(&module, "box");
    assert_eq!(of.len(), 1, "{module}");
    assert_eq!(
        asked_of(of[0]),
        ["about", "(any $e.about.ip = \"a\") = false"]
    );
    let expands = having(&module, "node");
    assert!(!expands.iter().any(|n| n["node"] == "expand"), "{module}");
}

/// The same where the reader no longer follows what is around the path.
#[test]
fn a_box_is_asked_of_a_list_whose_path_is_deep() {
    for calls in 20..32 {
        let (open, close) = ("strings.to_lower(".repeat(calls), ")".repeat(calls));
        let inner = format!("({open}any $e.about.ip{close} = \"a\") = false");
        assert_eq!(
            asked_of(&box_in(&inner, &inner)),
            ["about", inner.as_str()],
            "{calls}"
        );
    }
}

/// Over two events the list is the one of its own event: a column of a side
/// where the join asks it.
#[test]
fn a_box_over_two_events_reads_the_list_of_its_event() {
    let inner = "(any $e.about.ip = $f.principal.ip) = false";
    let query = format!(
        "rule r {{ events: $e.principal.hostname = $h $f.principal.hostname = $h {inner} \
         match: $h over 5m condition: $e and $f }}"
    );
    let of = box_in(&query, inner);
    assert_eq!(of["args"][0]["field"], "e.about", "{of:?}");
    assert_eq!(of["args"][0]["of"], "left", "{of:?}");
}

/// `group` gathers its fields from one event. A box around it is asked of each
/// whole list: unnested one by one they would make a row of every pair.
#[test]
fn a_box_around_a_group_pairs_none_of_its_fields() {
    let inner = "group(principal.ip, about.ip, principal.hostname)";
    let module = module_of(&past_ten("principal.q", inner));
    let of = having(&module, "box");
    assert_eq!(of.len(), 1, "{module}");
    assert_eq!(
        asked_of(of[0]),
        ["principal.ip", "about", "principal.hostname", inner]
    );
    let nodes = having(&module, "node");
    assert!(!nodes.iter().any(|n| n["node"] == "expand"), "{module}");
}

/// Past ten levels too, a list is read as the query reads it: by the element
/// that an `any` around it is on, by its outermost list where it is under `any`
/// itself, and whole where a function takes a list. Elsewhere it is unnested.
#[test]
fn a_box_past_ten_levels_reads_a_list_as_the_query_does() {
    let nine = |inner: &str| {
        let (open, close) = ("strings.concat(".repeat(9), ")".repeat(9));
        format!("{open}{inner}{close} = \"x\"")
    };
    // The `any` is of the test around the box, which is on an element.
    let inner = r#"strings.concat(any $e.principal.ip, "a")"#;
    let element = box_in(&nine(inner), inner);
    assert_eq!(asked_of(&element), ["$m1", inner]);
    // The box is the `any`: its element stands for the path in it, which is
    // not asked of again.
    let inner = "any $e.principal.ip";
    let each = box_in(&nine(inner), inner);
    assert_eq!(asked_of(&each), ["$m1", inner]);

    let length = "arrays.length($e.principal.ip)";
    assert_eq!(asked_of(&deep_box(length)), ["principal.ip", length]);
    // Every argument of `arrays.concat` is a list.
    let concat = "arrays.length(arrays.concat($e.principal.ip, $e.target.ip))";
    assert_eq!(
        asked_of(&deep_box(concat)),
        ["principal.ip", "target.ip", concat]
    );
    // Only the first argument of `arrays.contains` is: what is looked for is
    // one value.
    let contains = "arrays.contains([$e.a], $e.principal.ip)";
    assert_eq!(
        asked_of(&deep_box(contains)),
        ["a", "$element.principal.ip", contains]
    );
    // A list is one where the reader no longer follows the parts around its
    // path, thirty levels down.
    let deep = format!("{}{length}{}", "math.abs(".repeat(21), ")".repeat(21));
    assert_eq!(asked_of(&deep_box(&deep)), ["principal.ip", deep.as_str()]);
}

/// An `any` of a test inside another is a box, also where the inner test is the
/// `any` alone: what is around it asks for its answer, not for an element that
/// gives the other one.
#[test]
fn an_any_of_a_test_inside_another_is_a_box() {
    for query in [
        r#"(any $e.principal.ip = "a") = false"#,
        "(any $e.principal.ip and $e.d = 1) = false",
        "(any $e.principal.ip or $e.d = 1) = false",
        "(not any $e.principal.ip) = false",
        "(any of [any $e.principal.ip, $e.d = 1]) = false",
        "(any $e.principal.ip in %l) = false",
        r#"if(any $e.principal.ip, "a", "b") = "a""#,
    ] {
        let module = module_of(query);
        assert_eq!(boxes(&module), ["yaral"], "{query}");
        box_in(query, query);
    }
    // An aggregate reads the rows of a group, where no element stands.
    let inner = r#"max(strings.to_lower(any $e.principal.ip)) = "a""#;
    let query = format!(
        "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
         outcome: $o = ({inner}) condition: $e }}"
    );
    // What it reads is a field that the group does not have, so a box too.
    let both = ["yaral", "yaral.grouped_field"];
    assert_eq!(boxes(&module_of(&query)), both, "{query}");
    box_in(&query, inner);
    // Of an `if` it is only the condition that is a test.
    let query = r#"if($e.d = 1, any $e.principal.ip, "x") = "y""#;
    assert_eq!(boxes(&module_of(query)), [""; 0], "{query}");
}

/// A box that says one answer does for every event is given something of the
/// event, in every case. One that is asked only of literals, with no `$`, `%`,
/// `#` or field in its text, has one answer for all: the cases that have such a
/// box are named here, so that a new one is looked at.
#[test]
fn no_case_has_a_blind_box() {
    let path = root().join("crates/opentide-lower/tests/cases/yaral.json");
    let cases: Vec<Value> = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let mut of_literals = Vec::new();
    for case in &cases {
        let (name, query) = (
            case["name"].as_str().unwrap(),
            case["query"].as_str().unwrap(),
        );
        let module = lower(query).unwrap().module.write();
        for blind in common::blind_boxes(&module) {
            let of: Value = serde_json::from_str(&blind).unwrap();
            let args = of["args"].as_array().unwrap();
            let text = args[0]["const"].as_str();
            assert!(
                args.len() == 1 && text.is_some_and(|text| !text.contains(['$', '%', '#'])),
                "{query}: {blind}"
            );
            of_literals.push(name);
        }
    }
    assert_eq!(
        of_literals,
        [
            "an argument past 32 of strings.coalesce is asked of its box",
            "an argument past 32 of strings.concat is asked of its box",
            "an array of 1001 items is a box",
            "a sum past ten levels is asked of its fields",
            "a field past ten levels is asked of the field",
        ]
    );
}

/// A box that is asked of its text alone, for a variable or a column that names
/// no value, has another answer for each event: it can't say that it has one.
#[test]
fn a_box_of_a_name_alone_declares_nothing() {
    let joined = "$h = $e.principal.hostname $h = $f.principal.hostname";
    for (query, inner) in [
        (
            format!(
                "rule r {{ events: {joined} $x = $e.principal.port + $f.principal.port $x > 5 \
                 match: $h by 5m condition: $e and $f }}"
            ),
            "$x",
        ),
        (
            "rule r { events: $e.principal.hostname = $h $ip = $e.principal.ip \
             match: $h over 5m outcome: $a = if($ip = \"1\", 1, 0) condition: $e }"
                .to_owned(),
            "$ip",
        ),
        (
            "rule r { events: %t.c in %l $e.principal.port = 1 condition: $e }".to_owned(),
            "%t.c",
        ),
        (
            format!(
                "rule r {{ events: {joined} match: $h over 5m condition: $f and {}($e or #e > 3) }}",
                "not ".repeat(9)
            ),
            "$e",
        ),
    ] {
        let of = box_in(&query, inner);
        assert_eq!(asked_of(&of), [inner], "{query}");
        assert_eq!(declared(&of), [None; 3], "{query}: {of:?}");
    }
}

/// A function that is a test is one with its `any`: what is around it asks for
/// its answer, not for an element that gives the other one.
#[test]
fn an_any_in_a_test_that_is_compared_is_a_box() {
    let test = "re.regex(any $e.principal.ip, \"^10\")";
    for whole in [
        format!("{test} = false"),
        format!("false = {test}"),
        format!("{test} != true"),
        format!("{test} > false"),
        format!("{test} = $e.network.tls.established"),
        format!("{test} in %l"),
        format!("cast.as_string({test}) = \"false\""),
        // `= true` is of the outer test, not of the one inside it.
        format!("re.regex(cast.as_string({test}), `false`) = true"),
        "strings.starts_with(any $e.principal.ip, \"10.\") = false".to_owned(),
        "net.ip_in_range_cidr(all $e.principal.ip, \"10.0.0.0/8\") = false".to_owned(),
    ] {
        let module = module_of(&whole);
        assert_eq!(boxes(&module), ["yaral"], "{whole}");
        box_in(&whole, &whole);
    }
    // These say what the test alone does.
    for whole in [
        test.to_owned(),
        format!("not {test}"),
        format!("{test} = true"),
        format!("true = {test}"),
        format!("{test} != false"),
        "(any $e.principal.ip = \"a\") = true".to_owned(),
        "false != (any $e.principal.ip in %l)".to_owned(),
    ] {
        assert_eq!(boxes(&module_of(&whole)), [""; 0], "{whole}");
    }
}

/// The key of a window that is not lowered has a name that no variable has.
#[test]
fn a_window_that_is_a_box_hides_no_variable() {
    let module = module_of(
        "$window = principal.hostname match: $window by 1 ms \
         outcome: $n = count(metadata.id)",
    );
    let keys = |module: &Value| -> Vec<String> {
        having(module, "keys")
            .iter()
            .flat_map(|node| node["keys"].as_array().into_iter().flatten())
            .filter_map(|key| key[0].as_str().map(str::to_owned))
            .collect()
    };
    assert_eq!(keys(&module), ["window", "$window"], "{module}");
    let module = module_of(
        "$h = principal.hostname match: $h by 1 ms outcome: $window = count(metadata.id)",
    );
    assert_eq!(keys(&module), ["h", "$window"], "{module}");
    assert_eq!(having(&module, "aggs")[0]["aggs"][0]["name"], "window");
}

/// `capture` takes no empty pattern, so a call with one is a box, and the rest of the query
/// is none.
#[test]
fn a_capture_by_an_empty_pattern_is_a_box() {
    for name in ["re.capture", "re.capture_all"] {
        let module = module_of(&format!(r#"$e.a = {name}($e.principal.hostname, "")"#));
        assert_ne!(module["plans"]["main"]["node"], "box", "{module}");
        assert_eq!(having(&module, "box").len(), 1, "{module}");
    }
}

/// Google's page has `\0` to `\9` in a replacement and no other escape.
#[test]
fn a_replacement_that_no_page_says_is_a_box() {
    for (new, boxes) in [(r"\1", 0), (r"\2", 1), (r"\.", 1), (r"\\", 0)] {
        let module = module_of(&format!(
            "$e.a = re.replace($e.principal.hostname, `(a)b`, `{new}`)"
        ));
        assert_eq!(having(&module, "box").len(), boxes, "{new}: {module}");
    }
}

/// A search leaves the letter case of a pattern open, but not of one that says it.
#[test]
fn a_pattern_that_ignores_case_has_no_open_case_in_a_search() {
    for (pattern, open) in [("^adm", true), ("(?i)^adm", false)] {
        let module = module_of(&format!(
            r#"re.capture(principal.hostname, "{pattern}") != """#
        ));
        assert_eq!(module.to_string().contains("search_case"), open, "{module}");
    }
}

/// `strings.concat` makes a text of every argument that is no string literal.
#[test]
fn concat_makes_a_text_of_every_argument_but_a_literal() {
    let module = module_of(
        r#"$e.a = strings.concat($e.principal.hostname, "x", `y`, if($e.c = 1, "a", 5), 7)"#,
    );
    let concat = having(&module, "call")
        .into_iter()
        .find(|c| c["call"] == "concat")
        .expect("the concat");
    let cast: Vec<bool> = concat["args"]
        .as_array()
        .expect("its arguments")
        .iter()
        .map(|a| a.get("call").is_some_and(|c| c == "cast") && a["to"] == "string")
        .collect();
    assert_eq!(cast, [true, false, false, true, true], "{module}");
}

/// Different paths have different column names: a key's `"` and `\` are
/// escaped. One key can hold what two keys and their brackets write.
#[test]
fn a_key_that_holds_brackets_has_a_column_of_its_own() {
    let module = module_of(
        r#"$e.additional.fields["a\"][\"b"] = "1" $e.additional.fields["a"]["b"] = "2" $e.additional.fields[`c\d`] = "3""#,
    );
    let columns: Vec<&str> = having(&module, "set")
        .iter()
        .flat_map(|node| node["set"].as_array().into_iter().flatten())
        .filter_map(|column| column[0].as_str())
        .collect();
    assert_eq!(
        columns,
        [
            r#"additional.fields["a\"][\"b"]"#,
            r#"additional.fields["a"]["b"]"#,
            r#"additional.fields["c\\d"]"#,
        ],
        "{module}"
    );
}

/// Above the groups there are the fields that `match` names. Another one is
/// a box, not a column that is never there.
#[test]
fn a_field_that_no_group_has_is_a_box_above_them() {
    let of = |rest: &str| format!("target.port = 1\nmatch:\n principal.ip\n{rest}");
    for rest in [
        "outcome:\n $x = src.port\n",
        "condition:\n src.port = 1\n",
        "dedup:\n src.port\n",
        "order:\n src.port\nlimit:\n 1\n",
        "select:\n src.port\n",
    ] {
        let module = module_of(&of(rest));
        assert_eq!(boxes(&module), ["yaral.grouped_field"], "{rest}");
        let module = module_of(&of(&rest.replace("src.port", "principal.ip")));
        assert_eq!(boxes(&module), [""; 0], "{rest}");
    }
    let rule = "rule r { events: $e.principal.hostname = $h match: $h by 5m condition: $e and $e.target.port = 1 }";
    assert_eq!(boxes(&module_of(rule)), ["yaral.grouped_field"]);
}

/// A group has one value of the field it groups by, and no list of an event.
#[test]
fn a_list_of_an_event_is_a_box_above_the_groups() {
    for (rest, name) in [
        ("condition:\n any principal.ip = \"1\"", "yaral"),
        ("condition:\n ip = \"1\"", "yaral"),
        ("condition:\n namespace = \"1\"", "yaral"),
        (
            "condition:\n group(principal.ip, target.ip) = \"1\"",
            "yaral",
        ),
        (
            "outcome:\n $n = arrays.length(principal.ip)",
            "yaral.grouped_field",
        ),
    ] {
        let module = module_of(&format!("target.port = 1\nmatch:\n principal.ip\n{rest}\n"));
        assert_eq!(boxes(&module)[0], name, "{rest}");
    }
}

/// A stage has its match and outcome variables and its window. One that groups
/// by one path of two events has a column for each, and the path alone names
/// neither.
#[test]
fn a_field_that_a_stage_does_not_have_is_a_box() {
    let of = |by: &str, read: &str| {
        module_of(&format!(
            "stage s {{\n $h = $e.principal.hostname\n $h = $f.principal.hostname\n match:\n {by}\n outcome:\n $n = count($e.metadata.id)\n}}\n$x = $s.{read}\nmatch:\n $x\n"
        ))
    };
    let two = "$e.principal.port, $f.principal.port by 5m";
    let one = "$e.principal.port, $f.target.port by 5m";
    for (by, read, there) in [
        (two, "principal.port", false),
        (two, "n", true),
        (two, "window_start", true),
        (one, "principal.port", true),
        (one, "port", false),
        ("$h", "h", true),
        ("$h", "window_start", false),
    ] {
        let module = of(by, read);
        let boxed: &[&str] = if there { &[] } else { &["yaral.stage_field"] };
        assert_eq!(boxes(&module), boxed, "{by}: {read}");
    }
}

/// How many reads of the column `name` a module has.
fn reads_of(of: &Value, name: &str) -> usize {
    let fields = having(of, "field");
    fields.iter().filter(|o| o["field"] == name).count()
}

/// Each condition on several events is in one join: the first that has them all.
#[test]
fn a_condition_on_two_of_three_events_is_tested_once() {
    let module = module_of(
        "rule r { events: $a.principal.port < $b.principal.port $b.target.port < $c.target.port condition: $a and $b and $c }",
    );
    for field in ["a.principal.port", "b.principal.port", "b.target.port"] {
        assert_eq!(reads_of(&module, field), 1, "{field}");
    }
}

/// `select` asks the entity graph for the column it shows, and reads a
/// detection's field with the types of a detection.
#[test]
fn select_reads_an_entity_and_a_detection() {
    let module = module_of("graph.entity.hostname = \"h\"\nselect:\n graph.entity.ip\n");
    let graph = having(&module, "columns");
    let columns = graph[0]["columns"].as_array().unwrap();
    assert!(columns.iter().any(|c| c == "entity.ip"), "{module}");
    // Also where nothing else says that it is the graph that is searched.
    let module = module_of("select:\n graph.entity.ip\n");
    assert_eq!(having(&module, "name")[0]["name"], "graph", "{module}");
    // A detection's `detection` is repeated, and an event has none.
    let module = module_of("detection.id = \"d\"\nselect:\n detection.detection.rule_name\n");
    assert_eq!(reads_of(&module, "$whole.detection.rule_name"), 1);
}

/// What reads a field of the entity below a repeated one reads the column of
/// the fields down to that repeated one, and the entity graph is asked for that
/// column and no other.
#[test]
fn a_list_below_a_repeated_field_of_the_graph_asks_for_the_column_it_reads() {
    for (query, read) in [
        (
            "arrays.length($g.graph.entity.labels.key) = 1",
            "entity.labels",
        ),
        ("any $g.graph.entity.labels.key = \"x\"", "entity.labels"),
        ("arrays.length($g.graph.entity.ip) = 1", "entity.ip"),
        // An index ends the fields that are read as a column.
        (
            "arrays.length($g.graph.entity.labels[0].key) = 1",
            "entity.labels",
        ),
    ] {
        let module = module_of(query);
        let columns = having(&module, "columns");
        let graph: Vec<&str> = columns[0]["columns"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(Value::as_str)
            .filter(|name| !name.starts_with("metadata."))
            .collect();
        assert_eq!(graph, [read], "{query}: {module}");
    }
}

/// A sort that is left out reads nothing: a repeated field read for it would
/// be a row for each of its values.
#[test]
fn a_sort_that_nothing_cuts_reads_no_field() {
    let query = "target.port = 1\norder:\n principal.ip\n";
    let expands = |query: &str| {
        let module = module_of(query);
        having(&module, "node")
            .iter()
            .filter(|o| o["node"] == "expand")
            .count()
    };
    // What a `limit` without a number keeps is not known, so nothing says that
    // the sort changes no row.
    let left_out = |query: &str| lower(query).unwrap().left_out.len();
    assert_eq!(left_out(query), 1);
    assert_eq!(left_out(&format!("{query}limit:\n")), 0);
    assert_eq!(expands(query), 0);
    assert_eq!(expands(&format!("{query}limit:\n 1\n")), 1);
}

/// What a stage shows is left out, and said so.
#[test]
fn a_stage_says_that_what_it_shows_is_left_out() {
    let of = |rest: &str| {
        let query = format!("stage s {{ principal.port = 1 {rest} }}\n$s.principal.port = 1");
        lower(&query).unwrap().left_out.len()
    };
    assert_eq!(of(""), 0);
    assert_eq!(of("select: principal.port"), 1);
    assert_eq!(of("unselect: principal.port"), 1);
    // So nothing in them makes the stage a box.
    for shown in [
        "select: principal.port select: principal.ip",
        "select: principal.port, principal.port",
    ] {
        let query = format!(
            "stage s {{ principal.port = 1 match: principal.port {shown} }}\n$s.principal.port = 1"
        );
        assert_eq!(boxes(&module_of(&query)), [""; 0], "{query}");
    }
}

/// A field without a variable is named by its path, also beside the same path
/// of a variable.
#[test]
fn a_bare_field_beside_one_of_a_variable_keeps_its_name() {
    let of = "metadata.product_name";
    let module = module_of(&format!("{of} = $g.graph.{of}\nmatch: {of}, $g.graph.{of}"));
    let groups = having(&module, "node");
    let group = groups.iter().find(|o| o["node"] == "group").unwrap();
    let by = group["keys"].as_array().unwrap();
    let names: Vec<&str> = by.iter().filter_map(|b| b[0].as_str()).collect();
    assert_eq!(names, [of, "g.metadata.product_name"], "{module}");
}

/// An outcome variable is a column of the groups, which `unselect` leaves out.
#[test]
fn unselect_leaves_out_an_outcome_variable() {
    let module = module_of(
        "target.port = 1\nmatch: principal.port\noutcome: $n = count(metadata.id)\nunselect: $n",
    );
    assert_eq!(
        module["plans"]["main"]["drop"],
        serde_json::json!(["n"]),
        "{module}"
    );
}

/// Each column is left out once, however many keys of its map are named.
#[test]
fn unselect_of_many_keys_names_each_column_once() {
    let keys: Vec<String> = (0..50)
        .map(|n| format!("additional.fields[\"k{n}\"]"))
        .collect();
    let tests: Vec<String> = keys.iter().map(|key| format!("{key} = \"1\"")).collect();
    let module = module_of(&format!(
        "{}\nunselect: {}",
        tests.join("\n"),
        keys.join(", ")
    ));
    let dropped = module["plans"]["main"]["drop"].as_array().unwrap();
    assert_eq!(dropped.len(), 51, "{dropped:?}");
}

/// The calls of `coalesce` in a module whose first argument has the column
/// `field`, or a cast of it, with the second argument.
fn coalesced<'m>(of: &'m Value, field: &str) -> Vec<&'m Value> {
    having(of, "call")
        .into_iter()
        .filter(|o| o["call"] == "coalesce")
        .filter(|o| {
            let first = &o["args"][0];
            first["field"] == field || first["args"][0]["field"] == field
        })
        .map(|o| &o["args"][1])
        .collect()
}

/// An event that a detection may have none of reads its id and its time in whole
/// seconds as their zero values where its rows are above the join, and as they
/// are where the join tests them: there the row of the other side is there.
#[test]
fn the_id_and_time_of_an_absent_event_have_zero_values_only_above_the_join() {
    let above = module_of(
        "rule r { events: $x = $a.principal.hostname $x = $c.principal.hostname \
         match: $x by 5m outcome: $o = max($c.metadata.event_timestamp.seconds) \
         condition: $a and !$c }",
    );
    let zeros = coalesced(&above, "c.$time");
    assert_eq!(zeros.len(), 1, "{above}");
    assert_eq!(zeros[0]["const"], 0, "{above}");
    for join in [
        "$a.metadata.id != $c.metadata.id",
        "$a.metadata.event_timestamp.seconds > $c.metadata.event_timestamp.seconds",
    ] {
        let module = module_of(&format!(
            "rule r {{ events: $x = $a.principal.hostname $x = $c.principal.hostname {join} \
             match: $x by 5m condition: $a and !$c }}"
        ));
        for column in ["a.$id", "c.$id", "a.$time", "c.$time"] {
            assert_eq!(coalesced(&module, column).len(), 0, "{join}: {module}");
        }
    }
}

/// A list that a function of arrays takes counts as a level of the ten that are
/// lowered, as any other argument does.
#[test]
fn the_lists_of_a_function_of_arrays_count_as_levels() {
    let nested = |levels: usize| {
        format!(
            "arrays.length({}[1]{}) = 1",
            "arrays.concat(".repeat(levels),
            ", [2])".repeat(levels)
        )
    };
    assert_eq!(boxes(&module_of(&nested(3))), [""; 0]);
    let module = module_of(&nested(12));
    // The three calls past the tenth level are boxes, each of its own text.
    assert_eq!(boxes(&module), ["yaral"; 3], "{module}");
}

/// A placeholder alone in a condition says that a group has a value for it: the
/// count of its values is more than none.
#[test]
fn a_placeholder_alone_in_a_condition_has_a_value_in_the_group() {
    let module =
        module_of("rule r { events: $p = $e.principal.hostname match: $p over 5m condition: $p }");
    let counts: Vec<&Map<String, Value>> = having(&module, "op")
        .into_iter()
        .filter(|test| test["test"]["field"] == "$count.p")
        .collect();
    assert_eq!(counts.len(), 1, "{module}");
    assert_eq!(counts[0]["op"], "gt", "{module}");
    assert_eq!(counts[0]["values"][0]["const"], 0, "{module}");
}

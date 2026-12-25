//! yaral.

use opentide_lower::yaral::{lower, profile};
use opentide_yaral::catalog::Functions;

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

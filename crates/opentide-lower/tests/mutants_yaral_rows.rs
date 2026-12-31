//! YARA-L: grouped fields, outcomes, windows over stages, exclusions, depth and names of
//! columns.

use std::fmt::Write as _;

use opentide_lower::yaral::lower;

fn module(query: &str) -> String {
    let lowered = lower(query).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    let written = lowered.module.write();
    let mut parts = written.split("\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let _ = write!(
            out,
            "{}",
            part.split_once(']').map_or("", |(_, after)| after)
        );
    }
    out
}

fn rule(events: &str, outcome: &str) -> String {
    format!("rule r {{ events: $e.metadata.event_type = \"A\" {events} {outcome} condition: $e }}")
}

#[test]
fn each_grouped_field_stands_for_the_fields_that_the_reference_lists() {
    for (name, field) in [
        ("domain", "network.dns_domain"),
        ("email", "network.email.from"),
        ("file_path", "target.process.file.full_path"),
        ("hash", "target.process.file.sha256"),
        ("hostname", "target.hostname"),
        ("ip", "observer.ip"),
        ("namespace", "principal.namespace"),
        ("process_id", "principal.process.pid"),
    ] {
        let module = module(&format!("{name} = \"x\""));
        assert!(
            module.contains(&format!("[\"{field}\"")),
            "{name}: {module}"
        );
        assert!(!module.contains("\"box\""), "{name}: {module}");
    }
    // Any other word that stands alone is no field.
    assert!(module("zzz = \"x\"").contains("\"box\":\"yaral\""));
}

#[test]
fn an_outcome_that_reads_one_of_the_same_step_is_a_step_of_its_own() {
    let two = |module: &str, first: &str| module.contains(&format!("]],}},\"set\":[[\"{first}\""));
    let module_of = |outcome: &str| module(&rule("", outcome));
    // Read in the arguments of a call, which are a list.
    assert!(two(&module_of("outcome: $a = 1 $b = $a + 1"), "b"));
    // A text that is the name of an earlier column reads nothing.
    let text = module_of("outcome: $a = 1 $c = \"a\"");
    assert!(
        text.contains("[\"a\",{\"const\":1,}],[\"c\",{\"const\":\"a\",}]"),
        "{text}"
    );
}

#[test]
fn an_outcome_that_reads_no_other_is_an_aggregate_of_its_rows() {
    let module = module(&rule(
        "",
        "outcome: $a = count($e.metadata.id) $b = \"lit\"",
    ));
    assert!(
        module.contains("{\"name\":\"b\",\"agg\":\"any\""),
        "{module}"
    );
}

/// A window of the query over the rows of a stage is one window where each block of the
/// stage is inside one of its own: tumbling, a multiple of the block, and blocks that fit a
/// day.
#[test]
fn a_window_over_a_stages_windows_needs_each_block_inside_one() {
    let query = |block: &str, outer: &str| {
        format!(
            "stage s {{\n  $h = principal.hostname\n  match:\n    $h {block}\n  outcome:\n    $n = count(metadata.id)\n}}\n$h = $s.h\nmatch:\n  $h {outer}\noutcome:\n  $m = sum($s.n)"
        )
    };
    let boxed = |block, outer| module(&query(block, outer)).contains("\"box\":\"yaral.window\"");
    assert!(!boxed("by 5m", "by 10m"));
    assert!(!boxed("by 1d", "by 1d"));
    for (block, outer) in [
        // Not a multiple of the block; hop windows; a block that does not divide a day.
        ("by 5m", "by 7m"),
        ("by 5m", "over 10m"),
        ("by 7s", "by 14s"),
        // No time at all, of the query or of the stage.
        ("by 5m", "by 0m"),
        ("by 0m", "by 5m"),
    ] {
        assert!(boxed(block, outer), "{block}, {outer}");
    }
}

#[test]
fn a_graph_exclude_joins_one_data_table() {
    let query = |second: &str| {
        format!(
            "rule r {{ setup: graph_exclude($g.graph.entity.ip = %t.a and $g.graph.entity.hostname = {second}) events: $e.metadata.event_type = \"A\" $e.target.ip = $i $g.graph.entity.ip = $i match: $i by 1h condition: $e and $g }}"
        )
    };
    let anti = "\"kind\":\"anti\"";
    let lowered = |second: &str| {
        lower(&query(second))
            .unwrap_or_else(|e| panic!("{e:?}"))
            .module
            .write()
    };
    assert!(lowered("%t.b").contains(anti));
    assert!(!lowered("%u.b").contains(anti));
}

/// Calls nest so deep in an aggregate as anywhere: the aggregate counts.
#[test]
fn what_an_aggregate_reads_is_one_level_deeper() {
    let nested = |levels: usize| {
        let mut of = "$e.principal.hostname".to_owned();
        for _ in 0..levels {
            of = format!("strings.to_lower({of})");
        }
        of
    };
    // Each of the two percentiles that a median picks between reads its own.
    for (aggregate, reads) in [("max({})", 1), ("window.median({}, false)", 2)] {
        let boxes = |levels| {
            let outcome = format!("outcome: $a = {}", aggregate.replace("{}", &nested(levels)));
            module(&rule("", &outcome))
                .matches("\"box\":\"yaral\"")
                .count()
        };
        assert_eq!(boxes(8), 0, "{aggregate}");
        assert_eq!(boxes(9), reads, "{aggregate}");
    }
}

/// In a box, only the part that `any` or `all` is at is one element: another repeated field
/// is its whole list.
#[test]
fn a_box_reads_the_element_of_the_quantified_part_alone() {
    let module = module(
        "rule r { events: strings.nope(any $e.principal.ip, all $e.target.ip) condition: $e }",
    );
    assert!(
        module.contains("{\"element\":\"$m1\",},{\"field\":\"target.ip\",}"),
        "{module}"
    );
}

#[test]
fn a_column_that_a_table_is_written_has_the_fields_path_as_its_name() {
    let module =
        module("$e.principal.hostname = \"1\" export: %t.write_row($e.principal.hostname)");
    assert!(module.contains("\"%t.principal.hostname\""), "{module}");
}

//! What `read` refuses in lengths, aggregates, keys, sequences and
//! `format_number`, each beside the nearest module that it takes.
//!
//! Verus: out of scope (rule 1): tests

#![expect(clippy::panic, reason = "a module read the wrong way fails the test")]

use opentide_mir::read;

const SOURCE: &str = r#"{"node": "source", "name": "events"}"#;
const BY_TIME: &str = r#"[{"by": {"field": "$time"}, "dir": "asc", "missing": "first"}]"#;

const NEGATIVE: &str = "a length is not negative";
const SKIP_MISSING: &str = "`skip_missing` is for a `first` or a `last`";
const EMPTY: &str = "`empty` is a plain value of a `sum`, `avg`, `min` or `max`, or `list` or `missing` of a `list` or `set`";
const COUNTS_PLACES: &str =
    "an aggregate lacks something, counts places and has a `where`, or has the name of another";
const CALL: &str = r#"{"call""#;
const NOTHING_GIVES: &str = "a plan reads a name that nothing gives it";

/// A module whose plan `main` is this.
fn of_plan(plan: &str) -> String {
    format!(
        r#"{{"mir": "1.0", "language": "test", "profile": "test/1",
            "plans": {{"main": {plan}}}, "alert": null}}"#
    )
}

/// A module with this alert level.
fn of_alert(alert: &str) -> String {
    format!(
        r#"{{"mir": "1.0", "language": "test", "profile": "test/1",
            "plans": {{"main": {SOURCE}}}, "alert": {alert}}}"#
    )
}

/// An alert level with this schedule and these other keys.
fn alert(schedule: &str, more: &str) -> String {
    of_alert(&format!(
        r#"{{"schedule": {schedule}, "unit": "event"{more}}}"#
    ))
}

/// An alert level that runs every five minutes and has these other keys.
fn every_5m(more: &str) -> String {
    alert(r#"{"every": "5m", "lookback": "5m"}"#, more)
}

fn open(candidates: &str) -> String {
    format!(r#"{{"open": {candidates}, "id": "x:y", "reason": "r"}}"#)
}

fn from_rule(value: &str) -> String {
    format!(r#"{{"value": {value}, "from": "rule"}}"#)
}

/// Where the text after `key` starts.
fn after(text: &str, key: &str) -> usize {
    text.find(key).map_or(usize::MAX, |at| at + key.len())
}

/// Where the first text like this starts.
fn place(text: &str, part: &str) -> usize {
    text.find(part).unwrap_or(usize::MAX)
}

/// Where a field of the row of the step with this name is read.
fn read_of(text: &str, name: &str) -> usize {
    place(text, &format!(r#"{{"field": "u", "of": "{name}"}}"#))
}

/// Where the plan `main` starts.
fn main_plan(text: &str) -> usize {
    after(text, r#""main": "#)
}

#[track_caller]
fn accepted(text: &str) {
    if let Err(problems) = read(text) {
        panic!("{problems:?}: {text}");
    }
}

/// The module has this one problem, about this name, at this place.
#[track_caller]
fn refused_about(text: &str, says: &str, name: Option<&str>, at: usize) {
    let Err(problems) = read(text) else {
        panic!("taken: {text}");
    };
    let found: Vec<_> = problems
        .iter()
        .map(|p| (p.says, p.name.as_deref(), p.at))
        .collect();
    assert_eq!(found, [(says, name, at)], "{text}");
}

#[track_caller]
fn refused(text: &str, says: &str, at: usize) {
    refused_about(text, says, None, at);
}

/// Every key that takes a duration, as a module with `@` for its value, and
/// whether 0 may stand there.
fn duration_keys() -> Vec<(String, bool)> {
    let sequence = |step: &str, within: &str| {
        of_plan(&format!(
            r#"{{"node": "sequence", "steps": [{{"name": "a", "input": {SOURCE}, "by": []{step}}}],
                "order": {BY_TIME}, "ties": "pick", "within": {within}, "edge": "stays",
                "pick": "every"}}"#
        ))
    };
    let hop = |size: &str, step: &str| {
        of_plan(&format!(
            r#"{{"node": "hop", "input": {SOURCE}, "time": {{"field": "t"}}, "size": {size},
                "step": {step}, "as": ["s", "e"]}}"#
        ))
    };
    let every = |key: &str| every_5m(&format!(", {key}"));
    let schedule = |of: &str| alert(of, "");
    vec![
        (sequence("", "@"), true),
        (
            sequence(r#", "times": 2, "within": @, "edge": "stays""#, r#""1h""#),
            true,
        ),
        (hop("@", r#""1m""#), false),
        (hop(r#""1m""#, "@"), false),
        (schedule(r#"{"every": @, "lookback": "5m"}"#), false),
        (schedule(r#"{"every": "5m", "lookback": @}"#), true),
        (
            schedule(r#"{"every": "5m", "lookback": "5m", "delay": @}"#),
            true,
        ),
        (
            schedule(r#"{"every": "5m", "lookback": "5m", "snap": @}"#),
            false,
        ),
        (
            schedule(r#"{"every": "5m", "lookback": "5m", "reruns": [@]}"#),
            true,
        ),
        (schedule(r#"{"stream": true, "lookback": @}"#), true),
        (schedule(r#"{"stream": true, "delay": @}"#), true),
        (every(r#""cap": {"n": 2, "per": @, "past": "drop"}"#), false),
        (every(r#""dedup": {"open_for": @}"#), true),
        (every(r#""dedup": {"open_for": "1h", "at_most": @}"#), true),
        (every(r#""dedup": {"by": "events", "for": @}"#), true),
        (
            every(r#""suppression": {"by": [], "missing_key": "drop", "what": "alert", "for": @}"#),
            true,
        ),
        (every(r#""guardrails": [{"n": 2, "per": @}]"#), false),
    ]
}

#[test]
fn a_duration_limit_is_never_negative() {
    for (module, zero) in duration_keys() {
        let at = module.find('@').unwrap_or(usize::MAX);
        for bad in [r#""-5m""#, r#""-0s""#] {
            for value in [
                bad.to_owned(),
                open(&format!("[\"5m\", {bad}]")),
                from_rule(bad),
            ] {
                let text = module.replace('@', &value);
                let within = value.find(bad).unwrap_or(usize::MAX);
                refused(&text, NEGATIVE, at + within);
            }
        }
        for good in [
            r#""5m""#.to_owned(),
            open(r#"["5m", "6m"]"#),
            from_rule(r#""5m""#),
        ] {
            accepted(&module.replace('@', &good));
        }
        if zero {
            accepted(&module.replace('@', r#""0s""#));
        }
    }
}

#[test]
fn every_snap_and_the_per_of_a_cap_or_a_guardrail_are_above_0() {
    let keys = [
        (
            alert(r#"{"every": @, "lookback": "5m"}"#, ""),
            "a schedule's `every` is above 0",
        ),
        (
            alert(r#"{"every": "5m", "lookback": "5m", "snap": @}"#, ""),
            "what the ends of a run are cut to must be above 0",
        ),
        (
            every_5m(r#", "cap": {"n": 2, "per": @, "past": "drop"}"#),
            "the `per` of a `cap` is above 0",
        ),
        (
            every_5m(r#", "guardrails": [{"n": 2, "per": "1h"}, {"n": 2, "per": @}]"#),
            "the `per` of a guardrail is above 0",
        ),
    ];
    for (module, says) in keys {
        for zero in [
            r#""0s""#.to_owned(),
            from_rule(r#""0s""#),
            open(r#"["5m", "0s"]"#),
            open(r#"["0s", "5m"]"#),
        ] {
            // A rule of the alert level as a whole points at the start of the module.
            refused(&module.replace('@', &zero), says, 0);
        }
        accepted(&module.replace('@', r#""1ns""#));
        accepted(&module.replace('@', &open(r#"["1ns", "5m"]"#)));
    }
}

#[test]
fn max_gap_max_span_and_the_max_of_a_bound_are_never_negative() {
    let session = |key: &str| {
        of_plan(&format!(
            r#"{{"node": "session", "input": {SOURCE}, "partition": [], "order": {BY_TIME},
                "time": {{"field": "$time"}}, "{key}": @, "edge": "stays", "as": "s"}}"#
        ))
    };
    let bound = of_plan(SOURCE).replace(
        r#""alert""#,
        r#""bounds": [{"name": "n", "max": @, "reason": "r"}], "alert""#,
    );
    for module in [session("max_gap"), session("max_span"), bound] {
        let at = module.find('@').unwrap_or(usize::MAX);
        for bad in ["-5", "-0.5", r#""-5m""#, r#""-0s""#] {
            for value in [bad.to_owned(), open(&format!("[5, {bad}]")), from_rule(bad)] {
                let text = module.replace('@', &value);
                let within = value.find(bad).unwrap_or(usize::MAX);
                refused(&text, NEGATIVE, at + within);
            }
        }
        for good in ["0", "0.0", "-0.0", r#""0s""#, "5", "0.5", r#""5m""#] {
            accepted(&module.replace('@', good));
            accepted(&module.replace('@', &open(&format!("[5, {good}]"))));
            accepted(&module.replace('@', &from_rule(good)));
        }
    }
}

#[test]
fn the_width_of_a_bin_may_be_negative() {
    for width in [
        "-5".to_owned(),
        "-0.5".to_owned(),
        r#""-5m""#.to_owned(),
        open("[-5, 5]"),
        from_rule("-5"),
    ] {
        accepted(&of_plan(&format!(
            r#"{{"node": "map", "input": {SOURCE}, "set": [["x",
                {{"call": "bin", "args": [{{"field": "n"}}], "width": {width}}}]]}}"#
        )));
    }
}

const AGGREGATES: [&str; 18] = [
    "count",
    "distinct",
    "sum",
    "avg",
    "min",
    "max",
    "stdev",
    "variance",
    "percentile",
    "first",
    "last",
    "any",
    "list",
    "set",
    "row_number",
    "rank",
    "lag",
    "lead",
];

/// A window with one aggregate of this kind, which has what it needs, and
/// these other keys.
fn aggregate(kind: &str, more: &str) -> String {
    let of = r#", "of": {"field": "n"}"#;
    let needs = match kind {
        "count" | "row_number" | "rank" => String::new(),
        "stdev" | "variance" => format!(r#"{of}, "over": "sample""#),
        "percentile" if more.starts_with(r#", "p""#) => format!(r#"{of}, "method": "nearest""#),
        "percentile" => format!(r#"{of}, "p": 50, "method": "nearest""#),
        "first" | "last" => format!(r#"{of}, "order": {BY_TIME}"#),
        _ => of.to_owned(),
    };
    of_plan(&format!(
        r#"{{"node": "window", "input": {SOURCE}, "partition": [], "order": {BY_TIME},
            "frame": "all", "aggs": [{{"name": "x", "agg": "{kind}"{needs}{more}}}]}}"#
    ))
}

#[test]
fn skip_missing_is_for_first_and_last_alone() {
    for kind in AGGREGATES {
        accepted(&aggregate(kind, ""));
        for value in ["true", "false"] {
            let text = aggregate(kind, &format!(r#", "skip_missing": {value}"#));
            if matches!(kind, "first" | "last") {
                accepted(&text);
            } else {
                refused(&text, SKIP_MISSING, after(&text, r#""skip_missing": "#));
            }
        }
    }
}

#[test]
fn empty_is_a_plain_value_that_its_aggregate_takes() {
    let any_value = [
        "0",
        "-1.5",
        r#""none""#,
        r#""""#,
        r#""list""#,
        r#""missing""#,
        "true",
        "false",
        "null",
        "[]",
        "[1]",
        "{}",
        r#"{"const": 0}"#,
    ];
    let open_value = open("[0, 1]");
    for kind in AGGREGATES {
        for value in any_value.into_iter().chain([open_value.as_str()]) {
            let takes = match kind {
                "sum" | "avg" | "min" | "max" => !value.starts_with(['n', '[', '{']),
                "list" | "set" => matches!(value, r#""list""# | r#""missing""#),
                _ => false,
            };
            let text = aggregate(kind, &format!(r#", "empty": {value}"#));
            if takes {
                accepted(&text);
            } else {
                refused(&text, EMPTY, after(&text, r#""empty": "#));
            }
        }
    }
}

#[test]
fn a_percentile_is_from_0_to_100() {
    let p = |value: &str| aggregate("percentile", &format!(r#", "p": {value}"#));
    for good in ["0", "0.0", "-0.0", "33.3", "100", "100.0"] {
        accepted(&p(good));
    }
    for bad in ["-1", "-0.5", "100.5", "101"] {
        let text = p(bad);
        refused(
            &text,
            "a percentile is from 0 to 100",
            after(&text, r#""p": "#),
        );
    }
    // Also where no aggregate reads it.
    accepted(&aggregate("count", r#", "p": 5"#));
    let text = aggregate("count", r#", "p": 500"#);
    let at = after(&text, r#""p": "#);
    refused(&text, "a percentile is from 0 to 100", at);
}

#[test]
fn rank_within_is_for_a_percentile() {
    for kind in AGGREGATES {
        accepted(&aggregate(kind, r#", "estimate": {"exact_up_to": 5}"#));
        let text = aggregate(kind, r#", "estimate": {"rank_within": 1}"#);
        if kind == "percentile" {
            accepted(&text);
        } else {
            let at = after(&text, r#""rank_within": "#);
            refused(&text, "`rank_within` is for a `percentile`", at);
        }
    }
}

#[test]
fn an_aggregate_that_counts_places_has_no_where() {
    for kind in AGGREGATES {
        let text = aggregate(kind, r#", "where": {"lit": true}"#);
        if matches!(kind, "row_number" | "rank" | "lag" | "lead") {
            refused(&text, COUNTS_PLACES, main_plan(&text));
        } else {
            accepted(&text);
        }
    }
}

#[test]
fn the_candidates_of_an_open_list_key_are_listed() {
    let nodes = [
        format!(
            r#"{{"node": "group", "input": {SOURCE}, "keys": [["a", {{"field": "u"}}]],
                "aggs": [], "missing_key": "drop", "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "keep", "input": {SOURCE}, "n": 1, "order": [],
                "per": [{{"field": "u"}}], "missing_key": "drop", "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "window", "input": {SOURCE}, "partition": [{{"field": "u"}}],
                "missing_key": "drop", "order": [], "frame": "all",
                "aggs": [{{"name": "x", "agg": "count"}}], "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "session", "input": {SOURCE}, "partition": [{{"field": "u"}}],
                "missing_key": "drop", "order": {BY_TIME}, "time": {{"field": "$time"}},
                "as": "s", "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "scan", "input": {SOURCE}, "partition": [{{"field": "u"}}],
                "missing_key": "drop", "order": {BY_TIME}, "state": [["n", {{"const": 0}}]],
                "steps": [{{"when": {{"lit": true}}, "set": [["n", {{"const": 1}}]]}}],
                "emit": {{"lit": true}}, "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "join", "kind": "inner", "left": {SOURCE}, "right": {SOURCE},
                "on": [[{{"field": "u"}}, {{"field": "u"}}]], "missing_key": "drop",
                "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "sequence",
                "steps": [{{"name": "a", "input": {SOURCE}, "by": [{{"field": "u"}}]}}],
                "order": {BY_TIME}, "ties": "pick", "within": null, "pick": "every",
                "missing_key": "drop", "list_key": @}}"#
        ),
        // Also where there is no key.
        format!(
            r#"{{"node": "keep", "input": {SOURCE}, "n": 1, "order": [], "per": [],
                "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "window", "input": {SOURCE}, "partition": [], "order": [],
                "frame": "all", "aggs": [{{"name": "x", "agg": "count"}}], "list_key": @}}"#
        ),
        format!(
            r#"{{"node": "join", "kind": "inner", "left": {SOURCE}, "right": {SOURCE},
                "on": [], "list_key": @}}"#
        ),
    ];
    for node in nodes {
        let module = of_plan(&node);
        for good in [r#""whole""#.to_owned(), open(r#"["whole", "missing"]"#)] {
            accepted(&module.replace('@', &good));
        }
        let text = module.replace('@', &open(r#""any""#));
        let says = "the candidates of an open `list_key` are listed";
        refused(&text, says, main_plan(&text));
    }
}

/// A sequence of these steps, within this long, with these other keys.
fn sequence(steps: &[String], within: &str, more: &str) -> String {
    let steps = steps.join(", ");
    of_plan(&format!(
        r#"{{"node": "sequence", "steps": [{steps}], "order": {BY_TIME}, "ties": "pick",
            "within": {within}, "edge": "stays", "pick": "every"{more}}}"#
    ))
}

fn step(name: &str, more: &str) -> String {
    format!(r#"{{"name": "{name}", "input": {SOURCE}, "by": []{more}}}"#)
}

#[test]
fn a_forbidden_last_step_needs_settled() {
    let wanted = step("a", "");
    let forbidden = step("no", r#", "forbid": true"#);
    let last = [wanted.clone(), forbidden.clone()];
    let text = sequence(&last, r#""1h""#, "");
    let says = "a forbidden last step needs `settled`";
    refused(&text, says, main_plan(&text));
    for settled in ["true", "false"] {
        accepted(&sequence(
            &last,
            r#""1h""#,
            &format!(r#", "settled": {settled}"#),
        ));
    }
    accepted(&sequence(
        &[forbidden.clone(), wanted.clone()],
        r#""1h""#,
        "",
    ));
    accepted(&sequence(
        &[
            wanted.clone(),
            forbidden,
            wanted.replace(r#""a""#, r#""b""#),
        ],
        r#""1h""#,
        "",
    ));
}

#[test]
fn the_keys_of_until_and_of_the_steps_have_one_length() {
    let by = |n: usize| vec![r#"{"field": "u"}"#; n].join(", ");
    let of = |steps: usize, until: usize| {
        let step = step("a", "").replace(r#""by": []"#, &format!(r#""by": [{}]"#, by(steps)));
        let more = format!(
            r#", "missing_key": "drop", "until": {{"input": {SOURCE}, "by": [{}], "edges": "()"}}"#,
            by(until)
        );
        sequence(&[step], "null", &more)
    };
    let says = "the keys of `until` and of the steps differ in length";
    for (steps, until) in [(0, 1), (1, 0), (1, 2), (2, 1)] {
        let text = of(steps, until);
        refused(&text, says, main_plan(&text));
    }
    for many in 0..3 {
        accepted(&of(many, many));
    }
}

#[test]
fn a_suppression_by_terms_needs_missing_key() {
    let of = |by: &str, more: &str| {
        every_5m(&format!(
            r#", "suppression": {{"for": "1h", "by": [{by}], "what": "alert"{more}}}"#
        ))
    };
    let (key, drop) = (r#"{"field": "u"}"#, r#", "missing_key": "drop""#);
    refused(
        &of(key, ""),
        "a `suppression` by terms needs a `missing_key`",
        0,
    );
    for text in [of(key, drop), of("", ""), of("", drop)] {
        accepted(&text);
    }
}

#[test]
fn settled_true_needs_within() {
    let wanted = step("a", "");
    let forbidden = step("no", r#", "forbid": true"#);
    for steps in [vec![wanted.clone()], vec![wanted, forbidden]] {
        let with =
            |within, settled: &str| sequence(&steps, within, &format!(r#", "settled": {settled}"#));
        for settled in ["true".to_owned(), open("[false, true]")] {
            let text = with("null", &settled);
            refused(&text, "`settled: true` needs `within`", main_plan(&text));
            accepted(&with(r#""1h""#, &settled));
        }
        accepted(&with(r#""1h""#, &open(r#""any""#)));
        for settled in ["false".to_owned(), open("[false, false]")] {
            accepted(&with("null", &settled));
        }
        // An `any` lists no `true`. The answer to it may still not be one.
        accepted(&with("null", &open(r#""any""#)));
    }
}

/// A `where` that reads the row of another step.
fn reads_row_of(name: &str) -> String {
    format!(
        r#", "where": {{"test": {{"field": "u"}}, "op": "eq",
            "values": [{{"field": "u", "of": "{name}"}}], "missing": false}}"#
    )
}

/// The steps `a`, `no`, `b` and `never`, of which `no` and `never` are
/// forbidden; the step `from` reads the row of the step `of`.
fn reading(from: &str, of: &str) -> String {
    let steps = ["a", "no", "b", "never"].map(|name| {
        let mut more = String::new();
        if matches!(name, "no" | "never") {
            more.push_str(r#", "forbid": true"#);
        }
        if name == from {
            more.push_str(&reads_row_of(of));
        }
        step(name, &more)
    });
    sequence(&steps, r#""1h""#, r#", "settled": false"#)
}

#[track_caller]
fn no_row(from: &str, of: &str) {
    let text = reading(from, of);
    refused_about(&text, NOTHING_GIVES, Some(of), read_of(&text, of));
}

#[test]
fn a_where_of_a_step_names_earlier_steps_that_find_events() {
    accepted(&reading("b", "a"));
    no_row("a", "a");
    no_row("a", "b");
    no_row("b", "b");
    no_row("b", "no");
}

#[test]
fn a_where_of_a_forbidden_step_names_any_step_that_finds_events() {
    accepted(&reading("no", "a"));
    accepted(&reading("no", "b"));
    accepted(&reading("never", "a"));
    no_row("no", "no");
    no_row("no", "never");
    no_row("never", "no");
    // The first step too: no `never` before an `a`.
    let first = |of: &str| {
        let never = step("never", &format!(r#", "forbid": true{}"#, reads_row_of(of)));
        sequence(&[never, step("a", ""), step("b", "")], r#""1h""#, "")
    };
    accepted(&first("a"));
    accepted(&first("b"));
    let text = first("never");
    refused_about(&text, NOTHING_GIVES, Some("never"), read_of(&text, "never"));
}

/// A `format_number` with these options.
fn format_number(options: &str) -> String {
    format!(r#"{{"call": "format_number", "args": [{{"field": "n"}}]{options}}}"#)
}

#[test]
fn format_number_takes_a_width_or_a_separator_and_a_complement_has_a_base() {
    let map = |options: &str| {
        of_plan(&format!(
            r#"{{"node": "map", "input": {SOURCE}, "set": [["x", {}]]}}"#,
            format_number(options)
        ))
    };
    let both = r#", "width": 8, "separator": ",""#;
    let text = map(both);
    let says = "`width` and `separator` are not for one number";
    refused(&text, says, place(&text, CALL));
    for options in [
        r#", "negative": "complement_32""#,
        r#", "negative": "complement_64""#,
        r#", "negative": "complement_32", "base": 10"#,
    ] {
        let text = map(options);
        refused(&text, "a complement is not in base 10", place(&text, CALL));
    }
    for options in [
        r#", "width": 8"#,
        r#", "separator": ",""#,
        r#", "negative": "sign""#,
        r#", "negative": "sign", "base": 10"#,
        r#", "negative": "complement_32", "base": 16"#,
        r#", "negative": "complement_64", "base": 16"#,
        r#", "negative": "complement_32", "base": 8"#,
        r#", "negative": "complement_64", "base": 2"#,
    ] {
        accepted(&map(options));
    }
    // The same in the alert level.
    let payload = |options: &str| {
        every_5m(&format!(
            r#", "payload": [["x", {}]]"#,
            format_number(options)
        ))
    };
    let text = payload(both);
    refused(&text, says, place(&text, CALL));
    accepted(&payload(r#", "width": 8"#));
}

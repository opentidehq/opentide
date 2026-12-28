//! Whether the value that is found for a part is the one that the part is read
//! from. A test of the module `placed`, which is private; it stands here because
//! it reads the fixtures, and no source of this crate reads a file.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use super::{own_json, terms_of_alert_json};
use crate::form::{plan, predicate, step, term};
use crate::shape::find;
use crate::{Json, Kind, Part, all_parts, parts, parts_of_alert, read};

/// The name of the variant of a value that is shown.
fn variant(shown: &str) -> &str {
    shown.split([' ', '(', '{']).next().unwrap_or(shown)
}

/// A part as it is shown, and as its value is read by the reader of its
/// kind.
fn shown(part: Part<'_>, j: &Json) -> (&'static str, String, String) {
    match part {
        Part::Plan(p) => (
            "plan",
            format!("{p:?}"),
            format!("{:?}", plan(j, 64).unwrap()),
        ),
        Part::Step(s) => (
            "step",
            format!("{s:?}"),
            format!("{:?}", step(j, 64).unwrap()),
        ),
        Part::Predicate(p) => (
            "predicate",
            format!("{p:?}"),
            format!("{:?}", predicate(j, 64).unwrap()),
        ),
        Part::Term(x) => (
            "term",
            format!("{x:?}"),
            format!("{:?}", term(j, 64).unwrap()),
        ),
    }
}

/// Follows the way to every part under one, and compares; `met` gets the
/// kind of each that has parts.
fn compare(root: Part<'_>, j: &Json, name: &str, met: &mut BTreeSet<String>) {
    for found in all_parts(root) {
        let mut at = j;
        for &i in &found.way {
            at = own_json(at)[i];
        }
        let (kind, part, value) = shown(found.part, at);
        assert_eq!(part, value, "{name}: {:?}", found.way);
        let many = parts(found.part).len();
        assert_eq!(own_json(at).len(), many, "{name}: {part}");
        if many > 0 {
            met.insert(format!("{kind} {}", variant(&part)));
        }
    }
}

/// Compares every part of a module.
fn module(name: &str, text: &str, met: &mut BTreeSet<String>) {
    let checked = read(text).unwrap_or_else(|all| {
        let near: String = text.chars().skip(all[0].at).take(60).collect();
        panic!("{name}: {all:?} {near}")
    });
    let (it, j) = (checked.module(), checked.json());
    let Kind::Object(plans) = &find(j, "plans").unwrap().kind else {
        panic!("{name}: no plans");
    };
    for ((_, of), (_, value)) in it.plans.iter().zip(plans) {
        compare(Part::Plan(of), value, name, met);
    }
    if let Some(alert) = &it.alert {
        let values = terms_of_alert_json(find(j, "alert").unwrap());
        let terms = parts_of_alert(alert);
        assert_eq!(values.len(), terms.len(), "{name}: the alert level");
        for (of, value) in terms.iter().zip(values) {
            compare(of.part, value, name, met);
        }
    }
}

/// What the fixtures of the specification lack, and each key that holds a
/// part in more than one place.
const MORE: &str = r#"{"mir": "1.0", "language": "l", "profile": "p",
    "plans": {
      "main": {"node": "source", "name": "events",
        "window": {"from": {"run": "start"}, "to": {"run": "end"}}},
      "old": {"node": "filter",
        "input": {"node": "alerts", "rule": "r",
          "window": {"from": {"run": "start"}, "to": {"run": "now"}}},
        "where": {"all": [
          {"some": {"field": "l"}, "as": "x", "where": {"truth": {"element": "x"}}},
          {"every": {"field": "l"}, "as": "x", "where": {"truth": {"element": "x"}}}
        ]}},
      "lists": {"node": "map", "input": {"node": "source", "name": "events"}, "set": [
        ["m", {"call": "list_map", "args": [{"field": "l"}], "as": "x", "do": {"element": "x"}}],
        ["f", {"call": "list_filter", "args": [{"field": "l"}], "as": "x",
          "where": {"truth": {"element": "x"}}}],
        ["b", {"call": "bin", "args": [{"field": "n"}], "width": 5, "origin": {"const": 1}}],
        ["s", {"scalar": {"node": "ref", "plan": "main"}, "column": "x",
          "params": [["p", {"field": "a"}], ["q", {"field": "b"}]]}],
        ["c", {"box": "f", "why": "closed", "args": [{"row": true}, {"field": "a"},
          ["k", {"field": "b"}]], "holds": {"truth": {"param": "answer"}}}]
      ]},
      "sums": {"node": "window", "input": {"node": "source", "name": "events"},
        "partition": [{"field": "u"}], "missing_key": "drop",
        "order": {"open": [
          [{"by": {"field": "a"}, "dir": "asc", "missing": "first"}],
          [{"by": {"field": "b"}, "dir": "desc", "missing": "last"}]
        ], "id": "o", "reason": "r"},
        "frame": {"span": [-10, 0], "of": {"field": "n"}, "edges": "[)"},
        "reset": {"before": {"truth": {"field": "a"}}, "after": {"truth": {"field": "b"}}},
        "aggs": [{"name": "s", "agg": "list", "of": {"field": "n"},
          "where": {"truth": {"field": "a"}},
          "order": [{"by": {"field": "b"}, "dir": "asc", "missing": "last"}]}]},
      "hops": {"node": "hop", "input": {"node": "source", "name": "events"},
        "time": {"field": "$time"}, "size": "10m", "step": "5m", "as": ["a", "b"],
        "origin": {"const": 0}},
      "sessions": {"node": "session", "input": {"node": "source", "name": "events"},
        "partition": [], "order": [{"by": {"field": "a"}, "dir": "asc", "missing": "first"}],
        "time": {"field": "$time"}, "starts": {"truth": {"field": "a"}},
        "ends": {"truth": {"field": "b"}}, "as": "s"},
      "boxes": {"node": "box", "box": "b", "why": "closed",
        "inputs": [{"node": "source", "name": "events"}], "args": [{"field": "a"}]}
    },
    "alert": {"schedule": {"every": "10m", "lookback": "30m"}, "unit": "group",
      "group_by": [{"field": "u"}],
      "cap": {"n": 1, "order": [{"by": {"field": "a"}, "dir": "asc", "missing": "first"}],
        "past": "rest"},
      "dedup": {"by": [{"field": "v"}], "for": "1h"},
      "consumes": {"per": [{"field": "w"}]},
      "suppression": {"by": [{"field": "x"}], "missing_key": "drop", "what": "alert",
        "for": "1h"},
      "payload": [["p", {"field": "y"}]]}}"#;

#[test]
fn each_part_is_read_from_the_value_found_for_it() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir/valid");
    let mut met = BTreeSet::new();
    let mut many = 0;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let text = fs::read_to_string(&path).unwrap();
        // `serde_json` reads no number beyond the doubles, which one fixture is
        // about: there the module is what stands before what is said of it.
        let of = match serde_json::from_str::<serde_json::Value>(&text) {
            Ok(fixture) => fixture["module"].to_string(),
            Err(_) => {
                let (_, rest) = text.split_once("\"module\": ").unwrap();
                rest.rsplit_once(",\n  \"says\"").unwrap().0.to_owned()
            }
        };
        module(&path.display().to_string(), &of, &mut met);
        many += 1;
    }
    assert!(many >= 167, "{many} fixtures");
    module("more", MORE, &mut met);
    let all = [
        "plan Source",
        "plan Alerts",
        "plan Values",
        "plan Filter",
        "plan Map",
        "plan Expand",
        "plan Write",
        "plan Hop",
        "plan Fill",
        "plan Group",
        "plan Window",
        "plan Session",
        "plan Scan",
        "plan Keep",
        "plan Union",
        "plan Join",
        "plan Sequence",
        "plan Path",
        "plan Apply",
        "plan Opaque",
        "step Step",
        "predicate All",
        "predicate Any",
        "predicate Not",
        "predicate Settle",
        "predicate Present",
        "predicate Truth",
        "predicate Some",
        "predicate Every",
        "predicate Test",
        "predicate Open",
        "term Call",
        "term Choose",
        "term Bool",
        "term Scalar",
        "term Opaque",
        "term Open",
    ];
    let lacking: Vec<&str> = all.into_iter().filter(|k| !met.contains(*k)).collect();
    assert!(lacking.is_empty(), "{lacking:?}; met {met:?}");
}

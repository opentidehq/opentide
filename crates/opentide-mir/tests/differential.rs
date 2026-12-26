//! `evaluate` against the specification's reference evaluator, on generated
//! modules and traces (#4516). The proof holds `evaluate` to the formal
//! definition; this holds the definition to `specs/mir.md`, whose reference
//! (`mir_reference.py`, vendored) is another reading of it.
//!
//! `differential/generate.py` makes the cases and runs the reference on them.
//! Where the engine may pick, a case has every result the reference found, and
//! the engine must give one of them for each pick.
//!
//! - `the_fixed_set_*`: `differential/fixed.jsonl`, a few hundred cases with
//!   their results. `each_known_difference_*`: `differential/known.jsonl`, the
//!   smallest case of each entry of `KNOWN`. Neither needs Python.
//! - `generated_modules_*` (ignored; the nightly, on Python 3.14): thousands of
//!   fresh cases from a seed, and the two recorded files again, as the
//!   reference answers them today. Needs `python3` (`python` on Windows), or
//!   `OPENTIDE_PYTHON`. A case that differs is made smaller and printed with
//!   the command that does this again.
//!
//! ```bash
//! # Cases 0 to 19999 of a seed; a failure prints the command for its case alone.
//! OPENTIDE_MIR_SEED=20261225 OPENTIDE_MIR_CASES=20000 \
//!   cargo test -p opentide-mir --test differential generated -- --ignored --nocapture
//! # Write the fixed set again, from those cases, when the generator changes.
//! OPENTIDE_MIR_BLESS=380 OPENTIDE_MIR_SEED=1 OPENTIDE_MIR_CASES=8000 \
//!   cargo test -p opentide-mir --test differential generated -- --ignored --nocapture
//! ```
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "a case that does not load fails the test"
)]
#![expect(clippy::print_stderr, reason = "the nightly's log says what ran")]

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use opentide_mir::{Checked, Lacks, Picks, RaisedAlert, Row, Value, as_text, evaluate, read};
use serde_json::{Map, Value as Json, json};

mod common;
use common::{environment, trace};

/// What [`engine`] says the engine lacks when it panics.
const PANIC: &str = "a panic";

/// The picks the engine is run with.
const PICKS: [Picks; 3] = [Picks::First, Picks::Last, Picks::Shuffled(3)];

/// A difference that is known: only where the reference is wrong or
/// `specs/mir.md` is silent, or where the engine's fix has an issue of its own.
/// It holds for a case (its module, and the results the reference gave) and what
/// the engine gives for it: any other difference of such a module still fails.
struct Known {
    /// The name of its smallest case in `differential/known.jsonl`.
    name: &'static str,
    issue: &'static str,
    why: &'static str,
    holds: fn(case: &Json, got: &Json) -> bool,
}

/// Keep this list short, and each predicate narrow.
const KNOWN: &[Known] = &[
    Known {
        name: "fill-fraction-step",
        issue: "#4516",
        why: "the reference rounds a `fill`'s points to the type of `from`, so that a whole \
              `from` with a fraction for `step` gives whole numbers",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.get("node").is_some_and(|n| n == "fill")
                    && answered(&o["step"], case)
                        .as_f64()
                        .is_some_and(|step| step.fract() != 0.0)
            })
        },
    },
    Known {
        name: "time-through-a-double",
        issue: "#4516",
        why: "the reference counts a time's or a duration's units through a double, so that \
              one just under a whole unit becomes it; `fraction: cut` gives the one below",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.get("call").is_some_and(|c| c == "cast") && o.contains_key("unit")
            }) && (says(&case["trace"], "999999999") || says(&case["module"], "999999999"))
        },
    },
    Known {
        name: "parse-json-not-json",
        issue: "#4516",
        why: "`evaluate` says it lacks depth for a `parse_json` of a text that is no JSON, \
              where the text and the definition say it fails as `on_fail` says",
        holds: |case, got| got["lacks"] == "depth" && calls(&case["module"], "parse_json"),
    },
    Known {
        name: "list-of-missing",
        issue: "#4516",
        why: "the reference keeps the `missing` elements in a `list_concat`, where \"`list` \
              keeps `missing` out, and so does `list_concat`\"; and `join`s them, maps and lists \
              as texts, which the text does not say",
        holds: |case, _| {
            (calls(&case["module"], "list_concat")
                || calls(&case["module"], "join")
                || any_object(&case["module"], &|o| {
                    o.get("lists").is_some_and(|l| says(l, "each"))
                }))
                && a_value(case, &no_text_in_a_list)
        },
    },
    Known {
        name: "as-of-a-list",
        issue: "#4516",
        why: "a test with `as` of a list of several, whole or as an element: it is no value to \
              `cast`, and the reference compares it as the text of the list",
        holds: |case, _| {
            let converts = |test: &Map<String, Json>| test.contains_key("as");
            let module = &case["module"];
            whole_test(module, &converts)
                && (a_value(case, &several)
                    || LISTS_MADE.iter().any(|f| calls(module, f))
                    || calls(module, "capture"))
                || any_object(module, &|o| o.contains_key("test") && converts(o))
                    && a_value(case, &nested_list)
        },
    },
    Known {
        name: "whole-empty-list",
        issue: "#4516",
        why: "\"a comparison is undecided when a side is … an empty list\", which the reference \
              does not take so under `elements: whole`",
        holds: |case, _| {
            whole_test(&case["module"], &|_| true)
                && (a_value(case, &empty_list)
                    || calls(&case["module"], "slice")
                    || calls(&case["module"], "capture")
                    || LISTS_MADE.iter().any(|f| calls(&case["module"], f)))
        },
    },
    Known {
        name: "parse-json-past-64-bits",
        issue: "#4516",
        why: "`parse_json` of a whole number past 64 bits: `evaluate` gives a `real` and the \
              reference `missing`, as \"a whole number … that does not fit 64 bits\" is",
        holds: |case, _| {
            calls(&case["module"], "parse_json")
                && (long_numeral(&case["module"]) || long_numeral(&case["trace"]))
        },
    },
    Known {
        name: "bits-past-64",
        issue: "#4516",
        why: "the reference takes a whole number past 64 bits in `bit_and`, `bit_or` and \
              `bit_xor`, which have no \"64-bit two's complement\" of it",
        holds: |case, _| {
            ["bit_and", "bit_or", "bit_xor"]
                .iter()
                .any(|f| calls(&case["module"], f))
                && (number_from(&case["module"], 9.2e18) || number_from(&case["trace"], 9.2e18))
        },
    },
    Known {
        name: "cast-past-64-bits-fails",
        issue: "#4516",
        why: "a `cast` with `on_fail: error` whose time, duration or `int` does not fit 64 \
              bits: `evaluate` fails the run and the reference gives `missing`; the text says \
              both of them and not which comes first",
        holds: |case, got| {
            let none = |part: &str| got[part].as_array().is_some_and(Vec::is_empty);
            (none("rows") || none("alerts"))
                && any_object(&case["module"], &|o| {
                    o.get("call").is_some_and(|c| c == "cast")
                        && o.get("on_fail").is_some_and(|how| says(how, "error"))
                })
                && (number_from(&case["module"], 1e8) || number_from(&case["trace"], 1e8))
        },
    },
    Known {
        name: "round-of-a-great-int",
        issue: "#4516",
        why: "the reference rounds an `int` past 2^52 through a double in a `cast` to `int` \
              with `fraction: round`",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.get("to").is_some_and(|to| says(to, "int"))
                    && o.get("fraction").is_some_and(|how| says(how, "round"))
            }) && (number_from(&case["module"], 4.5e15) || number_from(&case["trace"], 4.5e15))
        },
    },
    Known {
        name: "format-number-of-a-great-real",
        issue: "#4516",
        why: "the reference stops on `format_number` of a `real` that Python writes with an \
              exponent",
        holds: |case, _| {
            calls(&case["module"], "format_number")
                && says(&case["outcomes"], "invalid literal for int()")
        },
    },
    Known {
        name: "source-left-out-by-another",
        issue: "#4516",
        why: "the reference puts the names of all sources in one list where it asks which \
              events a rule reads, so that one source's `-name` leaves out another's events",
        holds: |case, _| {
            let alert = &case["module"]["alert"];
            (alert.get("consumes").is_some() || alert["schedule"].get("stream").is_some())
                && any_object(&case["module"], &|o| {
                    o.get("node").is_some_and(|n| n == "source")
                        && o["name"].as_array().is_some_and(|names| {
                            names
                                .iter()
                                .any(|n| n.as_str().is_some_and(|n| n.starts_with('-')))
                        })
                })
        },
    },
    Known {
        name: "each-of-lists-of-one",
        issue: "#4516",
        why: "under `lists: each` the reference takes an element that is a list of one as a \
              list, where \"a list of one value is that value\" in a scalar function",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.get("lists").is_some_and(|l| says(l, "each"))
            }) && a_value(case, &nested_list_of_one)
        },
    },
    Known {
        name: "time-past-64-bits",
        issue: "#4516",
        why: "the reference reads a time whose nanoseconds do not fit 64 bits, which is \
              `missing`",
        holds: |case, _| {
            (says(&case["module"], "2262-05") || says(&case["trace"], "2262-05"))
                && any_object(&case["module"], &|o| {
                    o.get("as").is_some_and(|to| says(to, "time"))
                        || o.get("to").is_some_and(|to| says(to, "time"))
                })
        },
    },
    Known {
        name: "format-number-of-negative-zero",
        issue: "#4516",
        why: "the reference writes a sign before a zero in `format_number`, where \"a zero of \
              either sign\" is `0` as text",
        holds: |case, _| calls(&case["module"], "format_number") && says(&case["outcomes"], "\"-0"),
    },
    Known {
        name: "split-by-nothing",
        issue: "#4516",
        why: "the reference splits by an empty text with Python's `split`, which stops on it; \
              the text does not say what that gives",
        holds: |case, _| says(&case["outcomes"], "ValueError: empty separator"),
    },
    Known {
        name: "as-time-of-a-number",
        issue: "#4516",
        why: "under `as`, a number as a time and a time as a number have no unit: the reference \
              stops, and the text does not say",
        holds: |case, _| {
            says(&case["outcomes"], "needs unit")
                && any_object(&case["module"], &|o| {
                    o.contains_key("test") && o.contains_key("as")
                })
        },
    },
    Known {
        name: "times-in-any-order",
        issue: "#4516",
        why: "the reference lists the rows of a step with `times` backwards under \
              `in_order: false`, where the text has \"lists in order\"",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.get("node").is_some_and(|n| n == "sequence")
                    && o.get("in_order").is_some_and(|v| v != &json!(true))
                    && o["steps"].to_string().contains("\"times\"")
            })
        },
    },
    Known {
        name: "list-key-missing-made",
        issue: "#4516",
        why: "under `list_key: missing` the reference takes a list of one that a function \
              makes for one of several, where \"a list of one value is that value\" in a key",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.get("list_key")
                    .is_some_and(|how| how.to_string().contains("missing"))
                    && (LISTS_MADE.iter().any(|of| o.values().any(|v| calls(v, of)))
                        || o.values().any(|v| {
                            any_object(v, &|c| {
                                c.get("const")
                                    .and_then(Json::as_array)
                                    .is_some_and(|all| all.len() == 1)
                            })
                        }))
            })
        },
    },
    Known {
        name: "aggregate-of-a-list-of-one",
        issue: "#4516",
        why: "an aggregate of a list of one that the module writes or makes: `evaluate` reads \
              the value, as in a key, and the reference the list; the text names no aggregate",
        holds: |case, _| {
            any_object(&case["module"], &|o| {
                o.contains_key("agg")
                    && (o.get("elements").is_some_and(|e| e == "each")
                        && nested_list(&case["trace"])
                        || o.get("of").is_some_and(|of| {
                            of["const"].as_array().is_some_and(|all| all.len() == 1)
                                || LISTS_MADE.iter().any(|f| calls(of, f))
                                || any_object(of, &|cast| {
                                    cast.get("to").is_some_and(|to| says(to, "list"))
                                })
                        }))
            })
        },
    },
    Known {
        name: "equal-int-and-real",
        issue: "#4516",
        why: "which of an `int` and a `real` that are equal `min`, `max` or a key shows is \
              not said",
        holds: |case, got| {
            any_object(&case["module"], &|o| {
                o.get("agg").is_some_and(|a| a == "min" || a == "max")
                    || o.get("node").is_some_and(|n| n == "group")
                    || o.contains_key("group_by")
                    || o.contains_key("payload")
                    || o.get("list_key")
                        .is_some_and(|how| says(how, "each") || says(how, "every"))
            }) && case["outcomes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|o| got.get("lacks").is_none() && gives(&whole(o), &whole(got)))
        },
    },
    Known {
        name: "pattern-not-reached",
        issue: "#4516",
        why: "`evaluate` refuses a pattern it does not read before it gets to it, as the text \
              asks (\"MUST refuse it by name\"), and the reference only when it gets there",
        holds: |case, got| {
            // The generator's two kinds: a category without braces, and a
            // lazy count, which Oniguruma does not have.
            got["lacks"].as_str().is_some_and(|l| {
                l.starts_with("pattern ")
                    && (l.contains("\\p")
                        || l.ends_with("}?") && says(&case["module"], "oniguruma"))
            })
        },
    },
    Known {
        name: "numeral-past-doubles",
        issue: "#4516",
        why: "the reference reads a numeral beyond the greatest double as infinity, and stops \
              on it, where \"one beyond the greatest double is missing\"",
        holds: |case, _| says(&case["outcomes"], "OverflowError: cannot convert"),
    },
];

/// A part of a module as the case's environment answers it, where it is open.
fn answered<'a>(of: &'a Json, case: &'a Json) -> &'a Json {
    let Some(name) = of["id"].as_str() else {
        return of.get("value").unwrap_or(of);
    };
    let answer = &case["environment"]["open"][name];
    match (&of["open"], answer.as_u64()) {
        (Json::Array(candidates), Some(at)) => usize::try_from(at)
            .ok()
            .and_then(|at| candidates.get(at))
            .unwrap_or(&Json::Null),
        _ => &answer["value"],
    }
}

/// Whether a module has such a test with `elements: whole`, or with that among
/// the candidates of an open value.
fn whole_test(module: &Json, such: &dyn Fn(&Map<String, Json>) -> bool) -> bool {
    any_object(module, &|o| {
        o.contains_key("test")
            && o.get("elements")
                .is_some_and(|how| how.to_string().contains("whole"))
            && such(o)
    })
}

/// Whether such is a value the case runs on: a constant of the module, the
/// fields of an event, a row of a reference or an answer for an open value or a
/// box. What a module or a trace is itself made of is no such value.
fn a_value(case: &Json, such: &dyn Fn(&Json) -> bool) -> bool {
    let env = &case["environment"];
    let of = |part: &str| env[part].as_object().into_iter().flatten().map(|(_, v)| v);
    any_object(&case["module"], &|o| o.get("const").is_some_and(such))
        || case["trace"]["events"]
            .as_array()
            .is_some_and(|all| all.iter().any(|event| such(&event["fields"])))
        || of("references").any(|rows| rows.as_array().is_some_and(|r| r.iter().any(such)))
        || of("open").chain(of("boxes")).any(such)
}

/// Whether a value is or holds a list of several.
fn several(of: &Json) -> bool {
    match of {
        Json::Array(all) => all.len() > 1 || all.iter().any(several),
        Json::Object(all) => all.values().any(several),
        _ => false,
    }
}

/// Whether a list holds a `null`, a list or a map.
fn no_text_in_a_list(of: &Json) -> bool {
    match of {
        Json::Array(all) => all
            .iter()
            .any(|v| v.is_null() || v.is_array() || v.is_object()),
        Json::Object(all) => all.values().any(no_text_in_a_list),
        _ => false,
    }
}

/// Whether a text holds digits that may not fit an `int`.
fn long_numeral(of: &Json) -> bool {
    match of {
        Json::String(s) => s
            .split(|c: char| !c.is_ascii_digit())
            .any(|d| d.len() >= 19),
        Json::Array(all) => all.iter().any(long_numeral),
        Json::Object(all) => all.values().any(long_numeral),
        _ => false,
    }
}

/// Whether a JSON value holds a number this great or greater, or as far below
/// zero.
fn number_from(of: &Json, least: f64) -> bool {
    match of {
        Json::Number(n) => n.as_f64().is_some_and(|n| n.abs() >= least),
        Json::Array(all) => all.iter().any(|v| number_from(v, least)),
        Json::Object(all) => all.values().any(|v| number_from(v, least)),
        _ => false,
    }
}

/// Whether a list holds a list of one.
fn nested_list_of_one(of: &Json) -> bool {
    match of {
        Json::Array(all) => all
            .iter()
            .any(|v| v.as_array().is_some_and(|inner| inner.len() == 1) || nested_list_of_one(v)),
        Json::Object(all) => all.values().any(nested_list_of_one),
        _ => false,
    }
}

/// Whether a list holds a list of several.
fn nested_list(of: &Json) -> bool {
    match of {
        Json::Array(all) => all
            .iter()
            .any(|v| v.as_array().is_some_and(|inner| inner.len() > 1) || nested_list(v)),
        Json::Object(all) => all.values().any(nested_list),
        _ => false,
    }
}

/// The functions that make a list.
const LISTS_MADE: [&str; 6] = [
    "list",
    "list_map",
    "list_filter",
    "list_concat",
    "list_distinct",
    "split",
];

/// Whether a JSON value's text holds these words.
fn says(of: &Json, words: &str) -> bool {
    of.to_string().contains(words)
}

/// A result with each `real` that is a whole number as an `int`.
fn whole(of: &Json) -> Json {
    match of {
        Json::Object(all) if all.len() == 1 && all.contains_key("$real") => {
            let bits = all["$real"].as_str().unwrap_or_default();
            let real = f64::from_bits(u64::from_str_radix(bits, 16).unwrap_or_default());
            #[expect(clippy::cast_possible_truncation, reason = "it is whole and small")]
            if real.fract() == 0.0 && real.abs() < 1e15 {
                json!(real as i64)
            } else {
                of.clone()
            }
        }
        Json::Object(all) => all
            .iter()
            .map(|(k, v)| (k.clone(), whole(v)))
            .collect::<Map<_, _>>()
            .into(),
        Json::Array(all) => all.iter().map(whole).collect(),
        other => other.clone(),
    }
}

/// Whether a value holds an empty list.
fn empty_list(of: &Json) -> bool {
    match of {
        Json::Array(all) => all.is_empty() || all.iter().any(empty_list),
        Json::Object(all) => all.values().any(empty_list),
        _ => false,
    }
}

/// Whether a module calls the function.
fn calls(module: &Json, function: &str) -> bool {
    any_object(module, &|o| o.get("call").is_some_and(|c| c == function))
}

/// Whether any object of a JSON value is such.
fn any_object(of: &Json, such: &dyn Fn(&Map<String, Json>) -> bool) -> bool {
    match of {
        Json::Array(all) => all.iter().any(|v| any_object(v, such)),
        Json::Object(all) => such(all) || all.values().any(|v| any_object(v, such)),
        _ => false,
    }
}

// Running the engine

fn path(of: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(of)
}

/// A value with its type, as `generate.py` writes it.
fn typed(of: &Value) -> Json {
    match of {
        Value::Missing => Json::Null,
        Value::Bool(b) => json!(b),
        Value::Int(n) => json!(n),
        Value::Real(bits) => json!({"$real": format!("{bits:016x}")}),
        Value::Str(s) => json!(s),
        Value::Time(n) => json!({"$time": n}),
        Value::Duration(n) => json!({"$duration": n}),
        Value::Ip(..) => json!({"$ip": as_text(of)}),
        Value::List(all) => all.iter().map(typed).collect(),
        Value::Map(row) => Json::Object(row.iter().map(|(k, v)| (k.clone(), typed(v))).collect()),
    }
}

/// The columns of a row or a payload that are there.
fn columns(of: &Row) -> Json {
    of.iter()
        .filter(|(_, v)| !matches!(v, Value::Missing))
        .map(|(name, v)| (name.clone(), typed(v)))
        .collect::<Map<_, _>>()
        .into()
}

/// "A list of one value is that value": so at any depth, since the text does
/// not say whether an aggregate of lists of one value keeps them as lists.
fn flattened(of: Json) -> Json {
    match of {
        Json::Array(mut all) if all.len() == 1 => flattened(all.remove(0)),
        Json::Array(all) => all.into_iter().map(flattened).collect(),
        other => other,
    }
}

fn events(mut ids: Vec<String>) -> Vec<String> {
    ids.sort();
    ids.dedup();
    ids
}

/// The engine's result: its alerts for a rule, and the rows of them for a
/// query.
fn result(alerts: &[RaisedAlert], rule: bool) -> Json {
    if rule {
        let alerts: Vec<Json> = alerts
            .iter()
            .map(|a| {
                let behind = a.rows.iter().flat_map(|r| r.behind.names()).collect();
                json!({
                    "at": as_text(&Value::Time(a.at)),
                    "events": events(behind),
                    "columns": columns(&a.payload),
                })
            })
            .collect();
        json!({"alerts": alerts})
    } else {
        let rows: Vec<Json> = alerts
            .iter()
            .flat_map(|a| &a.rows)
            .map(|r| json!({"events": events(r.behind.names()), "columns": columns(&r.row)}))
            .collect();
        json!({"rows": rows})
    }
}

/// A JSON value as one text, the keys of its objects in order.
fn text(of: &Json) -> String {
    match of {
        Json::Array(all) => format!("[{}]", all.iter().map(text).collect::<Vec<_>>().join(",")),
        Json::Object(all) => {
            let mut members: Vec<String> = all
                .iter()
                .map(|(k, v)| format!("{}:{}", json!(k), text(v)))
                .collect();
            members.sort();
            format!("{{{}}}", members.join(","))
        }
        other => other.to_string(),
    }
}

/// The name of a column without the steps before it.
fn last_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The numbers of partitioned sessions (columns `sp…`) counted anew: "the
/// engine picks which partition is counted first", so only which rows share one
/// is compared.
fn renumber(rows: &mut [Json]) {
    let columns = |row: &Json| -> Vec<String> {
        row["columns"]
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect()
    };
    let named: BTreeSet<String> = rows
        .iter()
        .flat_map(columns)
        .filter(|name| last_name(name).starts_with("sp"))
        .collect();
    for name in named {
        let mut sessions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for row in rows.iter() {
            if let Some(number) = row["columns"].get(&name) {
                let mut rest = row.clone();
                let held = rest["columns"].as_object_mut().unwrap();
                held.retain(|k, _| !last_name(k).starts_with("sp"));
                sessions.entry(text(number)).or_default().push(text(&rest));
            }
        }
        let mut ordered: Vec<(Vec<String>, String)> = sessions
            .into_iter()
            .map(|(number, mut rows)| {
                rows.sort();
                (rows, number)
            })
            .collect();
        ordered.sort();
        for row in rows.iter_mut() {
            if let Some(number) = row["columns"].get_mut(&name) {
                let old = text(number);
                let at = ordered.iter().position(|(_, n)| *n == old).unwrap();
                *number = json!(at + 1);
            }
        }
    }
}

/// A result as one text in which what has no order is sorted: rows, alerts, a
/// payload's values and the lists named `bag…`.
fn normal(result: &Json) -> String {
    let parts = result.as_object().unwrap().iter().map(|(part, rows)| {
        let mut rows = rows.as_array().unwrap().clone();
        renumber(&mut rows);
        let mut said: Vec<String> = rows
            .into_iter()
            .map(|mut row| {
                for (name, v) in row["columns"].as_object_mut().unwrap() {
                    *v = flattened(v.take());
                    let unordered = part == "alerts" || last_name(name).starts_with("bag");
                    if let (true, Json::Array(all)) = (unordered, v) {
                        all.sort_by_key(text);
                    }
                }
                text(&row)
            })
            .collect();
        said.sort();
        format!("{part}:{}", said.join(";"))
    });
    parts.collect()
}

/// Whether the engine's result is one the reference gives.
fn gives(outcome: &Json, got: &Json) -> bool {
    let lacks = got["lacks"].as_str();
    if outcome.get("noanswer").is_some() {
        lacks.is_some_and(|l| l.starts_with("box") || l.starts_with("reference"))
    } else if outcome.get("unread").is_some() {
        lacks.is_some_and(|l| l.starts_with("pattern"))
    } else if outcome.get("crash").is_some() || lacks.is_some() {
        false
    } else {
        normal(outcome) == normal(got)
    }
}

fn lacks(of: &Lacks) -> String {
    match of {
        Lacks::Open(id) => format!("open {id}"),
        Lacks::Fit(id) => format!("fit {id}"),
        Lacks::Box(name) => format!("box {name}"),
        Lacks::Reference(name) => format!("reference {name}"),
        Lacks::Pick => "pick".to_owned(),
        Lacks::Estimate => "estimate".to_owned(),
        Lacks::Order(id) => format!("order {id}"),
        Lacks::Zone(zone) => format!("zone {zone}"),
        Lacks::Function(of) => format!("function {of:?}"),
        Lacks::Pattern(p) => format!("pattern {p}"),
        Lacks::Depth => "depth".to_owned(),
        Lacks::Budget => "budget".to_owned(),
        Lacks::Range => "range".to_owned(),
        Lacks::Module => "module".to_owned(),
    }
}

/// A case's module, which every case's must be: else the generator is wrong.
fn module_of(case: &Json) -> Checked {
    read(&case["module"].to_string()).unwrap_or_else(|problems| {
        let problems: Vec<String> = problems.iter().map(|p| format!("{p:?}")).collect();
        panic!(
            "{}: the module is not well formed: {}\n{}",
            case["name"],
            problems.join("; "),
            case["module"]
        )
    })
}

/// What `evaluate` gives for a case with one pick.
fn engine(module: &Checked, case: &Json, pick: Picks) -> Json {
    let env = environment(&case["environment"], &Json::Null, pick);
    let alert = &case["module"]["alert"];
    let rule = !alert.is_null();
    // "A `stream` rule and a query with no rule around it do not read" the
    // `runs`: a `Trace` gives them the one time, `now`.
    let mut written = case["trace"].clone();
    if !rule || !alert["schedule"]["stream"].is_null() {
        written.as_object_mut().unwrap().remove("runs");
    }
    let trace = trace(&written);
    catch_unwind(AssertUnwindSafe(|| evaluate(module, &trace, &env))).map_or_else(
        |_| json!({"lacks": PANIC}),
        |given| match given {
            Ok(alerts) => result(&alerts, rule),
            Err(what) => json!({"lacks": lacks(&what)}),
        },
    )
}

/// The engine's results, one for each pick, that the reference does not give.
fn not_given(case: &Json) -> impl Iterator<Item = Json> {
    let module = module_of(case);
    let outcomes = case["outcomes"].as_array().unwrap();
    PICKS
        .into_iter()
        .map(move |pick| engine(&module, case, pick))
        .filter(move |got| !outcomes.iter().any(|o| gives(o, got)))
}

/// The first of them that is no known difference.
fn differs(case: &Json) -> Option<Json> {
    not_given(case).find(|got| known(case, got).is_none())
}

/// The known difference that takes this result. None takes a panic.
fn known(case: &Json, got: &Json) -> Option<&'static Known> {
    if got["lacks"] == PANIC {
        return None;
    }
    KNOWN.iter().find(|k| (k.holds)(case, got))
}

/// What is said of a difference.
fn said(case: &Json, got: &Json) -> String {
    let mut out = format!("== {}\n", case["name"].as_str().unwrap_or_default());
    for (name, part) in [
        ("module", &case["module"]),
        ("trace", &case["trace"]),
        ("environment", &case["environment"]),
    ] {
        writeln!(out, "{name}: {part}").unwrap();
    }
    writeln!(out, "evaluate: {got}").unwrap();
    for outcome in case["outcomes"].as_array().unwrap().iter().take(3) {
        writeln!(out, "mir_reference.py: {outcome}").unwrap();
    }
    out
}

/// The cases of a file of recorded ones.
fn recorded(file: &str) -> Vec<Json> {
    let lines = fs::read_to_string(path("tests/differential").join(file)).unwrap();
    parsed(&lines)
}

#[test]
fn the_fixed_set_gives_what_the_reference_does() {
    let cases = recorded("fixed.jsonl");
    assert!(cases.len() >= 300, "{} cases", cases.len());
    // None of them needs a known difference, so none of those takes one here.
    let wrong: Vec<String> = cases
        .iter()
        .filter_map(|case| not_given(case).next().map(|got| said(case, &got)))
        .collect();
    assert!(
        wrong.is_empty(),
        "{} of {} cases differ:\n{}",
        wrong.len(),
        cases.len(),
        wrong[..wrong.len().min(3)].join("\n")
    );
}

/// Each known difference has a smallest case that still shows it: when it no
/// longer does, the engine or the reference was fixed, and the entry goes.
#[test]
fn each_known_difference_is_still_there() {
    still_there(&recorded("known.jsonl"));
}

/// Each entry of [`KNOWN`] has its case among these, which still shows it.
fn still_there(cases: &[Json]) {
    for known in KNOWN {
        let case = cases
            .iter()
            .find(|c| c["name"] == known.name)
            .unwrap_or_else(|| panic!("known.jsonl has no case {}", known.name));
        let module = module_of(case);
        let outcomes = case["outcomes"].as_array().unwrap();
        let shows = PICKS.into_iter().any(|pick| {
            let got = engine(&module, case, pick);
            !outcomes.iter().any(|o| gives(o, &got)) && (known.holds)(case, &got)
        });
        assert!(
            shows,
            "{} does not differ any more, or its entry does not take it: {} ({})",
            known.name, known.why, known.issue
        );
    }
    assert_eq!(
        cases.len(),
        KNOWN.len(),
        "a case for each entry, and no other"
    );
}

/// What the nightly makes smaller stays a case that can be run.
#[test]
fn a_case_made_smaller_can_be_run() {
    let mut run = 0;
    for case in recorded("known.jsonl") {
        for less in reductions(&case) {
            assert!(size(&less) < size(&case), "{less}");
            engine(&module_of(&less), &less, Picks::First);
            run += 1;
        }
    }
    assert!(run >= 100, "{run} smaller cases");
}

// The census

/// What `specs/mir.md` names, as `kind.key=value`: the kind of an object is its
/// `node`, its `call`, `agg`, `test` or `present`, else the key it stands under.
/// `has:x` is a key `x` anywhere.
const NAMED: &str = "
    node: source reference alerts values ref filter map expand hop union group window session scan
        fill keep join sequence path apply box write
    call: lower upper length substring concat trim replace capture split join reverse truncate cast
        add subtract multiply divide modulo abs floor ceil pow bit_and bit_or bit_xor round least
        greatest coalesce bin date_diff date_part format_time parse_time format_number parse_json
        to_json get list size list_distinct list_sort list_sum list_concat list_zip entries type_of
        index_of slice list_map list_filter url_decode base64_decode hex_decode hash
    agg.agg: count distinct sum avg min max variance percentile first last any list set row_number
        rank lag lead
    has: field of const call choose else bool scalar column params run param element row box open
        example all any not settle lit present truth test lists
    predicate: some every
    test.op: eq lt le gt ge prefix suffix contains glob regex word cidr
    test.match: any all
    test.case: exact ascii simple full
    test.as: number string bool time ip auto
    test.elements: any all single whole
    test.negated: true false
    test.missing: true false unknown
    test.both_missing: true false unknown
    test.wildcards: *? * %_
    test.dialect: re2 pcre java lucene rust oniguruma
    flags: s m x
    test.span: whole part
    test.tokenizer: letters_digits ascii letters_digits_underscore not_space uax29 mine
    test.part: whole prefix suffix phrase all_words
    present.empty_list: true false
    const.type: time duration ip real
    run.run: now start end
    source.clock: time arrived
    source.window: run all
    window: from to
    map: keep keep_like drop drop_like set
    expand.missing: drop keep
    expand.empty: drop keep
    expand.maps: one entries
    expand: index
    hop.partial: keep drop
    hop: origin
    union: tag
    group.missing_key: same drop alone
    group.list_key: whole missing each every
    group.on_empty: row none
    group.past: whole partial
    group: max_groups
    window.frame: all
    frame: rows span of
    frame.edges: [] [) (] ()
    window.missing_key: same drop alone
    window.list_key: whole missing
    reset: before after
    order.dir: asc desc
    order.missing: first last
    session.edge: stays splits
    session: max_gap max_span max_rows starts ends first as
    scan: state steps emit
    fill.on_empty: row none
    keep.ties: pick all
    keep.past: cut fail off
    keep: per order
    join.kind: inner left right full semi anti
    join.clash: left right
    join.list_key: whole missing each
    join.missing_key: same drop alone
    join: where names on
    sequence.pick: every one pending
    sequence.ties: apart together pick
    sequence.in_order: true false
    sequence.reuse: true false
    sequence.settled: true false
    sequence.edge: stays splits
    sequence: within until
    steps.forbid: true
    steps: times within where ties
    until.edges: [] [) (] ()
    path: link from to min max time start end as
    apply.kind: inner left
    apply.past: cut fail
    box.why: closed unresolved unsupported dynamic
    box.rows: each some any
    box.reads: args group table outside
    box.same_answer: always run never
    box.on_failure: missing drop fail
    box: inputs args sets cases
    write: target
    aggs.elements: each
    aggs.empty: missing list
    aggs.over: sample population
    aggs.one: missing 0
    aggs.method: nearest linear
    aggs.skip_missing: true false
    aggs: where max offset estimate order p
    cast.to: string int real bool time duration ip list map
    cast.on_fail: missing error
    cast.fraction: cut floor round missing
    divide.result: real truncate floor
    modulo.result: truncate floor
    round.half: away even up
    round: digits
    length.unit: byte utf16 char
    substring.unit: byte utf16 char
    truncate.unit: byte utf16 char
    truncate.past: cut missing
    trim.side: both start end
    trim: chars
    date_diff.unit: second minute hour day week month year
    date_diff.count: elapsed boundaries
    date_diff: zone
    date_part.part: year month day hour minute second weekday yearday
    format_number.base: 2 8 10 16
    format_number.negative: sign complement_32 complement_64
    format_number.case: upper lower
    format_number: width decimals separator
    url_decode.plus: keep space
    url_decode.on_fail: missing error keep
    url_decode.charset: UTF-8 UTF-16LE UTF-16BE ISO-8859-1
    hash.algorithm: md5 sha1 sha256 sha512
    coalesce.empty: true false
    capture.no_match: missing empty
    capture.all: true
    capture.group: named
    capture: max dialect pattern
    replace.first: true false
    replace: dialect case
    concat.missing: spread
    lower.case: ascii simple full
    upper.case: ascii simple full
    alert.unit: run row event group
    alert: group_by consumes payload
    trigger.op: gt ge lt le eq ne
    dedup.by: events
    dedup: for open_for at_most
    suppression.what: alert notification
    suppression.missing_key: same alone drop
    cap.past: drop fold rest all
    cap: per order n
    guardrails: of per n
    active: days dates zone
    schedule: stream every times delay snap reruns begins ends lookback
    schedule.edges: [] [) (] ()
    times.in: cron quartz rrule
";

/// The functions and the aggregate that `evaluate` refuses by name today
/// (#5234). A fixed set made with `REAL_FUNCTIONS` must name them too.
const REAL_NAMED: &str = "
    call: sqrt log exp sin cos tan asin acos atan atan2
    agg.agg: stdev
";

/// Each entry of a list as [`NAMED`] writes it, as one name.
fn names(list: &str) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    let mut key = "";
    for word in list.split_whitespace() {
        if let Some(of) = word.strip_suffix(':') {
            key = of;
        } else {
            all.insert(match key {
                "node" | "call" | "has" | "predicate" | "flags" => format!("{key}:{word}"),
                key if key.contains('.') => format!("{key}={word}"),
                key => format!("{key}.{word}"),
            });
        }
    }
    all
}

/// Every name a module uses.
fn census(of: &Json, under: &str, all: &mut BTreeSet<String>) {
    match of {
        Json::Array(parts) => parts.iter().for_each(|p| census(p, under, all)),
        Json::Object(members) => {
            let text_of = |key: &str| members.get(key).and_then(Json::as_str);
            let kind = if members.contains_key("const") {
                "const"
            } else if members.contains_key("run") {
                "run"
            } else if let Some(node) = text_of("node") {
                all.insert(format!("node:{node}"));
                node
            } else if let Some(call) = text_of("call") {
                all.insert(format!("call:{call}"));
                call
            } else if members.contains_key("agg") {
                "aggs"
            } else if members.contains_key("test") {
                "test"
            } else if members.contains_key("present") {
                "present"
            } else {
                under
            };
            if members.contains_key("as") {
                for join in ["some", "every"] {
                    if members.contains_key(join) {
                        all.insert(format!("predicate:{join}"));
                    }
                }
            }
            for (key, v) in members {
                all.insert(format!("has:{key}"));
                all.insert(format!("{kind}.{key}"));
                if key == "flags" {
                    for flag in v.as_str().unwrap_or_default().chars() {
                        all.insert(format!("flags:{flag}"));
                    }
                }
                match v {
                    Json::String(s) => {
                        all.insert(format!("{kind}.{key}={s}"));
                    }
                    Json::Bool(_) | Json::Number(_) => {
                        all.insert(format!("{kind}.{key}={v}"));
                    }
                    _ => {}
                }
                // An aggregate is named by its own word.
                if key == "agg" {
                    all.insert(format!("agg.agg={}", v.as_str().unwrap_or_default()));
                }
                // What a constant holds is no part of a module.
                if key != "const" {
                    census(v, key, all);
                }
            }
        }
        _ => {}
    }
}

fn censused(case: &Json) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    census(&case["module"], "module", &mut all);
    // Box cases are the environment's.
    if let Some(boxes) = case["environment"]["boxes"].as_object()
        && boxes.values().any(|b| b.get("cases").is_some())
    {
        all.insert("box.cases".to_owned());
    }
    all
}

fn wanted(cases: &[Json]) -> BTreeSet<String> {
    let mut wanted = names(NAMED);
    if cases.iter().any(|c| c["real_functions"] == json!(true)) {
        wanted.extend(names(REAL_NAMED));
    }
    wanted
}

#[test]
fn the_fixed_set_names_everything_the_specification_does() {
    let cases = recorded("fixed.jsonl");
    let used: BTreeSet<String> = cases.iter().flat_map(censused).collect();
    let gaps: Vec<String> = wanted(&cases).difference(&used).cloned().collect();
    assert!(gaps.is_empty(), "no case has {gaps:?}");
}

// Generated cases

/// The Python that runs the reference.
fn python() -> OsString {
    let name = if cfg!(windows) { "python" } else { "python3" };
    std::env::var_os("OPENTIDE_PYTHON").unwrap_or_else(|| name.into())
}

/// `generate.py`, run with the vendored reference.
fn generator(args: &[&str]) -> String {
    let reference = path("../testdata/conformance/specifications-mir/scripts/mir_reference.py");
    let python = python();
    let out = Command::new(&python)
        .args(["-I", "-X", "utf8"])
        .arg(path("tests/differential/generate.py"))
        .arg("--reference")
        .arg(reference)
        .args(args)
        .stderr(std::process::Stdio::inherit())
        .output()
        .unwrap_or_else(|e| panic!("{} did not start: {e}", python.display()));
    assert!(out.status.success(), "generate.py failed: {}", out.status);
    String::from_utf8(out.stdout).unwrap()
}

/// JSON values, one to a line.
fn json_lines(of: impl IntoIterator<Item = Json>) -> String {
    let mut out = String::new();
    for value in of {
        writeln!(out, "{value}").unwrap();
    }
    out
}

/// What `generate.py` says of these cases, given to it in a file.
fn asked(option: &str, cases: impl IntoIterator<Item = Json>) -> String {
    let file = std::env::temp_dir().join(format!("opentide-mir-{}.jsonl", std::process::id()));
    fs::write(&file, json_lines(cases)).unwrap();
    let said = generator(&[option, file.to_str().unwrap()]);
    fs::remove_file(&file).unwrap();
    said
}

/// JSON values, one to a line, read back.
fn parsed(lines: &str) -> Vec<Json> {
    lines
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

/// Cases with the reference's outcomes of today in place of theirs; those it
/// takes too long for are left out.
fn asked_again<'a>(cases: impl IntoIterator<Item = &'a Json>) -> Vec<Json> {
    parsed(&asked("--outcomes", cases.into_iter().cloned()))
}

/// A case with the engine's result beside the reference's.
fn with_result((case, got): &(Json, Json)) -> Json {
    let mut case = case.clone();
    case["result"] = got.clone();
    case
}

/// The names of the suspects whose result the reference gives after all, with
/// thousands of shuffles, and of those it gives too many results to tell.
fn confirmed(suspects: &[(Json, Json)]) -> (HashSet<String>, HashSet<String>) {
    if suspects.is_empty() {
        return (HashSet::new(), HashSet::new());
    }
    let results = suspects
        .iter()
        .filter(|(_, got)| got.get("lacks").is_none());
    let found = asked("--confirm", results.map(with_result));
    let named = |kind: &str| {
        found
            .lines()
            .filter_map(|line| line.strip_prefix(kind)?.strip_prefix(' '))
            .map(str::to_owned)
            .collect()
    };
    (named("found"), named("wide"))
}

/// Cases that each add a name no case before them has, then as many of the
/// others as make `many`: short ones, with few outcomes.
fn selected(cases: &[Json], many: usize) -> Vec<&Json> {
    let small: Vec<(&Json, BTreeSet<String>)> = cases
        .iter()
        .filter(|c| c["outcomes"].as_array().unwrap().len() <= 8 && c.to_string().len() <= 6000)
        .map(|c| (c, censused(c)))
        .collect();
    let mut open: BTreeSet<String> = wanted(cases);
    let mut taken: Vec<usize> = Vec::new();
    while let Some((at, adds)) = small
        .iter()
        .enumerate()
        .map(|(at, (_, has))| (at, has.intersection(&open).count()))
        // The first of the best, and the shortest of those that add one name.
        .max_by_key(|(at, adds)| (*adds, std::cmp::Reverse(small[*at].0.to_string().len())))
    {
        if adds == 0 {
            break;
        }
        open.retain(|name| !small[at].1.contains(name));
        taken.push(at);
    }
    assert!(open.is_empty(), "no case has {open:?}");
    // The rest evenly from all of them, those with results before the others.
    let full = |at: &usize| {
        let first = &small[*at].0["outcomes"][0];
        let found = first.get("rows").or_else(|| first.get("alerts"));
        found
            .and_then(Json::as_array)
            .is_some_and(|r| !r.is_empty())
    };
    let rest: Vec<usize> = (0..small.len()).filter(|at| !taken.contains(at)).collect();
    let (with, without): (Vec<usize>, Vec<usize>) = rest.into_iter().partition(full);
    let left = many.saturating_sub(taken.len());
    for (from, share) in [(with, left * 5 / 6), (without, left - left * 5 / 6)] {
        let every = (from.len() / share.max(1)).max(1);
        taken.extend(from.into_iter().step_by(every).take(share));
    }
    taken.sort_unstable();
    taken.into_iter().map(|at| small[at].0).collect()
}

/// A number from the environment.
fn number(name: &str) -> Option<u64> {
    std::env::var(name).ok().map(|v| v.parse().unwrap())
}

/// The cases asked for, fresh from the generator: the one of
/// `OPENTIDE_MIR_CASE`, or `OPENTIDE_MIR_CASES` of them.
fn generated(seed: &str, one: Option<u64>, bless: bool) -> Vec<Json> {
    let count = number("OPENTIDE_MIR_CASES").unwrap_or(2000);
    let (option, of) = one.map_or(("--cases", count), |case| ("--case", case));
    let of = of.to_string();
    let mut args = vec!["--seed", seed, option, &of];
    if bless {
        args.extend(["--shuffles", "400"]);
    }
    let cases: Vec<Json> = generator(&args)
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    // Nothing but the cases the reference takes too long for is left out.
    let asked = one.map_or(count, |_| 1);
    assert!(
        !cases.is_empty() && cases.len() as u64 * 100 >= asked * 99,
        "{} of {asked} cases",
        cases.len()
    );
    cases
}

/// Writes `fixed.jsonl`: `many` of these cases, none of which needs a known
/// difference or a look with more shuffles.
fn bless_fixed(cases: &[Json], many: u64) {
    let kept: Vec<Json> = cases
        .iter()
        .filter(|c| not_given(c).next().is_none())
        .cloned()
        .collect();
    let chosen = selected(&kept, usize::try_from(many).unwrap());
    let lines = json_lines(chosen.into_iter().cloned());
    fs::write(path("tests/differential/fixed.jsonl"), lines).unwrap();
}

// Comparing fresh cases

/// How the engine did on some cases.
struct Comparison {
    /// The cases that differ, each with the engine's result.
    suspects: Vec<(Json, Json)>,
    /// How many cases each known difference took.
    known: BTreeMap<&'static str, usize>,
    /// The cases with too many results to tell.
    wide: usize,
}

fn comparison(cases: &[Json]) -> Comparison {
    let mut suspects: Vec<(Json, Json)> = Vec::new();
    let mut taken: BTreeMap<&'static str, usize> = BTreeMap::new();
    for case in cases {
        let results: Vec<Json> = not_given(case).collect();
        if let Some(got) = results.iter().find(|got| known(case, got).is_none()) {
            suspects.push((case.clone(), got.clone()));
        } else if let Some(k) = results.iter().find_map(|got| known(case, got)) {
            *taken.entry(k.name).or_default() += 1;
        }
    }
    let (found, wide) = confirmed(&suspects);
    let name = |c: &Json| c["name"].as_str().unwrap().to_owned();
    suspects.retain(|(c, _)| !found.contains(&name(c)) && !wide.contains(&name(c)));
    Comparison {
        suspects,
        known: taken,
        wide: wide.len(),
    }
}

// Making a case that differs smaller

/// Every value one step smaller: a member or an element left out, at any depth,
/// or an object given as `missing` or as one of the objects it holds. A `cast`
/// is not given as its argument: the generator writes one where the reference
/// stops on a value of another type, which would be another difference.
fn smaller(of: &Json) -> Vec<Json> {
    let mut all = Vec::new();
    match of {
        Json::Array(parts) => {
            for (at, part) in parts.iter().enumerate() {
                let mut without = parts.clone();
                without.remove(at);
                all.push(Json::Array(without));
                for less in smaller(part) {
                    let mut with = parts.clone();
                    with[at] = less;
                    all.push(Json::Array(with));
                }
            }
        }
        Json::Object(members) => {
            let whole = members.get("call").is_none_or(|c| c != "cast");
            for (key, v) in members {
                if whole {
                    let inner = v
                        .as_array()
                        .map_or_else(|| std::slice::from_ref(v), Vec::as_slice);
                    all.extend(inner.iter().filter(|o| o.is_object()).cloned());
                }
                let mut without = members.clone();
                without.remove(key);
                all.push(Json::Object(without));
                for less in smaller(v) {
                    let mut with = members.clone();
                    with.insert(key.clone(), less);
                    all.push(Json::Object(with));
                }
            }
            if whole && !members.contains_key("const") {
                all.push(json!({"const": null}));
            }
        }
        _ => {}
    }
    all
}

/// The length of what a case is run from.
fn size(case: &Json) -> usize {
    ["module", "trace", "environment"]
        .iter()
        .map(|part| case[*part].to_string().len())
        .sum()
}

/// The cases one step smaller than this one that can be run, the smallest
/// first: a smaller module that is still well formed, or an event, a field of
/// one or a reference's row left out.
fn reductions(case: &Json) -> Vec<Json> {
    let with = |at: &str, part: Json| {
        let mut less = case.clone();
        *less.pointer_mut(at).unwrap() = part;
        less
    };
    let mut all: Vec<Json> = smaller(&case["module"])
        .into_iter()
        .filter(|module| read(&module.to_string()).is_ok())
        .map(|module| with("/module", module))
        .collect();
    let without = |rows: &[Json], at: usize| {
        let mut rows = rows.to_vec();
        rows.remove(at);
        Json::Array(rows)
    };
    let events = case["trace"]["events"].as_array().unwrap();
    for (at, event) in events.iter().enumerate() {
        all.push(with("/trace/events", without(events, at)));
        for name in event["fields"].as_object().unwrap().keys() {
            let mut fields = event["fields"].as_object().unwrap().clone();
            fields.remove(name);
            all.push(with(&format!("/trace/events/{at}/fields"), fields.into()));
        }
    }
    let references = case["environment"]["references"].as_object();
    for (name, rows) in references.into_iter().flatten() {
        let rows = rows.as_array().unwrap();
        for at in 0..rows.len() {
            all.push(with(
                &format!("/environment/references/{name}"),
                without(rows, at),
            ));
        }
    }
    let most = size(case);
    all.retain(|less| size(less) < most);
    all.sort_by_cached_key(size);
    all
}

/// How a difference looks, so that a smaller case is taken only for the same
/// one: what the engine lacks, and what kind of thing the reference gives.
fn kind(case: &Json, got: &Json) -> (String, String) {
    let first = &case["outcomes"][0];
    let reference = first["crash"].as_str().map_or_else(
        || {
            first
                .as_object()
                .and_then(|o| o.keys().next().cloned())
                .unwrap_or_default()
        },
        |why| why.split(':').next().unwrap_or_default().to_owned(),
    );
    (
        got["lacks"].as_str().unwrap_or_default().to_owned(),
        reference,
    )
}

/// A case that differs made smaller, one step at a time, for as long as it
/// differs in the same way, and for five minutes at most.
fn smallest(case: &Json, got: &Json) -> (Json, Json) {
    let wanted = kind(case, got);
    let started = Instant::now();
    let mut best = (case.clone(), got.clone());
    'smaller: while started.elapsed() < Duration::from_secs(300) {
        for some in reductions(&best.0).chunks(100) {
            for less in asked_again(some) {
                let Some(got) = differs(&less).filter(|got| kind(&less, got) == wanted) else {
                    continue;
                };
                let still = (less, got);
                // With several outcomes, more shuffles may find the engine's.
                let one = still.0["outcomes"].as_array().unwrap().len() == 1;
                if one || {
                    let (found, wide) = confirmed(std::slice::from_ref(&still));
                    found.is_empty() && wide.is_empty()
                } {
                    best = still;
                    continue 'smaller;
                }
            }
        }
        break;
    }
    best
}

#[test]
#[ignore = "thousands of cases, and python3: the nightly runs it"]
fn generated_modules_give_what_the_reference_does() {
    let seed = number("OPENTIDE_MIR_SEED").unwrap_or(1).to_string();
    let one = number("OPENTIDE_MIR_CASE");
    let bless = number("OPENTIDE_MIR_BLESS");
    let started = Instant::now();
    let cases = generated(&seed, one, bless.is_some());
    let made = started.elapsed();
    let Comparison {
        mut suspects,
        known,
        wide,
    } = comparison(&cases);
    let taken: usize = known.values().sum();
    let compared = cases.len() - taken - wide - suspects.len();
    let several = |c: &&Json| c["outcomes"].as_array().unwrap().len() > 1;
    eprintln!(
        "mir-differential: compared {compared} cases of seed {seed} ({} with several outcomes), \
         {} differ, {wide} with too many results to tell, {taken} left to known differences \
         {known:?}; generated in {made:.1?}, all in {:.1?}",
        cases.iter().filter(several).count(),
        suspects.len(),
        started.elapsed(),
    );
    if one.is_some() {
        for case in &cases {
            eprintln!(
                "{}",
                said(case, &engine(&module_of(case), case, Picks::First))
            );
        }
    }
    // Every case that differs, with the engine's result, to look at them.
    if let Some(file) = std::env::var_os("OPENTIDE_MIR_SUSPECTS") {
        fs::write(file, json_lines(suspects.iter().map(with_result))).unwrap();
    }
    suspects.sort_by_cached_key(|(case, _)| size(case));
    if let Some((case, got)) = suspects.first() {
        let numbers: Vec<String> = suspects
            .iter()
            .map(|(c, _)| c["case"].to_string())
            .collect();
        let again = format!(
            "OPENTIDE_MIR_SEED={seed} OPENTIDE_MIR_CASE={} cargo test --locked -p opentide-mir \
             --test differential generated -- --ignored --nocapture",
            case["case"]
        );
        // Said before the case is made smaller, which takes a while and can fail.
        eprintln!(
            "seed {seed}: {} cases differ: {}\nThe smallest of them alone: {again}\n{}",
            suspects.len(),
            numbers[..numbers.len().min(50)].join(" "),
            said(case, got),
        );
        let (less, got) = smallest(case, got);
        panic!(
            "seed {seed}: {} cases differ. The smallest of them, case {}, made smaller:\n{}\
             This again: {again}",
            suspects.len(),
            case["case"],
            said(&less, &got),
        );
    }
    if one.is_some() {
        return;
    }
    // Most cases must have been compared: else the known differences are too
    // wide, or the generator's cases are.
    assert!(
        compared * 100 >= cases.len() * 90,
        "compared {compared} of {} cases",
        cases.len()
    );
    // The recorded cases hold what the reference answered when they were
    // written: ask it again.
    still_there(&asked_again(&recorded("known.jsonl")));
    let fixed = comparison(&asked_again(&recorded("fixed.jsonl")));
    let stale: Vec<String> = fixed
        .suspects
        .iter()
        .take(3)
        .map(|(case, got)| said(case, got))
        .collect();
    assert!(
        stale.is_empty() && fixed.known.is_empty(),
        "the reference no longer gives what fixed.jsonl records ({:?}):\n{}",
        fixed.known,
        stale.join("\n")
    );
    if let Some(many) = bless {
        bless_fixed(&cases, many);
    }
}

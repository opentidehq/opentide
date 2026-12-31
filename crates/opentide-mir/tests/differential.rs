//! `evaluate` against the specification's reference evaluator, on generated
//! modules and traces (#4516). The proof holds `evaluate` to the formal
//! definition; this holds the definition to `specs/mir.md`, whose reference
//! (`mir_reference.py`, vendored) is another reading of it.
//!
//! `differential/generate.py` makes the cases and runs the reference on them.
//! Where the engine may pick, a case has every result the reference found, and
//! the engine must give one of them for each pick.
//!
//! The text wins and the reference follows it, so any other result is a
//! departure of the engine, and has an issue. `differential/departures.py` has
//! each as a small patch of the reference that gives the engine's rule for that
//! one point. A result is excused only when the reference so patched, with one
//! or two of the patches, gives that very result, and each departure may excuse
//! so many cases and no more.
//!
//! - `the_fixed_set_*`: `differential/fixed.jsonl`, a few hundred cases with
//!   their results, none of which a departure touches. Each option and
//!   function has a case there whose result changes when it does.
//! - `each_departure_is_still_there`: `differential/known.jsonl`, the smallest
//!   case of each departure. Neither needs Python.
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
//! OPENTIDE_MIR_BLESS=400 OPENTIDE_MIR_SEED=1 OPENTIDE_MIR_CASES=12000 \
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

use std::collections::{BTreeMap, BTreeSet};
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
use common::{answered as written_in, environment, trace};

/// What [`engine`] says the engine lacks when it panics.
const PANIC: &str = "a panic";

/// The picks the engine is run with.
const PICKS: [Picks; 3] = [Picks::First, Picks::Last, Picks::Shuffled(3)];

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
    } else if outcome.get("lacks").is_some() {
        // A departure's own: the reference never says what it lacks so.
        outcome["lacks"].as_str() == lacks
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
        Lacks::Pattern(p) => format!("pattern {p}"),
        Lacks::Depth => "depth".to_owned(),
        Lacks::Budget => "budget".to_owned(),
        Lacks::Range => "range".to_owned(),
        Lacks::Module => "module".to_owned(),
    }
}

/// A case's module, which every case's must be: else the generator is wrong.
/// An answer to an open `any` stands in it as its key writes it; one that the
/// module does not take there is left for `evaluate` to refuse.
fn module_of(case: &Json) -> Checked {
    let open = &case["environment"]["open"];
    let module =
        written_in(&case["module"], open, &Json::Null).unwrap_or_else(|_| case["module"].clone());
    read(&module.to_string()).unwrap_or_else(|problems| {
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

/// Each different result of the engine, one pick or another, that the
/// reference did not give.
fn not_given(case: &Json) -> Vec<Json> {
    let module = module_of(case);
    let outcomes = case["outcomes"].as_array().unwrap();
    let mut all: Vec<Json> = Vec::new();
    for pick in PICKS {
        let got = engine(&module, case, pick);
        if !outcomes.iter().any(|o| gives(o, &got)) && !all.contains(&got) {
            all.push(got);
        }
    }
    all
}

/// Why the reference's first runs of a case did not have a result of the engine.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    /// The reference gives it, with more shuffles.
    Shuffled,
    /// The reference gives too many results to tell.
    Wide,
    /// The reference gives it once these departures patch it.
    Departs(Vec<String>),
    /// Nothing does: a difference.
    Real,
}

/// What `generate.py --explain` says of these results, in their order, up to
/// the `stop`th that is a difference. None takes a panic.
fn explained(results: &[(Json, Json)], stop: usize) -> Vec<Verdict> {
    if results.is_empty() {
        return Vec::new();
    }
    let stop = stop.to_string();
    let said = asked(
        &["--stop", &stop, "--explain"],
        results.iter().map(with_result),
    );
    let verdicts: Vec<Verdict> = said
        .lines()
        .zip(results)
        .map(|(line, (_, got))| match line.split_once(' ') {
            _ if got["lacks"] == PANIC => Verdict::Real,
            Some(("departs", names)) => {
                Verdict::Departs(names.split('+').map(str::to_owned).collect())
            }
            _ if line == "found" => Verdict::Shuffled,
            _ if line == "wide" => Verdict::Wide,
            _ => Verdict::Real,
        })
        .collect();
    let real = verdicts.iter().filter(|v| **v == Verdict::Real).count();
    assert!(
        verdicts.len() == results.len() || real >= stop.parse().unwrap(),
        "generate.py --explain stopped early"
    );
    verdicts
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

/// The most `fixed.jsonl` may weigh.
const FIXED_BYTES: u64 = 1_000_000;

#[test]
fn the_fixed_set_gives_what_the_reference_does() {
    let cases = recorded("fixed.jsonl");
    assert!(cases.len() >= 300, "{} cases", cases.len());
    let bytes = fs::metadata(path("tests/differential/fixed.jsonl"))
        .unwrap()
        .len();
    assert!(bytes < FIXED_BYTES, "fixed.jsonl has {bytes} bytes");
    // None of them needs a departure.
    let wrong: Vec<String> = cases
        .iter()
        .filter_map(|case| not_given(case).first().map(|got| said(case, got)))
        .collect();
    assert!(
        wrong.is_empty(),
        "{} of {} cases differ:\n{}",
        wrong.len(),
        cases.len(),
        wrong[..wrong.len().min(3)].join("\n")
    );
}

/// Each departure has a smallest case that still shows it: when it no longer
/// does, the engine was fixed, and the departure goes.
#[test]
fn each_departure_is_still_there() {
    still_there(&recorded("known.jsonl"));
}

/// Each of these cases shows its departure: the engine gives a result that the
/// reference does not (`outcomes`), and each such is one that the reference so
/// patched gives (`departed`).
fn still_there(cases: &[Json]) {
    let mut names = BTreeSet::new();
    let mut fixed = Vec::new();
    for case in cases {
        let name = case["departure"].as_str().unwrap();
        assert!(names.insert(name), "two cases for {name}");
        assert!(
            case["issue"].as_str().is_some_and(|i| i.starts_with('#')),
            "{name}: no issue"
        );
        let results = not_given(case);
        let departed = case["departed"].as_array().unwrap();
        if results.is_empty()
            || !results
                .iter()
                .all(|got| departed.iter().any(|o| gives(o, got)))
        {
            fixed.push(format!(
                "{name} ({}): the engine gives {:?}, the reference {}, and patched {}",
                case["issue"], results, case["outcomes"], case["departed"]
            ));
        }
    }
    assert!(
        fixed.is_empty(),
        "these departures do not show any more, or not as departures.py says:\n{}",
        fixed.join("\n")
    );
}

/// What the nightly makes smaller stays a case that can be run.
#[test]
fn a_case_made_smaller_can_be_run() {
    let some = recorded("fixed.jsonl").into_iter().take(20);
    for case in recorded("known.jsonl").into_iter().chain(some) {
        let smaller = reductions(&case);
        assert!(!smaller.is_empty(), "nothing smaller than {case}");
        for less in smaller {
            assert!(size(&less) < size(&case), "{less}");
            engine(&module_of(&less), &less, Picks::First);
        }
    }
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
        sqrt log exp sin cos tan asin acos atan atan2
    agg.agg: count distinct sum avg min max variance percentile first last any list set row_number
        rank lag lead stdev
    has: field of const call choose else bool scalar column params run param element row box open
        example all any not settle lit present truth test lists holds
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

#[test]
fn the_fixed_set_names_everything_the_specification_does() {
    let cases = recorded("fixed.jsonl");
    let used: BTreeSet<String> = cases.iter().flat_map(censused).collect();
    let gaps: Vec<String> = names(NAMED).difference(&used).cloned().collect();
    assert!(gaps.is_empty(), "no case has {gaps:?}");
}

/// Naming a thing does not hold it: of each of these some case's result
/// changes when it is flipped or left out, as `generate.py --effects` found
/// when the set was written.
const EFFECTS: &str = "
    alert.active alert.cap alert.consumes alert.dedup alert.delay
    alert.guardrails alert.guardrails#2 alert.guardrails#3 alert.guardrails#4
    alert.guardrails.edge alert.guardrails.edge.of alert.guardrails.edge.of#2
    alert.guardrails.edge.of#3 alert.guardrails.edge.of#4
    alert.missing_key=alone alert.missing_key=drop alert.missing_key=same
    alert.n=0 alert.n=1 alert.n=2 alert.n=3 alert.past=all alert.past=drop
    alert.past=fold alert.past=rest alert.suppression alert.unit=event
    alert.unit=group alert.unit=row alert.unit=run alert.what=alert
    alert.what=notification alerts.window=run any.elements any.where
    apply.kind=inner apply.kind=left apply.max apply.past=cut apply.past=fail
    avg.empty=missing avg.where call.case=exact call.half=away call.origin
    call.past=cut call.past=missing call.result=floor call.result=real
    call.result=truncate call.width call:abs call:add call:atan2
    call:base64_decode call:bin call:bit_and call:bit_or call:bit_xor
    call:capture call:cast call:ceil call:coalesce call:concat call:date_diff
    call:date_part call:divide call:entries call:floor call:format_number
    call:format_time call:get call:greatest call:hash call:hex_decode
    call:index_of call:join call:least call:length call:list call:list_concat
    call:list_distinct call:list_filter call:list_map call:list_sort
    call:list_sum call:list_zip call:lower call:modulo call:multiply
    call:parse_json call:parse_time call:pow call:replace call:reverse
    call:round call:size call:slice call:split call:substring call:subtract
    call:to_json call:trim call:truncate call:type_of call:upper call:url_decode
    count.elements count.empty_list count.where distinct.elements distinct.where
    expand.empty=drop expand.empty=keep expand.maps=entries expand.maps=one
    expand.missing=drop expand.missing=keep fill.on_empty=none fill.on_empty=row
    first.elements first.skip_missing first.skip_missing=False
    first.skip_missing=True first.where frame.rows.end=-1 frame.rows.end=0
    frame.rows.end=1 frame.rows.end=1#2 frame.rows.end=1#3 frame.rows.end=2
    frame.rows.end=4 frame.rows.end=None frame.rows.start=-1 frame.rows.start=-2
    frame.rows.start=-3 frame.rows.start=0 frame.rows.start=1
    frame.rows.start=None group.list_key=each/every group.list_key=each/missing
    group.list_key=each/whole group.list_key=every/each
    group.list_key=every/each#2 group.list_key=every/each#3
    group.list_key=every/each#4 group.list_key=every/missing
    group.list_key=every/whole group.list_key=missing group.list_key=whole
    group.max_groups group.max_groups=0 group.max_groups=1 group.max_groups=2
    group.missing_key=alone group.missing_key=drop group.missing_key=same
    group.on_empty=none group.on_empty=row hop.origin hop.partial=drop
    hop.partial=drop#2 hop.partial=drop#3 hop.partial=drop#4 hop.partial=keep
    join.clash=left join.clash=right join.clash=right#2 join.clash=right#3
    join.kind=anti join.kind=full join.kind=inner join.kind=left join.kind=right
    join.kind=semi join.list_key=each/missing join.list_key=missing
    join.list_key=whole join.missing_key=alone join.missing_key=drop
    join.missing_key=same join.where keep.list_key=missing keep.list_key=whole
    keep.missing_key=alone keep.missing_key=drop keep.missing_key=same keep.n=0
    keep.n=1 keep.n=2 keep.n=3 keep.n=5 keep.past=cut keep.past=fail
    keep.past=off keep.ties=all keep.ties=pick last.elements
    last.skip_missing=True last.where list.elements list.empty=list
    list.empty=missing list.max list.where max.elements max.empty=missing
    max.where min.elements min.empty=missing min.where order.dir=asc
    order.dir=desc order.missing=first.asc order.missing=first.desc
    order.missing=last.asc order.missing=last.desc percentile.method=linear
    percentile.method=nearest percentile.method=nearest#2
    percentile.method=nearest#3 percentile.method=nearest#4 percentile.where
    scan.list_key=missing scan.list_key=whole scan.missing_key=alone
    scan.missing_key=drop scan.missing_key=same sequence.edge=splits
    sequence.edge=stays sequence.events sequence.events#2 sequence.events#3
    sequence.events#4 sequence.in_order=False sequence.list_key=each/every
    sequence.list_key=each/missing sequence.list_key=each/whole
    sequence.list_key=missing sequence.list_key=whole sequence.missing_key=alone
    sequence.missing_key=drop sequence.missing_key=same sequence.pick=every/one
    sequence.pick=every/pending sequence.pick=one sequence.pick=pending
    sequence.reuse=False sequence.reuse=True sequence.settled=False
    sequence.settled=True sequence.where sequence.within session.edge=splits
    session.edge=stays session.ends session.list_key=missing
    session.list_key=whole session.max_gap session.max_gap.not-max_span
    session.max_rows session.max_rows#2 session.max_rows#3 session.max_rows#4
    session.max_rows=1 session.max_rows=2 session.max_rows=3
    session.max_rows=3#2 session.max_span session.max_span.not-max_gap
    session.missing_key=alone session.missing_key=drop session.missing_key=same
    session.starts set.empty=list set.empty=missing set.max set.where
    source.clock=arrived source.clock=time source.window=all source.window=run
    stdev.one=0 stdev.one=missing stdev.over=sample stdev.where
    sum.empty=missing sum.where test.both_missing test.case=ascii
    test.case=simple test.elements test.elements=all test.elements=any
    test.elements=single test.elements=whole test.match=all test.match=any
    test.missing=False test.missing=True test.missing=unknown test.negated=False
    test.negated=True test.span=part test.span=whole variance.one=0
    variance.one=missing variance.over=population variance.over=population#2
    variance.over=population#3 variance.over=population#4
    variance.over=population.of-several variance.over=population.of-several#2
    variance.over=population.of-several#3 variance.over=sample variance.where
    window.list_key=missing window.list_key=whole window.missing_key=alone
    window.missing_key=drop window.missing_key=same window.reset
";

#[test]
fn the_fixed_set_holds_what_each_option_does() {
    let had: BTreeSet<String> = recorded("fixed.jsonl").iter().flat_map(effects).collect();
    let wanted: BTreeSet<String> = EFFECTS.split_whitespace().map(str::to_owned).collect();
    let gaps: Vec<&String> = wanted.difference(&had).collect();
    assert!(gaps.is_empty(), "no case's result changes with {gaps:?}");
}

/// What `generate.py --effects` found of a case.
fn effects(case: &Json) -> impl Iterator<Item = String> {
    let all = case["effects"].as_array().into_iter().flatten();
    all.map(|e| e.as_str().unwrap().to_owned())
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

/// What `generate.py` says of these cases, given to it in a file: the last of
/// `args` is the option that takes the file.
fn asked(args: &[&str], cases: impl IntoIterator<Item = Json>) -> String {
    let file = std::env::temp_dir().join(format!("opentide-mir-{}.jsonl", std::process::id()));
    fs::write(&file, json_lines(cases)).unwrap();
    let said = generator(&[args, &[file.to_str().unwrap()]].concat());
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
    parsed(&asked(&["--outcomes"], cases.into_iter().cloned()))
}

/// A case with the engine's result beside the reference's.
fn with_result((case, got): &(Json, Json)) -> Json {
    let mut case = case.clone();
    case["result"] = got.clone();
    case
}

/// Cases that each add a name no case before them has, then as many of the
/// others as make `many`: short ones, with few outcomes.
fn selected(cases: &[Json], many: usize) -> Vec<&Json> {
    let held = |c: &Json| -> BTreeSet<String> {
        let mut all = censused(c);
        all.extend(effects(c).map(|e| format!("effect {e}")));
        all
    };
    let small: Vec<(&Json, BTreeSet<String>)> = cases
        .iter()
        .filter(|c| c["outcomes"].as_array().unwrap().len() <= 8 && c.to_string().len() <= 6000)
        .map(|c| (c, held(c)))
        .collect();
    let mut open: BTreeSet<String> = names(NAMED);
    open.extend(
        cases
            .iter()
            .flat_map(effects)
            .map(|e| format!("effect {e}")),
    );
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

/// Cases fresh from the generator: `count` of them from the one with the number
/// `from`, those left out that the reference takes too long for.
fn generated(seed: &str, from: u64, count: u64, bless: bool) -> Vec<Json> {
    let (from, of) = (from.to_string(), count.to_string());
    let mut args = vec!["--seed", seed, "--from", &from, "--cases", &of];
    if bless {
        args.extend(["--shuffles", "400"]);
    }
    let cases: Vec<Json> = parsed(&generator(&args));
    // Nothing but the cases the reference takes too long for is left out.
    assert!(
        !cases.is_empty() && cases.len() as u64 * 100 >= count * 98,
        "{} of {count} cases from {from}",
        cases.len()
    );
    cases
}

/// Writes `fixed.jsonl`: `many` of these cases, none of which needs a departure
/// or a look with more shuffles, each with what `--effects` finds of it.
fn bless_fixed(cases: &[Json], many: u64) {
    let kept = cases
        .iter()
        .filter(|c| not_given(c).is_empty())
        .filter(|c| c["outcomes"].as_array().unwrap().len() <= 8 && c.to_string().len() <= 6000)
        .cloned();
    let kept = parsed(&asked(&["--effects"], kept));
    let had: BTreeSet<String> = kept.iter().flat_map(effects).collect();
    let gaps: Vec<&str> = EFFECTS
        .split_whitespace()
        .filter(|e| !had.contains(*e))
        .collect();
    assert!(
        gaps.is_empty(),
        "no case's result changes with {gaps:?}: {had:?}"
    );
    let chosen = selected(&kept, usize::try_from(many).unwrap());
    let lines = json_lines(chosen.into_iter().cloned());
    fs::write(path("tests/differential/fixed.jsonl"), lines).unwrap();
}

// Comparing fresh cases

/// The cases of one call of the generator.
const CHUNK: u64 = 1000;

/// After so many differences no more is looked for, but where all are written
/// to a file.
const STOP: usize = 20;

/// The file that every difference is written to, with the engine's result, to
/// look at them: `OPENTIDE_MIR_SUSPECTS`.
const SUSPECTS: &str = "OPENTIDE_MIR_SUSPECTS";

fn stop() -> usize {
    std::env::var_os(SUSPECTS).map_or(STOP, |_| usize::MAX)
}

/// How the engine did on the cases compared so far.
#[derive(Default)]
struct Comparison {
    cases: usize,
    several: usize,
    /// Each result that nothing explains, with its case: up to [`STOP`].
    real: Vec<(Json, Json)>,
    /// The cases each departure excused a result of.
    departures: BTreeMap<String, BTreeSet<String>>,
    /// The cases with too many results to tell.
    wide: BTreeSet<String>,
    /// The cases with a result that a departure gives.
    departed: BTreeSet<String>,
    said: bool,
}

/// The number of a case alone, run again.
fn again(seed: &str, case: &Json) -> String {
    format!(
        "OPENTIDE_MIR_SEED={seed} OPENTIDE_MIR_CASE={} cargo test --locked -p opentide-mir \
         --test differential generated -- --ignored --nocapture",
        case["case"]
    )
}

impl Comparison {
    fn compare(&mut self, seed: &str, cases: &[Json]) {
        let name = |c: &Json| c["name"].as_str().unwrap().to_owned();
        self.cases += cases.len();
        self.several += cases
            .iter()
            .filter(|c| c["outcomes"].as_array().unwrap().len() > 1)
            .count();
        let mut results: Vec<(Json, Json)> = cases
            .iter()
            .flat_map(|c| not_given(c).into_iter().map(|got| (c.clone(), got)))
            .collect();
        results.sort_by_cached_key(|(case, _)| size(case));
        // Said before any confirmation: what a broad fault breaks shows at once.
        if let Some((case, got)) = results.first() {
            eprintln!(
                "seed {seed}: {} results of {} cases are not ones that the reference's first runs \
                 give; the smallest, case {}: {}",
                results.len(),
                cases.len(),
                case["case"],
                again(seed, case),
            );
            if !std::mem::replace(&mut self.said, true) {
                eprintln!("{}", said(case, got));
            }
        }
        let stop = stop() - self.real.len();
        for (verdict, (case, got)) in explained(&results, stop).into_iter().zip(results) {
            match verdict {
                Verdict::Shuffled => {}
                Verdict::Wide => {
                    self.wide.insert(name(&case));
                }
                Verdict::Departs(by) => {
                    self.departed.insert(name(&case));
                    for departure in by {
                        self.departures
                            .entry(departure)
                            .or_default()
                            .insert(name(&case));
                    }
                }
                Verdict::Real => {
                    eprintln!(
                        "seed {seed}: case {} differs, and no departure explains it: {}",
                        case["case"],
                        again(seed, &case)
                    );
                    self.real.push((case, got));
                }
            }
        }
    }

    fn tally(&self) -> BTreeMap<&str, usize> {
        self.departures
            .iter()
            .map(|(of, cases)| (of.as_str(), cases.len()))
            .collect()
    }

    /// Fails when there is a difference: with the smallest of them made smaller.
    fn holds(&mut self, seed: &str) {
        self.real.sort_by_cached_key(|(case, _)| size(case));
        let Some((case, got)) = self.real.first() else {
            return;
        };
        let numbers: Vec<String> = self
            .real
            .iter()
            .map(|(c, _)| c["case"].to_string())
            .collect();
        let many = if self.real.len() < stop() {
            ""
        } else {
            "at least "
        };
        eprintln!(
            "seed {seed}: {many}{} results differ, of cases {}\nThe smallest of them alone: {}\n{}",
            self.real.len(),
            numbers.join(" "),
            again(seed, case),
            said(case, got),
        );
        let (less, got) = smallest(case, got);
        panic!(
            "seed {seed}: {many}{} results differ. The smallest of them, case {}, made smaller:\n\
             {}This again: {}",
            self.real.len(),
            case["case"],
            said(&less, &got),
            again(seed, case)
        );
    }
}

/// Departures take no more than their share, which `departures.py` sets: a
/// departure that takes more excuses what it should not, or the engine got
/// worse at its point.
fn capped(tally: &BTreeMap<&str, usize>, cases: usize) {
    let departures = generator(&["--departures"]);
    let over: Vec<String> = departures
        .lines()
        .filter_map(|line| {
            let (name, cap) = line.split_once(' ')?;
            let cap: usize = cap.parse().unwrap();
            let had = tally.get(name).copied().unwrap_or_default();
            // A few cases more for a run of a few.
            (had > (cap * cases).div_ceil(1000) + 3)
                .then(|| format!("{name} excused {had} of {cases} cases, {cap} in 1000 at most"))
        })
        .collect();
    assert!(over.is_empty(), "{}", over.join("\n"));
}

/// Results that the engine never gives must not pass for a departure: of some
/// cases, four wrong results each, and under one in a hundred may be excused.
fn wrong_is_not_excused(cases: &[Json]) {
    let wrong = |part: &str| {
        json!([
            {part: [{"events": ["e0"], "columns": {"wrong": 1}}]},
            {part: []},
            {"lacks": "depth"},
            {"lacks": "range"},
        ])
    };
    let every = (cases.len() / 300).max(1);
    let some: Vec<Json> = cases
        .iter()
        .step_by(every)
        .map(|case| {
            let mut case = case.clone();
            let part = if case["module"]["alert"].is_null() {
                "rows"
            } else {
                "alerts"
            };
            case["results"] = wrong(part);
            case
        })
        .collect();
    let offered = some.len() * 4;
    let excused: usize = asked(&["--excuses"], some)
        .lines()
        .map(|line| line.parse::<usize>().unwrap())
        .sum();
    eprintln!("mir-differential: departures excuse {excused} of {offered} wrong results");
    assert!(
        excused * 100 < offered,
        "departures excuse {excused} of {offered} wrong results"
    );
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
            let still: Vec<(Json, Json)> = asked_again(some)
                .into_iter()
                .filter_map(|less| {
                    let got = not_given(&less)
                        .into_iter()
                        .find(|got| kind(&less, got) == wanted)?;
                    Some((less, got))
                })
                .collect();
            let verdicts = explained(&still, 1);
            if let Some((_, still)) = verdicts
                .into_iter()
                .zip(still)
                .find(|(verdict, _)| *verdict == Verdict::Real)
            {
                best = still;
                continue 'smaller;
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
    let count = number("OPENTIDE_MIR_CASES").unwrap_or(2000);
    let bless = number("OPENTIDE_MIR_BLESS");
    let mut comparison = Comparison::default();
    if let Some(one) = number("OPENTIDE_MIR_CASE") {
        let cases = generated(&seed, one, 1, false);
        for case in &cases {
            eprintln!(
                "{}",
                said(case, &engine(&module_of(case), case, Picks::First))
            );
        }
        comparison.compare(&seed, &cases);
        eprintln!("departures: {:?}", comparison.tally());
        comparison.holds(&seed);
        return;
    }
    let started = Instant::now();
    let mut all = Vec::new();
    for from in (0..count).step_by(usize::try_from(CHUNK).unwrap()) {
        let cases = generated(&seed, from, CHUNK.min(count - from), bless.is_some());
        comparison.compare(&seed, &cases);
        all.extend(cases);
        if comparison.real.len() >= stop() {
            break;
        }
    }
    let cases = comparison.cases;
    let different: BTreeSet<String> = comparison
        .real
        .iter()
        .map(|(c, _)| c["name"].to_string())
        .collect();
    let compared = cases - comparison.wide.len() - different.len();
    eprintln!(
        "mir-differential: compared {compared} cases of seed {seed} ({} with several outcomes), \
         {} differ, {} with too many results to tell, {} with a result that a departure of the \
         engine gives {:?}; all in {:.1?}",
        comparison.several,
        different.len(),
        comparison.wide.len(),
        comparison.departed.len(),
        comparison.tally(),
        started.elapsed(),
    );
    if let Some(file) = std::env::var_os(SUSPECTS) {
        fs::write(file, json_lines(comparison.real.iter().map(with_result))).unwrap();
    }
    comparison.holds(&seed);
    capped(&comparison.tally(), cases);
    // Most cases must have been compared as the reference has them: else the
    // departures are too many to tell much, or the generator's cases are.
    let exact = compared - comparison.departed.len();
    assert!(
        exact * 100 >= cases * 70,
        "only {exact} of {cases} cases are the reference's own"
    );
    wrong_is_not_excused(&all);
    // The recorded cases hold what the reference answered when they were
    // written: ask it again.
    let known = asked_again(&recorded("known.jsonl"));
    still_there(&known);
    let listed: BTreeSet<String> = generator(&["--departures"])
        .lines()
        .filter_map(|line| Some(line.split_once(' ')?.0.to_owned()))
        .collect();
    let recorded_of: BTreeSet<String> = known
        .iter()
        .map(|c| c["departure"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(
        listed, recorded_of,
        "left: departures.py; right: known.jsonl's cases"
    );
    if let Some(many) = bless {
        bless_fixed(&all, many);
        return;
    }
    let fixed = asked_again(&recorded("fixed.jsonl"));
    let stale: Vec<String> = fixed
        .iter()
        .filter_map(|case| not_given(case).first().map(|got| said(case, got)))
        .take(3)
        .collect();
    assert!(
        stale.is_empty(),
        "the reference no longer gives what fixed.jsonl records:\n{}",
        stale.join("\n")
    );
}

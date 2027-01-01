//! What every language's lowering is held to: its profile against its
//! catalogue ([`census`]), its rows against cases ([`cases`]), and its code
//! against real queries ([`corpus`]). A case's rows are those of the reference
//! evaluator ([`run`]) and of the proved one ([`evaluate`]).
#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

pub mod evaluate;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use opentide_lower::form::Term;
use opentide_lower::profile::{
    Answer, Given, Lowers, Profile, QUESTIONS, around, asks, fill, unnamed_open,
};
use opentide_lower::session::{Lowered, Refused};
use opentide_mir::Checked;
use serde::Deserialize;
use serde_json::{Value, json};

/// The root of the repository.
pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Where a case's rows come from.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Says {
    /// The vendor's engine was asked.
    Measured,
    /// The vendor's documentation has this example, or states this result.
    Documented,
    /// Worked out by hand from what the profile's rows say.
    Hand,
}

/// A query, a log, and the rows it gives.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    /// Its name, one in its file.
    pub name: String,
    /// The query.
    pub query: String,
    /// What the language needs beside the query, in its own form.
    #[serde(default)]
    pub with: Value,
    /// The rows of the profile that it is a case of: `function::lower`.
    covers: Vec<String>,
    says: Says,
    /// The page, the measurement, or why it is so by hand.
    source: String,
    /// The time of the run; 2026-01-02T00:00:00Z by default.
    now: Option<String>,
    /// The time range that a hunt is run over, as a duration up to `now`. The
    /// query does not say it, so the evaluator is given it as a schedule.
    window: Option<String>,
    /// The log, as in a trace. `id` is `a`, `b`, `c` … by default, `source`
    /// `events`, and `time` one second after the event before it, from
    /// 2026-01-01T00:00:00Z.
    events: Vec<BTreeMap<String, Value>>,
    /// The answers of an environment: `references`, `boxes`, `open`, `pick`. An
    /// open value without one has to give the same rows for each candidate. A box
    /// whose answer is `"fails"` is one that the host fails on ([`fail_boxes`]).
    #[serde(default)]
    environment: BTreeMap<String, Value>,
    /// The boxes that the host fails on.
    #[serde(skip)]
    pub fails: Vec<String>,
    /// The events whose rows it gives, when no row is made of several.
    ids: Option<Vec<String>>,
    /// Else the columns of the rows it gives.
    rows: Option<Vec<Value>>,
    /// The columns of `rows` whose lists stand in an order that the vendor's
    /// engine picks and promises nothing about: they are compared without it.
    #[serde(default)]
    any_order: Vec<String>,
    /// Whether the fractions of its `rows` may differ in their last digits: the
    /// specification gives the double nearest to the exact value of a root, a
    /// logarithm, an angle or a `stdev`, and the vendor's library may be a few
    /// digits away. A case that has it and does not need it fails.
    #[serde(default)]
    pub last_digits: bool,
    /// The issue that lists this case as a known difference: the vendor gives the `rows`,
    /// and the module something else. A case that has it and does not need it fails.
    known_difference: Option<String>,
    /// The columns of `rows` that hold what the vendor shows of a number, six digits
    /// after its point, where it computes with the whole number (Splunk's `percent`): the
    /// module's number is rounded to them. A case that has it and does not need it fails.
    #[serde(default)]
    six_digits: Vec<String>,
    /// Whether its module is left out of the snapshot: where cases are many, a few
    /// show what the modules are like, and the rows hold the others.
    #[serde(default)]
    quiet: bool,
    /// Else that it fails the run.
    #[serde(default)]
    stops: bool,
}

/// The cases of a language, `tests/cases/<language>.json`.
fn read_cases(language: &str) -> Vec<Case> {
    let path = root().join(format!("crates/opentide-lower/tests/cases/{language}.json"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut cases: Vec<Case> =
        serde_json::from_str(&text).unwrap_or_else(|e| panic!("{language}: {e}"));
    cases.iter_mut().for_each(fail_boxes);
    let mut names = BTreeSet::new();
    for case in &cases {
        assert!(names.insert(&case.name), "two cases are `{}`", case.name);
        let page = case.source.contains("https://");
        assert!(
            !case.source.is_empty() && (page || !matches!(case.says, Says::Documented)),
            "{}: what is documented has its page, and every case a source",
            case.name
        );
        assert!(
            (case.known_difference.as_ref())
                .is_none_or(|issue| issue.starts_with("https://github.com/opentidehq/")),
            "{}: a known difference names its issue",
            case.name
        );
        assert!(
            case.known_difference.is_none() || case.rows.is_some(),
            "{}: a known difference has the rows that the vendor gives",
            case.name
        );
        let ends = [case.ids.is_some(), case.rows.is_some(), case.stops];
        assert!(
            ends.iter().filter(|end| **end).count() == 1,
            "{}: a case has one of `ids`, `rows` and `stops`",
            case.name
        );
    }
    cases
}

/// The boxes of a case that the host fails on give nothing, as `on_failure:
/// missing` has it. No evaluator is told of a failure, so [`lower_all`] holds that
/// each of them says so.
fn fail_boxes(case: &mut Case) {
    let boxes = case
        .environment
        .get_mut("boxes")
        .and_then(Value::as_object_mut);
    for (name, answer) in boxes.into_iter().flatten() {
        if answer == "fails" {
            case.fails.push(name.clone());
            *answer = json!({ "else": null });
        }
    }
}

/// A case's log as a trace.
fn trace(case: &Case) -> Value {
    let events: Vec<Value> = case
        .events
        .iter()
        .enumerate()
        .map(|(n, event)| {
            for name in event.keys() {
                assert!(
                    ["id", "source", "time", "arrived", "fields"].contains(&name.as_str()),
                    "{}: an event has no `{name}`",
                    case.name
                );
            }
            let id = char::from_u32(u32::from('a') + u32::try_from(n).unwrap()).unwrap();
            let or = |name: &str, value: Value| event.get(name).cloned().unwrap_or(value);
            let mut made = json!({
                "id": or("id", json!(id.to_string())),
                "source": or("source", json!("events")),
                "time": or("time", json!(format!("2026-01-01T00:{:02}:{:02}Z", n / 60, n % 60))),
                "fields": or("fields", json!({})),
            });
            if let Some(arrived) = event.get("arrived") {
                made["arrived"] = arrived.clone();
            }
            made
        })
        .collect();
    json!({
        "now": case.now.as_deref().unwrap_or("2026-01-02T00:00:00Z"),
        "events": events,
    })
}

/// A module as a value, for a snapshot and for the evaluator.
fn value(module: &Checked) -> Value {
    serde_json::from_str(&module.write()).unwrap()
}

/// What the evaluator says is wrong with some cases, four parts of them at once. Each part takes
/// every fourth case: the slow ones stand together in a file.
pub fn run(cases: &[(&Case, Value)]) -> Vec<String> {
    const PARTS: usize = 4;
    std::thread::scope(|scope| {
        let parts: Vec<_> = (0..PARTS.min(cases.len()))
            .map(|part| scope.spawn(move || run_part(cases.iter().skip(part).step_by(PARTS))))
            .collect();
        parts
            .into_iter()
            .flat_map(|part| part.join().unwrap())
            .collect()
    })
}

/// A case's module as it is run: with a schedule of the case's `window`, where it has one.
fn as_run(case: &Case, module: &Value) -> Value {
    let mut module = module.clone();
    if let Some(window) = &case.window {
        assert!(
            module["alert"].is_null(),
            "{}: it has a schedule",
            case.name
        );
        module["alert"] = json!({"unit": "row", "schedule": {"every": window, "lookback": window}});
    }
    module
}

fn run_part<'a>(cases: impl Iterator<Item = &'a (&'a Case, Value)>) -> Vec<String> {
    let reference =
        root().join("crates/testdata/conformance/specifications-mir/scripts/mir_reference.py");
    let given: Vec<Value> = cases
        .map(|(case, module)| {
            json!({
                "name": case.name,
                "module": as_run(case, module),
                "trace": trace(case),
                "environment": case.environment,
                "ids": case.ids,
                "rows": case.rows,
                "any_order": case.any_order,
                "last_digits": case.last_digits,
                "six_digits": case.six_digits,
                "stops": case.stops,
                "known_difference": case.known_difference.is_some(),
            })
        })
        .collect();
    let mut child = Command::new("python3")
        .args(["-I", "-X", "utf8"])
        .arg(root().join("crates/opentide-lower/tests/common/run_cases.py"))
        .arg(reference)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();
    let input = serde_json::to_vec(&given).unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let out = child.wait_with_output().unwrap();
    let mut lines: Vec<String> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect();
    let last = lines.pop();
    assert_eq!(
        last,
        Some(format!("ran {}", given.len())),
        "the evaluator stopped early"
    );
    lines
}

/// Every case gives its rows on both evaluators, and `tests/snapshots/` holds its module.
pub fn cases(profile: &Profile, lower: impl Fn(&Case) -> Result<Lowered, Refused>) {
    let cases = read_cases(&profile.language);
    let lowered = lower_all(&cases, lower);
    let wrong = run(&lowered);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    record(profile, &lowered);
}

/// [`cases`] on the proved evaluator alone, for a language whose rows on the reference are several
/// tests ([`rows_of_part`]).
pub fn modules(profile: &Profile, lower: impl Fn(&Case) -> Result<Lowered, Refused>) {
    record(profile, &lower_all(&read_cases(&profile.language), lower));
}

/// Every `parts`th case, from `part` on, gives its rows.
pub fn rows_of_part(
    profile: &Profile,
    part: usize,
    parts: usize,
    lower: impl Fn(&Case) -> Result<Lowered, Refused>,
) {
    let cases = read_cases(&profile.language);
    let lowered = lower_all(cases.iter().skip(part).step_by(parts), lower);
    assert!(!lowered.is_empty(), "part {part} has no case");
    let wrong = run_part(lowered.iter());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn lower_all<'a>(
    cases: impl IntoIterator<Item = &'a Case>,
    lower: impl Fn(&Case) -> Result<Lowered, Refused>,
) -> Vec<(&'a Case, Value)> {
    cases
        .into_iter()
        .map(|case| {
            let lowered = lower(case).unwrap_or_else(|e| panic!("{}: {e}", case.name));
            assert_eq!(lowered.gave_up, None, "{}: {}", case.name, case.query);
            assert!(
                lowered.mended.is_empty(),
                "{}: {:?}",
                case.name,
                lowered.mended
            );
            // What a proof of the translation says is said of a module with no box for size.
            assert!(
                lowered.large.is_empty(),
                "{}: a box for size at {:?}: {}",
                case.name,
                lowered.large,
                case.query
            );
            // A plan that nests too deep is pulled out with nothing in `mended`.
            assert!(
                lowered.as_drafted,
                "{}: not as drafted: {}",
                case.name, case.query
            );
            let module = value(&lowered.module);
            for name in &case.fails {
                let all = each_box(&module);
                let named: Vec<_> = all.iter().filter(|b| b["box"] == **name).collect();
                assert!(!named.is_empty(), "{}: no box is `{name}`", case.name);
                for of in named {
                    let then = &of["on_failure"];
                    assert_eq!(then, "missing", "{}: the host fails on {of}", case.name);
                }
            }
            (case, module)
        })
        .collect()
}

/// Runs every case on the proved evaluator, and compares its module with its snapshot. The rows of
/// the profile without a case are in one too: that list only shrinks. So is the number of cases that
/// the proved evaluator can't answer.
fn record(profile: &Profile, lowered: &[(&Case, Value)]) {
    let (wrong, tally) = evaluate::run(lowered);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let mut covered = BTreeSet::new();
    let mut modules = String::new();
    for (case, module) in lowered {
        for name in &case.covers {
            let known = name
                .split_once("::")
                .is_some_and(|(of, name)| profile.row(of, name).is_some());
            assert!(known, "{}: the profile has no row `{name}`", case.name);
            covered.insert(name.clone());
        }
        if !case.quiet {
            writeln!(modules, "## {}\n{}\n{module}\n", case.name, case.query).unwrap();
        }
    }
    let without: BTreeSet<String> = profile
        .rows()
        .filter(|(_, _, row)| !matches!(row.lowers, Lowers::Nothing(_) | Lowers::Box(_)))
        .map(|(of, name, _)| format!("{of}::{name}"))
        .filter(|name| !covered.contains(name))
        .collect();
    let without: Vec<String> = without.into_iter().collect();
    snapshot(&profile.language, "evaluated", &tally.table());
    snapshot(&profile.language, "modules", &modules);
    snapshot(
        &profile.language,
        "rows_without_a_case",
        &without.join("\n"),
    );
}

fn snapshot(language: &str, what: &str, text: &str) {
    insta::with_settings!({
        snapshot_path => "../snapshots",
        prepend_module_to_snapshot => false,
        omit_expression => true,
    }, {
        insta::assert_snapshot!(format!("{language}__{what}"), text);
    });
}

/// The profile answers the ten questions, has a row for every entry of the
/// language's catalogue (`(kind, name)`), and each of its rows is a well-formed
/// part of a module. `except` has the entries without a row, and why.
pub fn census<'a>(
    profile: &Profile,
    catalogue: impl IntoIterator<Item = (&'a str, String)>,
    except: &[(&str, &str, &str)],
) {
    let mut wrong = Vec::new();
    let answered: Vec<&str> = profile
        .answers
        .iter()
        .map(|a: &Answer| a.to.as_str())
        .collect();
    for question in QUESTIONS {
        if !answered.contains(&question) {
            wrong.push(format!("it does not answer `{question}`"));
        }
    }
    for answer in &profile.answers {
        if !QUESTIONS.contains(&answer.to.as_str()) {
            wrong.push(format!("`{}` is no question", answer.to));
        }
        if answer.says.is_empty() || answer.source.is_empty() {
            wrong.push(format!(
                "the answer to `{}` has no text or source",
                answer.to
            ));
        }
    }
    let catalogue: BTreeSet<(&str, String)> = catalogue.into_iter().collect();
    assert!(!catalogue.is_empty(), "no catalogue");
    for (of, name) in &catalogue {
        let excused = except.iter().any(|(o, n, _)| o == of && n == name);
        if profile.row(of, name).is_some() == excused {
            let what = if excused {
                "has a row, and is excused"
            } else {
                "has no row"
            };
            wrong.push(format!("{of} `{name}` {what}"));
        }
    }
    for (of, name, why) in except {
        if !catalogue.contains(&(*of, (*name).to_owned())) || why.is_empty() {
            wrong.push(format!("{of} `{name}` is excused for nothing"));
        }
    }
    for (of, name, row) in profile.rows() {
        if row.source.is_empty() {
            wrong.push(format!("{of} `{name}` has no source"));
        }
        match &row.lowers {
            Lowers::Box(signature) => {
                if let Some(key) = signature.unread() {
                    wrong.push(format!("{of} `{name}`: `{key}` says what no box has"));
                }
            }
            Lowers::Term(template) | Lowers::Test(template) => {
                if let Some(id) = unnamed_open(profile, template.as_json()) {
                    wrong.push(format!("{of} `{name}`: no open value is `{id}`"));
                }
                if let Err(why) = holds(profile, &row.lowers) {
                    wrong.push(format!("{of} `{name}`: {why}"));
                }
            }
            Lowers::Code(says) | Lowers::Nothing(says) => {
                if says.is_empty() {
                    wrong.push(format!("{of} `{name}` does not say what is made of it"));
                }
            }
        }
    }
    wrong.sort();
    assert!(wrong.is_empty(), "{}:\n{}", profile.name, wrong.join("\n"));
}

/// A module's boxes, each as its name and arguments, without their places.
pub fn boxes_of(module: &str) -> Vec<String> {
    fn plain(of: &Value) -> Value {
        match of {
            Value::Object(members) => members
                .iter()
                .filter(|(name, _)| !["at", "via"].contains(&name.as_str()))
                .map(|(name, v)| (name.clone(), plain(v)))
                .collect(),
            Value::Array(items) => items.iter().map(plain).collect(),
            other => other.clone(),
        }
    }
    let mut all: Vec<String> = each_box(&serde_json::from_str(module).unwrap())
        .into_iter()
        .map(|b| format!("{} {}", b["box"], plain(&b["args"])))
        .collect();
    all.sort();
    all.dedup();
    all
}

/// The boxes of a module that answer alike for the same arguments and are given
/// neither the event, each column by its name, nor a column or an element: one
/// answer would do for every event.
pub fn blind_boxes(module: &str) -> Vec<String> {
    fn told(of: &Value) -> bool {
        match of {
            Value::Object(members) => {
                members.get("row") == Some(&Value::Bool(true))
                    || members.contains_key("field")
                    || members.contains_key("element")
                    || members.values().any(told)
            }
            Value::Array(items) => items.iter().any(told),
            _ => false,
        }
    }
    each_box(&serde_json::from_str(module).unwrap())
        .into_iter()
        .filter(|b| b["same_answer"] == "always" && !told(&b["args"]))
        .map(|b| b.to_string())
        .collect()
}

/// Every box of a module.
fn each_box(of: &Value) -> Vec<&Value> {
    let mut all = Vec::new();
    match of {
        Value::Object(members) => {
            if members.contains_key("box") && members.contains_key("args") {
                all.push(of);
            }
            all.extend(members.values().flat_map(each_box));
        }
        Value::Array(items) => all.extend(items.iter().flat_map(each_box)),
        _ => {}
    }
    all
}

/// Whether a row's expression is a well-formed part of a module, with a column
/// or else a constant for each argument.
fn holds(profile: &Profile, lowers: &Lowers) -> Result<(), String> {
    let (Lowers::Term(template) | Lowers::Test(template)) = lowers else {
        return Ok(());
    };
    let needs = asks(template);
    let count = needs.least + usize::from(needs.rest);
    let constants = ["x", "1m"].map(Term::text);
    let number = Term::constant(opentide_lower::form::Constant::Int(1));
    let ways = [
        Term::field("x", None),
        constants[0].again(),
        constants[1].again(),
        number,
    ];
    let mut last = "an argument it reads is not one of a column, a text and a number".to_owned();
    for way in ways {
        let given: Vec<Given> = (0..count)
            .map(|n| Given {
                term: way.again(),
                test: needs
                    .tests
                    .contains(&n)
                    .then(|| opentide_lower::form::Predicate::present(Term::field("x", None))),
            })
            .collect();
        let Some(filled) = fill(template, &given) else {
            continue;
        };
        match Checked::of(around(profile, lowers, filled)) {
            Ok(_) => return Ok(()),
            Err(problems) => {
                last = problems.first().map_or_else(String::new, |p| {
                    format!("{} {}", p.says, p.name.clone().unwrap_or_default())
                });
            }
        }
    }
    Err(last)
}

/// Every query lowers and none gives up, and so does what is left when a query
/// is cut short, if it parses. What the modules have of boxes and open values is
/// in `tests/snapshots/`, by name.
pub fn corpus(
    profile: &Profile,
    queries: &[(String, String)],
    lower: impl Fn(&str) -> Result<Lowered, Refused>,
) {
    let named: Vec<(&str, &str)> = queries
        .iter()
        .map(|(name, query)| (name.as_str(), query.as_str()))
        .collect();
    corpus_as(profile, "corpus", &named, |_, query| lower(query));
}

/// [`corpus`], whose snapshot has another name, and whose lowering is told the
/// name of the query it reads.
pub fn corpus_as(
    profile: &Profile,
    name: &str,
    queries: &[(&str, &str)],
    lower: impl Fn(&str, &str) -> Result<Lowered, Refused>,
) {
    assert!(!queries.is_empty(), "no queries");
    let mut wrong = Vec::new();
    let mut parts: BTreeMap<String, usize> = BTreeMap::new();
    let (mut boxed, mut open, mut whole) = (0, 0, 0);
    for &(name, query) in queries {
        match lower(name, query) {
            Err(refused) => wrong.push(format!("{name}: {refused}")),
            Ok(Lowered {
                gave_up: Some(why), ..
            }) => wrong.push(format!("{name}: {why}")),
            Ok(Lowered { mended, .. }) if !mended.is_empty() => {
                wrong.push(format!("{name}: a module can't say it: {mended:?}"));
            }
            Ok(Lowered {
                as_drafted: false, ..
            }) => wrong.push(format!("{name}: not as drafted")),
            Ok(lowered) => {
                let mut found = BTreeSet::new();
                unknowns(&value(&lowered.module), &mut found);
                boxed += usize::from(found.iter().any(|f| f.starts_with("box ")));
                open += usize::from(found.iter().any(|f| f.starts_with("open ")));
                whole += usize::from(found.is_empty());
                for one in found {
                    *parts.entry(one).or_default() += 1;
                }
            }
        }
        for cut in cuts(query) {
            if let Ok(Lowered {
                gave_up: Some(why), ..
            }) = lower(name, cut)
            {
                wrong.push(format!("{name}, cut to {} bytes: {why}", cut.len()));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {}:\n{}",
        wrong.len(),
        queries.len(),
        wrong
            .iter()
            .take(40)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    let mut table = format!(
        "{} queries: {whole} with neither, {boxed} with a box, {open} with an open value\n",
        queries.len()
    );
    let mut parts: Vec<(String, usize)> = parts.into_iter().collect();
    parts.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (name, count) in parts {
        writeln!(table, "{count:>6}  {name}").unwrap();
    }
    snapshot(&profile.language, name, &table);
}

/// Eight places to cut a query at, spread over it.
fn cuts(query: &str) -> impl Iterator<Item = &str> {
    (1..=8).filter_map(|n| query.get(..query.floor_char_boundary(query.len() * n / 9)))
}

/// The names of a module's boxes and open values.
fn unknowns(of: &Value, into: &mut BTreeSet<String>) {
    match of {
        Value::Object(members) => {
            if let (Some(Value::String(name)), Some(why)) = (members.get("box"), members.get("why"))
            {
                into.insert(format!("box {name} ({})", why.as_str().unwrap_or_default()));
            }
            if members.contains_key("open")
                && let Some(Value::String(id)) = members.get("id")
            {
                // An open value of a field is counted with the row it is of.
                let row: Vec<&str> = id.splitn(3, ':').take(2).collect();
                into.insert(format!("open {}", row.join(":")));
            }
            for (name, item) in members {
                if name != "const" {
                    unknowns(item, into);
                }
            }
        }
        Value::Array(items) => items.iter().for_each(|item| unknowns(item, into)),
        _ => {}
    }
}

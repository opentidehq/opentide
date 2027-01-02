//! How many searches the theorem of a whole search is of ([`whole`](super::whole)).
//!
//! The proof asks `told_whole` of a search, which is no code. The lowering takes another path
//! wherever most of it fails, and each such path leaves a note here in a test. The conditions that
//! no path shows are asked of the plain tree here: the first stage, what follows a stage whose
//! columns are not said, the order that a stage goes by, and those of `untold_stage`. A search
//! that nothing keeps out is counted as one that the theorem is of. Two things are not seen: an
//! expression that Splunk's type check refuses, and a name with `inf` or `nan` beside a point.
//!
//! Verus: out of scope (rule 1): a test, which counts searches
use std::cell::RefCell;
use std::collections::BTreeMap;

use super::plain::{Asked, Asks, Does, Pipeline, Stage, Tested};
use super::{Context, lower, read};

#[path = "../../../testdata/corpus_files.rs"]
mod corpus_files;

thread_local! {
    static NOTES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// Something of which nothing is proved was lowered.
pub(super) fn note(kind: &str, what: &str) {
    NOTES.with_borrow_mut(|all| all.push(format!("{kind}: {what}")));
}

/// Whether the columns after a stage are said (`laid::lays_out`).
fn lays_out(of: &Does) -> bool {
    matches!(
        of,
        Does::Search(_)
            | Does::Where(_)
            | Does::Regex(_)
            | Does::Head(_)
            | Does::Sort(_)
            | Does::Dedup(_)
            | Does::Unread
            | Does::Eval(_)
            | Does::Columns(_)
            | Does::Fill(_)
            | Does::Rename(_)
            | Does::Rex(_)
            | Does::Makemv(_)
            | Does::Mvexpand(_)
            | Does::Convert(_)
            | Does::Nomv(_)
            | Does::Lookup(_)
            | Does::Bin(_)
            | Does::Top(_)
            | Does::Counts(_)
            | Does::Macro(_)
    )
}

/// Whether a stage shows something and changes no row (`stages::shown_only`).
fn shown_only(name: &str) -> bool {
    matches!(
        name,
        "fieldformat"
            | "highlight"
            | "hilite"
            | "iconify"
            | "localop"
            | "noop"
            | "redistribute"
            | "require"
            | "rtorder"
    )
}

/// Whether a stage is a box of which something is said (`boxed::is_boxed`).
fn is_boxed(of: &Stage) -> bool {
    matches!(of.does, Does::Macro(_))
        || matches!(of.does, Does::Unread)
            && matches!(of.name.as_str(), "transaction" | "timechart")
}

/// What is known of the order after a stage (`laid::order_next`).
fn order_next(before: u8, of: &Stage) -> u8 {
    if is_boxed(of) {
        return 0;
    }
    let turned = u8::from(before >= 2);
    match &of.does {
        Does::Head(_) if of.name != "head" => turned,
        Does::Unread if !shown_only(&of.name) => turned,
        Does::Dedup(dedup) if !dedup.keys.is_empty() => 1,
        Does::Counts(_) if of.name == "stats" => 1,
        Does::Counts(_) if of.name == "chart" => 0,
        Does::Sort(_) => 1,
        Does::Mvexpand(_) => u8::from(before >= 1),
        Does::Convert(_) | Does::Top(_) | Does::Macro(_) => 0,
        _ => before,
    }
}

/// Whether a stage is told of a table of whose order this is known (`laid::runs_at`).
fn runs_at(kind: u8, of: &Stage) -> bool {
    if is_boxed(of) {
        return true;
    }
    match &of.does {
        Does::Head(_) => kind >= 2 || kind == 1 && of.name == "head",
        Does::Unread => kind >= 2 || shown_only(&of.name),
        Does::Dedup(dedup) => kind >= 1 || !dedup.keys.is_empty(),
        Does::Counts(counts) => {
            kind >= 1
                || of.name != "streamstats"
                    && !counts.items.iter().any(|item| {
                        item.asks.as_ref().is_some_and(|asks| {
                            matches!(
                                asks.function.to_ascii_lowercase().as_str(),
                                "first" | "last" | "list"
                            )
                        })
                    })
        }
        _ => true,
    }
}

/// Whether a name as it is listed may be this one: each `*` stands for any text.
fn may_be(listed: &str, name: &str) -> bool {
    let Some((head, rest)) = listed.split_once('*') else {
        return listed == name;
    };
    let Some(after) = name.strip_prefix(head) else {
        return false;
    };
    (after.char_indices().map(|(i, _)| i))
        .chain([after.len()])
        .any(|i| after.get(i..).is_some_and(|tail| may_be(rest, tail)))
}

/// Whether a term is a subsearch, or has one (`asked::no_rows`).
fn has_rows(of: &Asked) -> bool {
    match &of.asks {
        Asks::All(parts) | Asks::Any(parts) => parts.iter().any(has_rows),
        Asks::Not(part) => has_rows(part),
        Asks::Rows(..) => true,
        _ => false,
    }
}

/// What the stages before one have done to the columns.
#[derive(Clone, Copy, Default)]
struct Before {
    /// A `table` or a `fields`.
    columns: bool,
    /// An `eval` of `_time`, which is a column from then on.
    time_written: bool,
}

/// A condition of `staged::told_stage` that the lowering has no path of its own for, where a stage
/// after the first does not meet it. Where the condition is of the columns before the stage, this
/// says so of more stages than the proof does, so the count is never too high for that.
fn untold_stage(of: &Stage, before: Before) -> Option<&'static str> {
    match &of.does {
        Does::Search(Some(search)) => {
            if !search.times.is_empty() {
                return Some("a later `search` with a window");
            }
            search
                .terms
                .as_ref()
                .is_some_and(has_rows)
                .then_some("a later `search` of a subsearch")
        }
        Does::Columns(columns) if of.name == "table" => {
            let names = columns.names.as_deref().unwrap_or_default();
            // The time stands where it is only while it is the event's own (`kept::told_columns`):
            // `table *` keeps it there, and with it `_indextime` where an earlier stage may
            // have closed the columns.
            let all = names.iter().any(|name| name == "*");
            if before.time_written {
                None
            } else if !all && names.iter().any(|name| may_be(name, "_time")) {
                Some("`table` of `_time`")
            } else {
                (all && before.columns).then_some("`table *` after `table` or `fields`")
            }
        }
        Does::Dedup(_) => {
            let plain = of.options.iter().all(|option| {
                !matches!(
                    option.name.as_str(),
                    "keepempty" | "keepevents" | "consecutive"
                ) || matches!(option.value.to_ascii_lowercase().as_str(), "f" | "false")
            });
            (!plain).then_some("`dedup` with an option")
        }
        Does::Mvexpand(Some(name)) => {
            matches!(name.as_str(), "_time" | "_indextime").then_some("`mvexpand` of a time")
        }
        Does::Regex(Some(Tested::Compared(text))) => {
            let (name, pattern) = text.split_once('=')?;
            let name = name.strip_suffix('!').unwrap_or(name);
            (name.trim() != name || pattern.trim() != pattern)
                .then_some("`regex` with spaces around its `=`")
        }
        _ => None,
    }
}

/// What keeps a search out of the theorem; nothing where it is of it.
fn kept_out(search: &str) -> Option<Vec<String>> {
    let tree = opentide_spl::syntax_tree(search)?;
    let of: Pipeline = read::query(&tree, None)?;
    NOTES.take();
    let lowered = lower(search, &Context::default()).ok()?;
    let mut all = NOTES.take();
    // The newest event is first after a `search`, and after a `tstats` its groups by their keys.
    let mut kind = 2;
    match &of.stages[0].does {
        Does::Search(Some(_)) => {}
        Does::Tstats(tstats) => {
            // Of the order of a span's groups nothing is said.
            kind = u8::from(!of.stages[0].options.iter().any(|one| one.name == "span"));
            let terms = tstats.terms.as_ref().and_then(|of| of.terms.as_ref());
            if terms.is_some_and(has_rows) {
                all.push("`tstats` of a subsearch".to_owned());
            }
        }
        Does::Makeresults(false)
            if of.stages[0].name == "makeresults"
                && of.stages[0].options.len() <= 1
                && of.stages[0].options.iter().all(|one| {
                    one.name == "count"
                        && !one.joins
                        && one.value.parse::<u32>().is_ok_and(|n| n <= 1000)
                }) =>
        {
            // One row has one order (`started::made_rows`).
            let many = |one: &str| one.parse::<u32>().is_ok_and(|n| n > 1);
            kind = if of.stages[0].options.iter().any(|one| many(&one.value)) {
                0
            } else {
                2
            };
        }
        Does::Inputlookup(Some(_)) | Does::Macro(_) => kind = 0,
        Does::Unread if is_boxed(&of.stages[0]) => kind = 0,
        _ => all.push(format!("begins with: {}", of.stages[0].name)),
    }
    let between = of.stages.len().saturating_sub(1).max(1);
    for stage in &of.stages[1..between] {
        if !lays_out(&stage.does) {
            all.push(format!("another stage after: {}", stage.name));
        }
    }
    let mut before = Before::default();
    for (i, stage) in of.stages.iter().enumerate().skip(1) {
        if stage.name == "chart" && super::charted::is_order_read(&of, i) {
            all.push("a `chart` whose order is read".to_owned());
        }
        if !is_boxed(stage) && of.stages[..i].iter().any(is_boxed) {
            all.push(format!("after a box: {}", stage.name));
        }
        if !runs_at(kind, stage) {
            all.push(format!("an order that is not known: {}", stage.name));
        }
        if let Some(what) = untold_stage(stage, before) {
            all.push(what.to_owned());
        }
        kind = order_next(kind, stage);
        before.columns |= matches!(stage.does, Does::Columns(_));
        if let Does::Eval(Some(parts)) = &stage.does {
            before.time_written |= parts.iter().any(|part| part.name == "_time");
        }
    }
    for (is, what) in [
        (!lowered.as_drafted, "not as drafted"),
        (!lowered.unread.is_empty(), "a part is not read"),
        (!lowered.large.is_empty(), "a part is too large"),
        (!lowered.guessed.is_empty(), "a type is guessed"),
    ] {
        if is {
            all.push(what.to_owned());
        }
    }
    all.sort();
    all.dedup();
    Some(all)
}

/// Asks that at least `least` of some searches are of the theorem.
fn at_least(least: usize, searches: &[String]) {
    let all: Vec<Vec<String>> = searches.iter().filter_map(|s| kept_out(s)).collect();
    let told = all.iter().filter(|why| why.is_empty()).count();
    let mut why: BTreeMap<&str, usize> = BTreeMap::new();
    for one in all.iter().flatten() {
        *why.entry(one).or_default() += 1;
    }
    let mut why: Vec<(usize, &str)> = why.into_iter().map(|(what, n)| (n, what)).collect();
    why.sort_by(|a, b| b.cmp(a));
    let why: Vec<String> = why
        .iter()
        .map(|(n, what)| format!("{n:>5} {what}"))
        .collect();
    println!("{told} of {} searches", all.len());
    assert!(
        told >= least,
        "the theorem of a whole search is of {told} of {} searches, fewer than {least}. \
         What keeps the others out, and how many:\n{}",
        all.len(),
        why.join("\n"),
    );
}

/// The cases that begin with `tstats` and whose window Splunk refuses.
const REFUSED: [&str; 5] = [
    "tstats: white space behind a snap fails the search",
    "tstats: an offset past 2038 fails the search",
    "tstats: a start after an end of 0 fails the search",
    "tstats: a last start after an end of 0 fails the search",
    "tstats: the ends that count are after one another",
];

#[test]
fn the_measured_cases() {
    let text = include_str!("../../tests/cases/spl.json");
    let cases: Vec<serde_json::Value> = serde_json::from_str(text).expect("a list of cases");
    // Of a run whose window Splunk refuses, something is said where the search begins with
    // `search`, and nothing where it begins with `tstats`.
    let all: Vec<String> = (cases.iter())
        .filter(|case| {
            let refused = case["name"]
                .as_str()
                .is_some_and(|name| REFUSED.contains(&name));
            !refused
        })
        .filter_map(|case| case["query"].as_str().map(str::to_owned))
        .collect();
    at_least(438, &all);
}

#[test]
fn the_corpus() {
    let all: Vec<String> = corpus_files::texts_in(&["corpus/spl"], "spl", 100)
        .into_iter()
        .filter(|(name, _)| name.contains("__valid"))
        // The corpus has a line of its own before the search.
        .map(|(_, text)| match text.split_once('\n') {
            Some((head, rest)) if head.starts_with("``` prod:") => rest.to_owned(),
            _ => text,
        })
        .collect();
    at_least(50, &all);
}

/// Detection rules that are in use, most of which begin with `tstats`. One is of the theorem:
/// each has a macro that nobody gave as a stage, and those that begin with `tstats` have another
/// among its parts.
#[test]
fn the_detection_rules() {
    let all: Vec<String> = corpus_files::texts_in(&["conformance/external/spl"], "spl", 10)
        .into_iter()
        .filter(|(name, _)| !name.contains(".broken"))
        .map(|(_, text)| text)
        .collect();
    let begin = (all.iter())
        .filter(|rule| {
            opentide_spl::syntax_tree(rule)
                .and_then(|tree| read::query(&tree, None))
                .is_some_and(|of| matches!(of.stages[0].does, Does::Tstats(_)))
        })
        .count();
    println!("{begin} of {} rules begin with tstats", all.len());
    assert!(begin > 0, "no rule begins with tstats");
    at_least(1, &all);
}

/// Something is said of a box at the end, and of boxes one after another, and nothing of another
/// stage after one; and nothing of a `streamstats` that reads what it writes.
#[test]
fn what_is_left_out() {
    let told = |search: &str| kept_out(search).is_some_and(|why| why.is_empty());
    for search in [
        "index=main | `m`",
        "index=main | `m` | timechart count",
        "index=main | streamstats current=f sum(n) as s",
    ] {
        assert!(told(search), "{search}");
    }
    for search in [
        "index=main | `m` | stats sum(n) as s by h",
        "`m` | head 1",
        "index=main | streamstats current=f sum(n) as n",
        "index=main | streamstats current=f count as n sum(n) as s",
    ] {
        assert!(!told(search), "{search}");
    }
}

//! A stage that a module can't say, as a box.
//!
//! A query can parse and still ask for what no module holds: a column without a
//! name, or one set twice by one stage. Each language refuses the ways of its
//! own that it knows. This is the net below all of them: only the stage that
//! breaks a rule becomes a box, with its text.
//!
//! The stages after the box keep their own parts, but they were lowered from
//! the columns and the order that the refused stage was going to give, while the
//! box says "any rows": `index=a | stats count as "" by x | head 5` still says
//! the order is `x`. `Lowered::mended` tells a reader of it.
//!
//! Verus: out of scope (rule 1): what comes out of it goes through `crate::seal`
//! as every other draft does

use std::collections::HashSet;

use opentide_mir::{Checked, Kind as Is, Problem};

use crate::form::{Argument, Boxed, Json, Plan, Term, Value as _, Why, copy, under};
use crate::words::BoxRows;

/// How many stages of one query are made a box. One with more is a box as a
/// whole.
const MOST: usize = 32;

/// What the checker says of a value that nests deeper than a module may.
const TOO_DEEP: &str = "this nests too deep, or holds a number that no text writes";

/// What it says of a plan that reads a name and does not give it. A node can
/// break this rule alone and keep it below the node that gives the name.
const NOT_GIVEN: &str = "a plan reads a name that nothing gives it";

#[cfg(test)]
thread_local! {
    /// How often the checker was called, which is what mending costs.
    static CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The draft with a box for each stage that breaks a rule of a module, and what
/// each of them broke. `None` where no such boxes make it well formed.
pub fn mended(draft: &Json, language: &str, query: &str) -> Option<(Json, Vec<String>)> {
    let mut draft = copy(draft);
    let mut broke = Vec::new();
    let mut pulled = 0;
    // The plans that are well formed by themselves, so that the next round
    // does not check them again.
    let mut well = HashSet::new();
    while broke.len() < MOST {
        let Err(problems) = checked(copy(&draft)) else {
            return Some((draft, broke));
        };
        let problem = problems.first()?;
        let inner = innermost(&draft, problem, &mut well)?;
        // What nests too deep may only stand in too many stages. The rows a
        // stage reads as a plan of their own mean the same.
        if problem.says == TOO_DEEP
            && pulled < MOST
            && pull_out(&mut draft, &inner, pulled, &mut well)?
        {
            pulled += 1;
            continue;
        }
        let broken = node_at(&draft, &inner)?;
        let way = way_to(&draft, inner, language)?;
        let made = boxed(node_at(&draft, &way)?, broken, language, query)?;
        *at_way(&mut draft, &way)? = made;
        broke.push(match &problem.name {
            Some(name) => format!("{}: {name}", problem.says),
            None => problem.says.to_owned(),
        });
    }
    None
}

/// Makes the rows that a node reads a plan each, with a name. `false` where it
/// reads none, or they have a name already.
fn pull_out(
    draft: &mut Json,
    node: &[usize],
    pulled: usize,
    well: &mut HashSet<String>,
) -> Option<bool> {
    let &[plans, plan, ..] = node else {
        return None;
    };
    let node = at_way(draft, node)?;
    let Is::Object(members) = &mut node.kind else {
        return None;
    };
    let mut out = Vec::new();
    for (key, of) in members {
        let of: Vec<&mut Json> = match (key.as_str(), &mut of.kind) {
            ("input" | "left" | "right", _) => vec![of],
            ("inputs", Is::List(all)) => all.iter_mut().collect(),
            _ => continue,
        };
        for one in of {
            if !matches!(under(one, "node").map(|n| &n.kind), Some(Is::Str(of)) if of == "ref") {
                let name = format!("deep::{pulled}::{}", out.len());
                let named = Plan::named(&name).json();
                out.push((name, std::mem::replace(one, named)));
            }
        }
    }
    let some = !out.is_empty();
    let Is::Object(all) = &mut at_way(draft, &[plans])?.kind else {
        return None;
    };
    // A new name that the query has taken leaves no plan well formed.
    if all
        .iter()
        .any(|(name, _)| out.iter().any(|(new, _)| new == name))
    {
        well.clear();
    }
    all.splice(plan..plan, out);
    Some(some)
}

/// The way to the stage that a node is of: which of its values each part is.
///
/// The nodes that one stage is made of nest in each other and have one place:
/// this is the outermost of them.
fn way_to(draft: &Json, mut way: Vec<usize>, language: &str) -> Option<Vec<usize>> {
    let mut stage: Option<(usize, (usize, usize))> = None;
    let mut all = vec![draft];
    for &step in &way {
        all.push(below(all.last()?).nth(step)?);
    }
    for (depth, at) in all.iter().enumerate().rev() {
        if under(at, "node").is_none() {
            continue;
        }
        match (under(at, "at").and_then(span), stage) {
            (Some(place), None) if is_open(at, language) => stage = Some((depth, place)),
            (Some(place), Some((_, of))) if of == place => stage = Some((depth, place)),
            (Some(_), Some(_)) => break,
            _ => {}
        }
    }
    way.truncate(stage?.0);
    Some(way)
}

/// The name of the plan that a way leads into.
fn plan_of<'j>(draft: &'j Json, way: &[usize]) -> Option<&'j str> {
    let Is::Object(members) = &draft.kind else {
        return None;
    };
    let (key, plans) = members.get(*way.first()?)?;
    let Is::Object(plans) = &plans.kind else {
        return None;
    };
    (key == "plans").then_some(plans.get(*way.get(1)?)?.0.as_str())
}

/// The way to the innermost node that breaks this rule on its own: the first
/// that does while no node below it does, where a node comes after those below
/// it, in the order of the draft.
///
/// The checker says where a value has the wrong form, but of a rule about what a
/// plan means only which plan.
fn innermost(draft: &Json, problem: &Problem, well: &mut HashSet<String>) -> Option<Vec<usize>> {
    // A node can break this rule in a plan that is well formed, and boxing it
    // changes that plan. Every other rule is broken in no such plan.
    if problem.says == NOT_GIVEN {
        well.clear();
    }
    for (mut way, node) in nodes_below(draft) {
        let name = plan_of(draft, &way);
        if name.is_some_and(|name| well.contains(name)) {
            continue;
        }
        if clear(draft, node, problem) {
            well.extend(name.map(str::to_owned));
        } else if let Some(inner) = search(draft, node, problem) {
            way.extend(inner);
            return Some(way);
        }
    }
    None
}

/// [`innermost`] of a node that is not clear, and the way from it.
///
/// Nodes that each have one node right below them are a chain. The checker is
/// asked of few of them: what is clear has only clear nodes below it, so the
/// clear ones are the end of the chain, and halving finds where it starts.
fn search(draft: &Json, node: &Json, problem: &Problem) -> Option<Vec<usize>> {
    let mut chain = vec![(Vec::new(), node)];
    let mut forks = nodes_below(node);
    while forks.len() == 1 {
        let (way, one) = forks.pop()?;
        chain.push((way, one));
        forks = nodes_below(one);
    }
    let unclear = 1 + chain
        .get(1..)?
        .partition_point(|(_, one)| !clear(draft, one, problem));
    let down_to = |end: usize| -> Vec<usize> {
        chain
            .iter()
            .take(end)
            .flat_map(|(way, _)| way)
            .copied()
            .collect()
    };
    if unclear == chain.len() {
        for (fork, one) in forks {
            if !clear(draft, one, problem)
                && let Some(inner) = search(draft, one, problem)
            {
                return Some([down_to(unclear), fork, inner].concat());
            }
        }
    }
    let lowest = chain
        .get(..unclear)?
        .iter()
        .rposition(|(_, one)| breaks(draft, one, problem))?;
    Some(down_to(lowest + 1))
}

/// The nodes right below a value, each with the way to it.
fn nodes_below(of: &Json) -> Vec<(Vec<usize>, &Json)> {
    fn gather<'j>(of: &'j Json, way: &mut Vec<usize>, into: &mut Vec<(Vec<usize>, &'j Json)>) {
        for (step, one) in below(of).enumerate() {
            way.push(step);
            if under(one, "node").is_some() {
                into.push((way.clone(), one));
            } else {
                gather(one, way, into);
            }
            way.pop();
        }
    }
    let mut all = Vec::new();
    gather(of, &mut Vec::new(), &mut all);
    all
}

/// Whether no node here or below can break the rule, so that none needs a look.
///
/// A well-formed node has well-formed nodes below it, but for two things. One
/// may read a name that a node above gives it. And a constant or a rename can
/// have a key `node` of its own: that reads as a node, and is none that the
/// checker reads with its plan.
fn clear(draft: &Json, node: &Json, problem: &Problem) -> bool {
    problem.says != NOT_GIVEN && !has_own_node(node) && checked(alone(draft, node)).is_ok()
}

/// Whether a constant or a rename in a value has a key `node`.
fn has_own_node(of: &Json) -> bool {
    fn has_node(of: &Json) -> bool {
        under(of, "node").is_some() || below(of).any(has_node)
    }
    match &of.kind {
        Is::Object(members) => members.iter().any(|(key, one)| {
            if key == "const" || key == "names" {
                has_node(one)
            } else {
                has_own_node(one)
            }
        }),
        _ => below(of).any(has_own_node),
    }
}

/// The draft with one node as its whole query and no alert level. The other
/// plans are sources with their names, for this one may read them.
fn alone(draft: &Json, node: &Json) -> Json {
    let Is::Object(members) = &draft.kind else {
        return copy(draft);
    };
    let members = members.iter().map(|(key, of)| {
        let of = match (key.as_str(), &of.kind) {
            ("plans", Is::Object(plans)) => Json {
                at: of.at,
                kind: Is::Object(
                    plans
                        .iter()
                        .map(|(name, _)| {
                            let plan = if name == "main" {
                                copy(node)
                            } else {
                                Plan::source(std::slice::from_ref(name)).json()
                            };
                            (name.clone(), plan)
                        })
                        .collect(),
                ),
            },
            ("alert", _) => Json {
                at: of.at,
                kind: Is::Null,
            },
            _ => copy(of),
        };
        (key.clone(), of)
    });
    Json {
        at: draft.at,
        kind: Is::Object(members.collect()),
    }
}

/// Whether the first thing wrong with a node on its own is this.
fn breaks(draft: &Json, node: &Json, problem: &Problem) -> bool {
    checked(alone(draft, node)).is_err_and(|all| {
        all.iter()
            .any(|one| one.says == problem.says && one.name == problem.name)
    })
}

/// [`Checked::of`], counted for the tests.
fn checked(draft: Json) -> Result<Checked, Vec<Problem>> {
    #[cfg(test)]
    CHECKS.set(CHECKS.get() + 1);
    Checked::of(draft)
}

fn node_at<'j>(draft: &'j Json, way: &[usize]) -> Option<&'j Json> {
    way.iter().try_fold(draft, |at, &step| below(at).nth(step))
}

fn at_way<'j>(draft: &'j mut Json, way: &[usize]) -> Option<&'j mut Json> {
    way.iter().try_fold(draft, |at, &step| match &mut at.kind {
        Is::List(all) => all.get_mut(step),
        Is::Object(members) => members.get_mut(step).map(|(_, one)| one),
        _ => None,
    })
}

/// Whether this is a node that can become a box of `boxed`: not one already. A
/// box that a lowering wrote can, for what it is given may break a rule: a
/// column without a name.
fn is_open(of: &Json, language: &str) -> bool {
    under(of, "node").is_some()
        && !matches!(under(of, "box").map(|of| &of.kind), Some(Is::Str(name)) if name == language)
}

fn below(of: &Json) -> Box<dyn Iterator<Item = &Json> + '_> {
    match &of.kind {
        Is::List(all) => Box::new(all.iter()),
        Is::Object(members) => Box::new(members.iter().map(|(_, one)| one)),
        _ => Box::new(std::iter::empty()),
    }
}

/// A stage as a box over the rows it reads, with the text at its place, and
/// that of the query: a name in the stage may stand for something that another
/// part defines, a `let` say, and only the query's text says what.
///
/// A node below it that holds what is broken has no place of its own, so it is
/// a part of the stage, and what that node reads is read by the box.
fn boxed(stage: &Json, broken: &Json, language: &str, query: &str) -> Option<Json> {
    let written = under(stage, "at").map(copy)?;
    let place = span(&written)?;
    let mut inputs = Vec::new();
    reads(stage, place, broken, &mut inputs);
    let of = Boxed::new(
        language,
        Why::Unsupported,
        vec![
            Argument::Of(Term::text(query.get(place.0..place.1)?)),
            Argument::Named("query".to_owned(), Term::text(query)),
        ],
    );
    let inputs = inputs.into_iter().map(Plan::drafted).collect();
    let mut made = Plan::boxed(of, inputs, BoxRows::Any).with("at", written);
    if let Some(via) = under(stage, "via") {
        made = made.with("via", copy(via));
    }
    Some(made.json())
}

/// Whether a value is this one, or holds it.
fn holds(of: &Json, this: &Json) -> bool {
    std::ptr::eq(of, this) || below(of).any(|one| holds(one, this))
}

fn span(place: &Json) -> Option<(usize, usize)> {
    let Is::List(ends) = &place.kind else {
        return None;
    };
    let end = |of: &Json| match of.kind {
        Is::Int(n) => usize::try_from(n).ok(),
        _ => None,
    };
    Some((end(ends.first()?)?, end(ends.get(1)?)?))
}

/// What a stage reads: the plans below its nodes that are not at its place. The
/// plan that it runs for each row is a part of it and stays in its text, for it
/// may read names that only this stage gives.
fn reads(node: &Json, place: (usize, usize), broken: &Json, into: &mut Vec<Json>) {
    let Is::Object(members) = &node.kind else {
        return;
    };
    for (key, of) in members {
        let of: Vec<&Json> = match (key.as_str(), &of.kind) {
            ("input" | "left" | "right", _) => vec![of],
            ("inputs", Is::List(all)) => all.iter().collect(),
            ("steps", Is::List(all)) => all.iter().filter_map(|s| under(s, "input")).collect(),
            _ => continue,
        };
        for one in of {
            if under(one, "at").and_then(span) == Some(place) || holds(one, broken) {
                reads(one, place, broken, into);
            } else {
                into.push(copy(one));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use opentide_mir::{Json, Problem};

    use super::{CHECKS, NOT_GIVEN, checked, has_own_node, innermost, pull_out, under};
    use crate::form::copy;
    use crate::language::{self, Given};

    fn json(text: &str) -> Json {
        opentide_mir::read_text(text).unwrap()
    }

    /// A source with a name, which tells the nodes apart.
    fn source(name: &str) -> String {
        format!(r#"{{"node":"source","name":"{name}"}}"#)
    }

    /// A `map` over a node that sets these columns, each to a term.
    fn map(input: &str, set: &str) -> String {
        format!(r#"{{"node":"map","input":{input},"set":[{set}]}}"#)
    }

    const GOOD: &str = r#"["a",{"const":1}]"#;
    const SET_TWICE: &str = r#"["a",{"const":1}],["a",{"const":2}]"#;
    const UNNAMED: &str = r#"["",{"const":1}]"#;

    /// A chain of `map`s over a source, the first of them the lowest.
    fn chain(sets: &[&str]) -> String {
        sets.iter().fold(source("s"), |input, set| map(&input, set))
    }

    fn draft(main: &str) -> Json {
        json(&format!(
            r#"{{"mir":"1.0","language":"kql","profile":"sentinel","plans":{{"main":{main}}},"alert":null}}"#
        ))
    }

    fn first_problem(draft: &Json) -> Problem {
        checked(copy(draft)).err().unwrap().remove(0)
    }

    /// The way from the query's plan to the node found for the first thing
    /// wrong with the draft.
    fn found(main: &str) -> Vec<usize> {
        let draft = draft(main);
        let problem = first_problem(&draft);
        let way = innermost(&draft, &problem, &mut HashSet::new()).unwrap();
        // `plans` is the fourth member of the draft, and `main` its only plan.
        way.strip_prefix(&[3, 0]).unwrap().to_vec()
    }

    #[test]
    fn a_chain_broken_at_its_lowest_node() {
        let main = chain(&[SET_TWICE, GOOD, GOOD, GOOD, GOOD]);
        assert_eq!(found(&main), [1, 1, 1, 1]);
    }

    #[test]
    fn a_chain_broken_in_its_middle() {
        let main = chain(&[GOOD, GOOD, SET_TWICE, GOOD, GOOD, GOOD]);
        assert_eq!(found(&main), [1, 1, 1]);
    }

    #[test]
    fn a_chain_broken_at_its_top() {
        let main = chain(&[GOOD, GOOD, GOOD, GOOD, SET_TWICE]);
        assert_eq!(found(&main), [0; 0]);
    }

    #[test]
    fn a_node_below_one_that_breaks_the_same_rule_comes_first() {
        let main = chain(&[GOOD, SET_TWICE, GOOD, SET_TWICE]);
        assert_eq!(found(&main), [1, 1]);
    }

    #[test]
    fn a_node_below_that_breaks_another_rule_is_passed_over() {
        // What has no name is found before what is set twice, so it is the
        // problem of the draft.
        let main = chain(&[SET_TWICE, GOOD, UNNAMED, GOOD]);
        assert_eq!(found(&main), [1]);
    }

    #[test]
    fn the_first_of_two_broken_inputs() {
        let inputs = [source("t"), chain(&[GOOD, SET_TWICE]), chain(&[SET_TWICE])].join(",");
        let union = format!(r#"{{"node":"union","inputs":[{inputs}]}}"#);
        // The `union` is the input of the `map`, and its inputs are a list.
        assert_eq!(found(&map(&union, GOOD)), [1, 1, 1]);
    }

    #[test]
    fn a_break_in_the_right_side_of_a_join() {
        let join = format!(
            r#"{{"node":"join","left":{},"right":{},"kind":"inner","on":[]}}"#,
            chain(&[GOOD]),
            chain(&[GOOD, SET_TWICE, GOOD])
        );
        assert_eq!(found(&map(&join, GOOD)), [1, 2, 1]);
    }

    #[test]
    fn a_fork_that_breaks_the_rule_above_clear_inputs() {
        let union = format!(
            r#"{{"node":"union","inputs":[{},{}]}}"#,
            source("s"),
            source("t")
        );
        assert_eq!(found(&map(&union, SET_TWICE)), [0; 0]);
    }

    #[test]
    fn a_name_is_looked_for_below_a_node_that_gives_it() {
        let reads = map(&source("s"), r#"["a",{"param":"x"}]"#);
        let gives = format!(
            r#"{{"node":"apply","input":{},"params":[["x",{{"const":1}}]],"plan":{reads},"kind":"inner"}}"#,
            source("t")
        );
        let union = format!(r#"{{"node":"union","inputs":[{gives},{reads}]}}"#);
        assert_eq!(first_problem(&draft(&union)).says, NOT_GIVEN);
        // The `apply` is well formed, and its plan is not by itself.
        assert_eq!(found(&union), [1, 0, 3]);
    }

    #[test]
    fn a_key_of_a_constant_or_a_rename_is_its_own() {
        for of in [
            r#"{"set":[["a",{"const":{"node":1}}]]}"#,
            r#"{"set":[["a",{"const":[{"b":{"node":1}}]}]]}"#,
            r#"{"names":{"node":"b"}}"#,
        ] {
            assert!(has_own_node(&json(of)), "{of}");
        }
        let plain = map(&source("s"), r#"["node",{"const":"node"}]"#);
        assert!(!has_own_node(&json(&plain)));
    }

    #[test]
    fn a_taken_name_for_pulled_rows_leaves_no_plan_well_formed() {
        for (taken, left) in [("deep::0::0", 0), ("other", 1)] {
            let text = format!(
                r#"{{"plans":{{"{taken}":{},"main":{}}}}}"#,
                source("s"),
                map(&source("t"), GOOD)
            );
            let mut draft = json(&text);
            let mut well = HashSet::from([taken.to_owned()]);
            assert_eq!(pull_out(&mut draft, &[0, 1], 0, &mut well), Some(true));
            assert_eq!(well.len(), left, "{taken}");
            let plans = under(&draft, "plans").unwrap();
            assert!(under(plans, "deep::0::0").is_some());
        }
    }

    /// How often the checker is called to lower a query, and what is mended.
    fn cost(language: &'static str, query: String) -> (usize, usize) {
        std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn(move || {
                CHECKS.set(0);
                let lowered = language::lower(language, &query, &Given::default()).unwrap();
                assert!(!lowered.as_drafted && lowered.gave_up.is_none());
                (CHECKS.get(), lowered.mended.len())
            })
            .unwrap()
            .join()
            .unwrap()
    }

    #[test]
    fn rows_pulled_out_of_a_deep_query_cost_a_few_checks_a_stage() {
        let deep = r#"let k = unixtime_nanoseconds_todatetime((parsejson(D) has t(""))); s"#;
        for stages in [17, 34] {
            let query = deep.to_owned() + &r#" | parse k with "" a"#.repeat(stages);
            let (checks, mended) = cost("kql", query);
            assert_eq!(mended, 0);
            assert!(checks <= 10 * stages, "{checks} checks, {stages} stages");
        }
    }

    #[test]
    fn broken_stages_after_many_cost_a_few_checks_a_stage() {
        for (good, bad) in [(100, 10), (200, 20)] {
            let mut query = "index=a".to_owned();
            for i in 0..good {
                query += &format!(r#" | eval c{i}=if(x{i}=1,"a","b")"#);
            }
            query += &r#" | eval ""=1"#.repeat(bad);
            let (checks, mended) = cost("spl", query);
            assert_eq!(mended, bad);
            assert!(
                checks <= 2 * (good + bad),
                "{checks} checks, {good} and {bad}"
            );
        }
    }
}

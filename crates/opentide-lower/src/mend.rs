//! A stage that a module can't say, as a box.
//!
//! A query can parse and still ask for what no module holds: a column without a
//! name, or one set twice by one stage. Each language refuses the ways of its
//! own that it knows. This is the net below all of them: only the stage that
//! breaks a rule becomes a box, with its text, and the rest of the query keeps
//! its meaning.
//!
//! Verus: out of scope (rule 1): what comes out of it goes through `crate::seal`
//! as every other draft does

use opentide_mir::{Checked, Kind as Is, Problem};

use crate::form::{Argument, Boxed, Json, Plan, Term, Value as _, Why, copy, under};
use crate::words::BoxRows;

/// How many stages of one query are made a box. One with more is a box as a
/// whole.
const MOST: usize = 32;

/// The draft with a box for each stage that breaks a rule of a module, and what
/// each of them broke. `None` where no such boxes make it well formed.
pub fn mended(draft: &Json, language: &str, query: &str) -> Option<(Json, Vec<String>)> {
    let mut draft = copy(draft);
    let mut broke = Vec::new();
    while broke.len() < MOST {
        let Err(problems) = Checked::of(copy(&draft)) else {
            return Some((draft, broke));
        };
        let problem = problems.first()?;
        let way = way_to(&draft, problem)?;
        box_it(at_way(&mut draft, &way)?, language, query)?;
        broke.push(match &problem.name {
            Some(name) => format!("{}: {name}", problem.says),
            None => problem.says.to_owned(),
        });
    }
    None
}

/// The way to the stage that breaks a rule: which of its values each part is.
///
/// The checker says where a value has the wrong form, but of a rule about what a
/// plan means only which plan. So this looks for the innermost node that breaks
/// the same rule on its own, then goes out to the outermost node of its stage:
/// the nodes that one stage is made of nest in each other and have one place.
fn way_to(draft: &Json, problem: &Problem) -> Option<Vec<usize>> {
    let mut way = innermost(draft, draft, problem)?;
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
            (Some(place), None) if is_open(at) => stage = Some((depth, place)),
            (Some(place), Some((_, of))) if of == place => stage = Some((depth, place)),
            (Some(_), Some(_)) => break,
            _ => {}
        }
    }
    way.truncate(stage?.0);
    Some(way)
}

/// The way to the innermost node that, as the only plan with no name of its
/// own, breaks this rule.
fn innermost(draft: &Json, of: &Json, problem: &Problem) -> Option<Vec<usize>> {
    for (step, one) in below(of).enumerate() {
        if let Some(mut way) = innermost(draft, one, problem) {
            way.insert(0, step);
            return Some(way);
        }
    }
    (is_open(of) && breaks(draft, of, problem)).then(Vec::new)
}

fn breaks(draft: &Json, node: &Json, problem: &Problem) -> bool {
    let mut alone = copy(draft);
    if let Is::Object(members) = &mut alone.kind {
        for (key, of) in members {
            match (key.as_str(), &mut of.kind) {
                ("plans", Is::Object(plans)) => {
                    // The others keep their names, for this one may read them.
                    for (name, of) in plans {
                        *of = if name == "main" {
                            copy(node)
                        } else {
                            Plan::source(std::slice::from_ref(name)).json()
                        };
                    }
                }
                ("alert", kind) => *kind = Is::Null,
                _ => {}
            }
        }
    }
    Checked::of(alone).is_err_and(|all| {
        all.iter()
            .any(|one| one.says == problem.says && one.name == problem.name)
    })
}

fn at_way<'j>(draft: &'j mut Json, way: &[usize]) -> Option<&'j mut Json> {
    way.iter().try_fold(draft, |at, &step| match &mut at.kind {
        Is::List(all) => all.get_mut(step),
        Is::Object(members) => members.get_mut(step).map(|(_, one)| one),
        _ => None,
    })
}

/// Whether this is a node that can become a box: not one already.
fn is_open(of: &Json) -> bool {
    under(of, "node").is_some_and(|node| !matches!(&node.kind, Is::Str(name) if name == "box"))
}

fn below(of: &Json) -> Box<dyn Iterator<Item = &Json> + '_> {
    match &of.kind {
        Is::List(all) => Box::new(all.iter()),
        Is::Object(members) => Box::new(members.iter().map(|(_, one)| one)),
        _ => Box::new(std::iter::empty()),
    }
}

/// Makes a stage a box over the rows it reads, with the text at its place.
fn box_it(stage: &mut Json, language: &str, query: &str) -> Option<()> {
    let written = under(stage, "at").map(copy)?;
    let place = span(&written)?;
    let mut inputs = Vec::new();
    reads(stage, place, &mut inputs);
    let of = Boxed::new(
        language,
        Why::Unsupported,
        vec![Argument::Of(Term::text(query.get(place.0..place.1)?))],
    );
    let inputs = inputs.into_iter().map(Plan::drafted).collect();
    let mut made = Plan::boxed(of, inputs, BoxRows::Any).with("at", written);
    if let Some(via) = under(stage, "via") {
        made = made.with("via", copy(via));
    }
    *stage = made.json();
    Some(())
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
fn reads(node: &Json, place: (usize, usize), into: &mut Vec<Json>) {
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
            if under(one, "at").and_then(span) == Some(place) {
                reads(one, place, into);
            } else {
                into.push(copy(one));
            }
        }
    }
}

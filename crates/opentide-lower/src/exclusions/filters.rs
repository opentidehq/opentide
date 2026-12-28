//! The exclusions that deploy writes beside a rule's query, not in it.
//!
//! An Elastic rule that takes `filters`, every type but `esql`, has one more filter,
//! which Elasticsearch puts beside the query, and beside each event query of an EQL
//! sequence. So [`filtered`] puts them on each `source` of the query's module: below a
//! sequence, and below the step of an event that must be missing. It reads the clauses
//! that deploy sends (`opentide_workspace::exclusions`), and no other: `term` and
//! `wildcard` of one value, and a `bool` of them.
//!
//! A Sysdig rule has one more Falco exception for each, which Falco writes after the
//! condition: [`excepted`].
//!
//! Verus: out of scope (rule 3): a format, held to the goldens of the exclusions spec

use opentide_core::json::Json as Filter;
use opentide_mir::{Checked, Kind as Is};

use super::{Entry, find, is_data, is_text};
use crate::falco;
use crate::form::{From, Json, Plan, Predicate, Value as _};
use crate::form::{copy, list, object, text};
use crate::index::{any_of, negated};
use crate::session::Lowered;

mod clauses;
#[cfg(verus_keep_ghost)]
pub mod meaning;

use clauses::Clauses;

/// The module `lowered` of an Elastic rule's query with its exclusions: each entry, and
/// the clause that deploy sends for it. `indices` are the rule's.
///
/// # Errors
///
/// When a clause is none that deploy writes, or the module does not check: a bug,
/// never the query's.
pub fn filtered(
    lowered: Lowered,
    entries: &[(Entry, Filter)],
    indices: &[&str],
) -> Result<Lowered, String> {
    if entries.is_empty() {
        return Ok(lowered);
    }
    let mut draft = copy(lowered.module.json());
    let read = Clauses {
        lucene: find(&draft, "language").is_some_and(|name| is_text(name, "lucene")),
        ecs: !indices.is_empty() && opentide_ecs::indices_are_ecs(indices),
    };
    let tests: Option<Vec<Predicate>> = entries
        .iter()
        .map(|(_, clause)| read.clause(clause, 16))
        .collect();
    let tests = tests.ok_or("an exclusion's filter is not one that deploy writes")?;
    let names: Vec<&Entry> = entries.iter().map(|(entry, _)| entry).collect();
    let excluded = Excluded::of(&names, tests);
    over_sources(&mut draft, &|source| excluded.over(source));
    let module = Checked::of(draft).map_err(|problems| super::unchecked(&problems))?;
    Ok(Lowered {
        module,
        as_drafted: false,
        ..lowered
    })
}

/// The module `lowered` of a Falco condition with the exclusions of its rule: each
/// entry, and the exception that deploy sends for it. `definitions` are the rule's.
///
/// # Errors
///
/// When the module does not check: a bug, never the query's.
pub fn excepted(
    lowered: Lowered,
    entries: &[(Entry, falco::Exception)],
    definitions: &falco::Definitions,
) -> Result<Lowered, String> {
    let exceptions: Vec<&falco::Exception> = entries.iter().map(|(_, one)| one).collect();
    let mut names = Vec::new();
    let mut tests = Vec::new();
    let made = falco::excepted(&exceptions, definitions)?;
    for ((entry, _), test) in entries.iter().zip(made) {
        // One without values excludes nothing.
        if let Some(test) = test {
            let mut test = copy(test.draft());
            unplace(&mut test);
            names.push(entry);
            tests.push(Predicate::from_json(test));
        }
    }
    if tests.is_empty() {
        return Ok(lowered);
    }
    let excluded = Excluded::of(&names, tests);
    let mut draft = copy(lowered.module.json());
    let main = member(&mut draft, "plans").and_then(|plans| member(plans, "main"));
    let main = main.ok_or("the module has no plan")?;
    *main = excluded.over(copy(main));
    let module = Checked::of(draft).map_err(|problems| super::unchecked(&problems))?;
    Ok(Lowered {
        module,
        as_drafted: false,
        ..lowered
    })
}

/// The filter of some exclusions.
struct Excluded {
    /// What an event that stays meets.
    meets: Predicate,
    /// What names all of them.
    names: Json,
}

impl Excluded {
    /// Of the entries, each with the test of the events it takes away.
    fn of(entries: &[&Entry], tests: Vec<Predicate>) -> Self {
        let each = entries.iter().zip(tests);
        let tests = each.map(|(entry, test)| test.with("via", via(&[entry])));
        Self {
            meets: negated(any_of(tests.collect())),
            names: via(entries),
        }
    }

    /// The rows of a plan without what they take away.
    fn over(&self, plan: Json) -> Json {
        Plan::from_json(plan)
            .filter(self.meets.again())
            .from(From::Rule)
            .with("via", copy(&self.names))
            .json()
    }
}

/// Takes the places of a part away, and what it was expanded from.
fn unplace(part: &mut Json) {
    match &mut part.kind {
        Is::List(all) => all.iter_mut().for_each(unplace),
        Is::Object(members) => {
            members.retain(|(name, _)| !matches!(name.as_str(), "at" | "via"));
            members
                .iter_mut()
                .filter(|(name, _)| !is_data(name))
                .for_each(|(_, one)| unplace(one));
        }
        _ => {}
    }
}

fn member<'j>(of: &'j mut Json, key: &str) -> Option<&'j mut Json> {
    let Is::Object(members) = &mut of.kind else {
        return None;
    };
    members
        .iter_mut()
        .find_map(|(name, one)| (name == key).then_some(one))
}

/// What names exclusions on a part of a module.
fn via(entries: &[&Entry]) -> Json {
    let step = |entry: &&Entry| {
        let name = text(&format!("exclusion::{}", entry.name));
        object(vec![("name", name), ("definition", text(&entry.home))])
    };
    list(entries.iter().map(step).collect())
}

/// Puts `over` around every source of a module.
fn over_sources(part: &mut Json, over: &impl Fn(Json) -> Json) {
    if find(part, "node").is_some_and(|node| is_text(node, "source")) {
        *part = over(copy(part));
        return;
    }
    match &mut part.kind {
        Is::List(all) => all.iter_mut().for_each(|one| over_sources(one, over)),
        Is::Object(members) => members
            .iter_mut()
            .filter(|(name, _)| !is_data(name))
            .for_each(|(_, one)| over_sources(one, over)),
        _ => {}
    }
}

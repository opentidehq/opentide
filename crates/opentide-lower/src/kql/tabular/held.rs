//! What a query sets in a column whose list a later stage makes rows of. A term
//! that reads a column gives a list of one as its element, so there the stage
//! reads the column as it stands ([`crate::form::Term::held`]). A query with no
//! such stage is lowered as it was.
//!
//! Verus: pending #5243

use std::collections::BTreeSet;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::kql::kept::{asks_list, is_element_term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each as each_written, lemma_usual, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_get_named, lemma_known};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

use crate::form::{Json, Op, Plan, Predicate, Term, boolean, copy, int, list, object, text, under};
use crate::kql::convert::as_text;
use crate::kql::copies::{Copies, Wanted, element_names};
use crate::kql::tree::{Does, Expand};
use crate::kql::types::{Table, Type};
use crate::words::Truth;
use opentide_mir::Kind as Is;

/// How many nodes a plan has on the way down to its source, and what that source is: by
/// them [`held`] tells what a stage has added to the plan that it was given. Asked only where
/// a later stage makes rows of a list.
// unproved(no-promise): only says where a walk may stop
#[verus_verify(external_body)]
pub(super) fn root(plan: &Plan, wanted: &Wanted) -> (usize, String) {
    if wanted.is_none() {
        return (0, String::new());
    }
    let (mut at, mut depth) = (plan.draft(), 1);
    while let Some(next) = under(at, "input").or_else(|| under(at, "left")) {
        at = next;
        depth += 1;
    }
    let parts = ["node", "name", "plan"].map(|key| under(at, key).and_then(as_text));
    (depth, parts.map(Option::unwrap_or_default).join(" "))
}

/// How many nodes stand above the plan whose [`root`] was `had`; all of them where the stage
/// put that plan under a name or gave it up.
// unproved(no-promise): only says where a walk may stop
#[verus_verify(external_body)]
fn added(plan: &Plan, had: &(usize, String), wanted: &Wanted) -> usize {
    let (depth, source) = root(plan, wanted);
    if source == had.1 {
        depth.checked_sub(had.0).unwrap_or(usize::MAX)
    } else {
        usize::MAX
    }
}

/// A table after a stage: as it was, where no later stage makes rows of a list.
/// The stage was given the plan whose [`root`] is `had`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        wanted is None ==> r == table,
)]
pub(super) fn where_wanted(
    table: Table,
    stage: &Does,
    wanted: &Wanted,
    had: &(usize, String),
) -> Table {
    match wanted {
        Some(names) => {
            let new = added(&table.plan, had, wanted);
            let mut table = held(table, names, new);
            if let Does::Expand(of) | Does::Apply(of, ..) = stage {
                elements_stand(&mut table, of);
            }
            table
        }
        None => table,
    }
}

/// An element that a later stage makes rows of stands in its column as it is, a list of one as
/// a list: it is read of that column, also one of a table that a `join` brings. Of any other
/// element a list of one is its element.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn elements_stand(table: &mut Table, of: &Expand) {
    for name in element_names(of) {
        let later = of.later.iter().any(|later| later == name);
        if later && table.find(name).is_some() && table.copies.source(name) == name {
            table.copies.says(name, true);
        }
    }
}

/// The table with each wanted column that may hold a list read as it stands,
/// wherever the stage's part of the plan sets it: the walk stops at the plan that
/// the stage was given, so a query's work grows in step with its stages.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn held(mut table: Table, wanted: &BTreeSet<String>, new: usize) -> Table {
    // A wanted name that is no column here may be one of a table of a `join`.
    let names: BTreeSet<String> = wanted
        .iter()
        .filter(|name| matches!(table.find(name), None | Some(Type::Dyn | Type::Unknown)))
        .cloned()
        .collect();
    if names.is_empty() {
        return table;
    }
    let mut made = BTreeSet::new();
    let none = Plan::from_json(boolean(false));
    let mut plan = std::mem::replace(&mut table.plan, none).into_draft();
    hold(&mut plan, new, &names, &mut made);
    table.plan = Plan::from_json(plan);
    // A column that is a copy of another stays one while that other is there:
    // what reads it reads the other, which is wanted too and so stands as it
    // is. A copy of a column that went stands as it is on its own.
    made.retain(|name| table.find(name).is_some());
    for name in &made {
        let source = table.copies.source(name).to_owned();
        if table.find(&source).is_some() {
            table.copies.says(&source, true);
            // And for itself, should the other go.
            table.copies.says(name, true);
        } else {
            table.copies.forget(name);
            table.copies.says(name, true);
        }
    }
    table
}

/// Every place of a plan that sets one of these columns, and the names of those
/// that are read otherwise now: in the `new` nodes at its top, and in all that they have
/// beside the plan that they stand on.
// unproved(pending #5243): the walk of a plan, which only `held` calls
#[verus_verify(external_body)]
fn hold(plan: &mut Json, new: usize, names: &BTreeSet<String>, made: &mut BTreeSet<String>) {
    match &mut plan.kind {
        Is::List(all) => all
            .iter_mut()
            .for_each(|one| hold(one, usize::MAX, names, made)),
        Is::Object(members) if new > 0 => {
            let mut values = Vec::new();
            for (key, value) in members.iter_mut() {
                match (key.as_str(), &mut value.kind) {
                    ("set", Is::List(pairs)) => hold_pairs(pairs, names, made),
                    ("aggs", Is::List(aggs)) => {
                        values.extend(aggs.iter_mut().filter_map(|of| hold_agg(of, names, made)));
                    }
                    _ => {}
                }
                let below = matches!(key.as_str(), "input" | "left");
                let new = if below {
                    new.saturating_sub(1)
                } else {
                    usize::MAX
                };
                hold(value, new, names, made);
            }
            if !values.is_empty() {
                take_out(plan, values);
            }
        }
        _ => {}
    }
}

// unproved(pending #5243): the walk of a plan, which only `held` calls
#[verus_verify(external_body)]
fn hold_pairs(pairs: &mut [Json], names: &BTreeSet<String>, made: &mut BTreeSet<String>) {
    for pair in pairs {
        let Is::List(pair) = &mut pair.kind else {
            continue;
        };
        let [name, term] = pair.as_mut_slice() else {
            continue;
        };
        let Some(name) = as_text(name) else {
            continue;
        };
        if names.contains(name) && !as_held(term).is_empty() {
            made.insert(name.to_owned());
        }
    }
}

/// An aggregate of these names that gives a value it reads. `first` and `any`
/// give a list of one as its element, so they are given a list of two with the
/// value second, and the name of the column is given back for [`take_out`].
/// `list` and `set` read the value as it stands.
// unproved(pending #5243): the walk of a plan, which only `held` calls
#[verus_verify(external_body)]
fn hold_agg(
    agg: &mut Json,
    names: &BTreeSet<String>,
    made: &mut BTreeSet<String>,
) -> Option<String> {
    let name = under(agg, "name").and_then(as_text)?.to_owned();
    if !names.contains(&name) {
        return None;
    }
    let word = under(agg, "agg").and_then(as_text)?.to_owned();
    let Is::Object(members) = &mut agg.kind else {
        return None;
    };
    let of = &mut members.iter_mut().find(|(key, _)| key == "of")?.1;
    match word.as_str() {
        "list" | "set" => {
            if !as_held(of).is_empty() {
                made.insert(name);
            }
            None
        }
        "first" | "any" if !is_two(of) => {
            as_held(of);
            let value = std::mem::replace(of, boolean(false));
            *of = two(value, word == "any");
            made.insert(name.clone());
            Some(name)
        }
        _ => None,
    }
}

/// The list of two that [`hold_agg`] gives `first` and `any`. `any` passes over
/// a value that is missing, so there the list is missing too.
// unproved(no-decision): it builds one term
#[verus_verify(external_body)]
fn two(value: Json, only_present: bool) -> Json {
    // An empty list is a value.
    let there = only_present.then(|| {
        object(vec![
            ("present", copy(&value)),
            ("empty_list", boolean(true)),
        ])
    });
    let one = object(vec![("const", int(1))]);
    let made = object(vec![
        ("call", text("list")),
        ("args", list(vec![one, value])),
    ]);
    match there {
        Some(there) => object(vec![("choose", list(vec![list(vec![there, made])]))]),
        None => made,
    }
}

/// Whether a term is what [`two`] made, so that no list is put in a list twice.
// unproved(pending #5243): the walk of a plan, which only `held` calls
#[verus_verify(external_body)]
fn is_two(of: &Json) -> bool {
    if let Some(Is::List(cases)) = under(of, "choose").map(|cases| &cases.kind) {
        let then = cases.first().and_then(|case| match &case.kind {
            Is::List(case) => case.last(),
            _ => None,
        });
        return then.is_some_and(is_two);
    }
    let is_list = under(of, "call").and_then(as_text) == Some("list");
    let first = under(of, "args").and_then(|args| match &args.kind {
        Is::List(args) => args.first(),
        _ => None,
    });
    is_list
        && first
            .and_then(|one| under(one, "const"))
            .is_some_and(|one| matches!(one.kind, Is::Int(1)))
}

/// A `map` over the node that takes each value out of its list of two.
// unproved(no-decision): it builds one node
#[verus_verify(external_body)]
fn take_out(node: &mut Json, names: Vec<String>) {
    let set = names.into_iter().map(|name| {
        let column = object(vec![("field", text(&name))]);
        let one = object(vec![("const", int(1))]);
        let get = object(vec![
            ("call", text("get")),
            ("args", list(vec![column, one])),
        ]);
        list(vec![text(&name), get])
    });
    let set = list(set.collect());
    let input = std::mem::replace(node, boolean(false));
    *node = object(vec![("node", text("map")), ("input", input), ("set", set)]);
}

/// [`as_held`] of a term.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn read(term: &Term) -> Term {
    let mut json = copy(term.draft());
    as_held(&mut json);
    Term::from_json(json)
}

/// A term that an `mv-apply` makes rows of, or gives its pipeline: with the
/// columns it gives read as they stand where each of them has its list, and
/// whether it is so. A list of one bag is then one element, and a bag one for
/// each of its keys.
// unproved(pending #5243): what `mv-apply` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn with_lists(term: Term, copies: &Copies) -> (Term, bool) {
    let mut json = copy(term.draft());
    let names = as_held(&mut json);
    // Every list is wanted, so a copy among them was read as it stands where
    // it was set.
    if names.is_empty() || !names.iter().all(|name| copies.has_list(name)) {
        return (term, false);
    }
    (Term::from_json(json), true)
}

/// A hidden column that was set to the elements of a term which tells a list of
/// one from its element, read back: a list as it stands, and any other value as
/// a column gives it.
// unproved(no-decision): it builds one term
#[verus_verify(external_body)]
pub(super) fn elements_back(column: &str) -> Term {
    let list = Term::held(column, None);
    let is_list = Predicate::test(
        Term::call("type_of", vec![list.again()]),
        Op::Eq(None),
        vec![Term::text("list")],
        Truth::False,
    );
    Term::choose(vec![(is_list, list)], Some(Term::field(column, None)))
}

/// The element of a list that a later stage makes rows of, set after the
/// expansion: by its number out of the list, which is kept beside it in `kept`,
/// so a list of one stays one. What is no list gave the element itself, a key of
/// a bag or the value.
#[verus_spec(r =>
    ensures
        r.0@ == name@,
        forall|y: means::Term| #[trigger] says_term(r.1.formal(), y) ==> is_element_term(
            y,
            kept@,
            index@,
            name@,
        ),
)]
pub(super) fn element(name: &str, kept: &str, index: &str) -> (String, Term) {
    let list = Term::held(kept, None);
    let asked = vec![list.again()];
    proof_decl! { let ghost looked = asked@; }
    let kind = Term::call("type_of", asked);
    let values = vec![Term::text("list")];
    proof_decl! {
        let ghost kinded = kind;
        let ghost compared = values@;
    }
    let is_list = Predicate::test(kind, Op::Eq(None), values, Truth::False);
    let args = vec![list, Term::field(index, None)];
    proof_decl! { let ghost given = args@; }
    let get = Term::call("get", args);
    let cases = vec![(is_list, get)];
    proof_decl! { let ghost taken = cases@; }
    let other = Term::held(name, None);
    proof_decl! { let ghost rest = other; }
    let made = Term::choose(cases, Some(other));
    proof! {
        assert forall|y: means::Term| #[trigger] says_term(made.formal(), y) implies is_element_term(
            y,
            kept@,
            index@,
            name@,
        ) by {
            if let means::Term::Choose(ps, Some(otherwise)) = y {
                assert(says_term(rest.formal(), *otherwise));
                assert(says(taken[0].0.formal(), ps[0].0));
                assert(says_term(taken[0].1.formal(), ps[0].1));
                lemma_usual(
                    taken[0].0.formal(),
                    kinded.formal(),
                    Op::Eq(None),
                    each_written(compared),
                    Truth::False.formal(),
                    ps[0].0,
                );
                Truth::False.lemma_reads();
                let asks = ps[0].0->Test_0;
                assert(says_term(kinded.formal(), asks.test));
                if let means::Term::Call(f, xs, _) = asks.test {
                    lemma_known("type_of"@, each_written(looked), f);
                    assert(says_term(each_written(looked)->List_0[0], xs[0]));
                    assert(each_written(looked)->List_0[0] == looked[0].formal());
                }
                assert(says_term(each_written(compared)->List_0[0], asks.values[0]));
                assert(each_written(compared)->List_0[0] == compared[0].formal());
                assert(asks_list(asks, kept@));
                if let means::Term::Call(g, xs, _) = ps[0].1 {
                    lemma_get_named(each_written(given), g);
                    let all = each_written(given)->List_0;
                    assert(all[0] == given[0].formal() && all[1] == given[1].formal());
                    assert(says_term(all[0], xs[0]));
                    assert(says_term(all[1], xs[1]));
                }
            }
        }
    }
    (name.to_owned(), made)
}

/// A term with the columns whose value it gives read as they stand: at the top,
/// in what each case of a `choose` gives, and in what `coalesce`, `slice`, `list`
/// and `entries` are given. The predicates of a `choose` ask about those columns
/// as they stand too. Gives the names of the columns.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
pub(super) fn as_held(term: &mut Json) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let call = under(term, "call").and_then(as_text).map(str::to_owned);
    let Is::Object(members) = &mut term.kind else {
        return found;
    };
    if let Some((key, value)) = column_of(members)
        && let Some(name) = as_text(value)
    {
        found.insert(name.to_owned());
        "held".clone_into(key);
        return found;
    }
    let keeps = matches!(
        call.as_deref(),
        Some("coalesce" | "slice" | "list" | "entries")
    );
    let mut asks = Vec::new();
    for (key, value) in members.iter_mut() {
        if key == "else" {
            found.append(&mut as_held(value));
        }
        match (key.as_str(), &mut value.kind) {
            ("choose", Is::List(cases)) => {
                for case in cases {
                    let Is::List(case) = &mut case.kind else {
                        continue;
                    };
                    if let [when, then] = case.as_mut_slice() {
                        found.append(&mut as_held(then));
                        asks.push(when);
                    }
                }
            }
            ("args", Is::List(args)) if keeps => {
                for one in args {
                    found.append(&mut as_held(one));
                }
            }
            _ => {}
        }
    }
    for when in asks {
        ask_held(when, &found);
    }
    found
}

/// The member that names a column of the row, where a term reads one: not one of
/// another side of a `join`.
// unproved(pending #5243): the walk of a plan, which only `held` calls
#[verus_verify(external_body)]
fn column_of(members: &mut [(String, Json)]) -> Option<(&mut String, &mut Json)> {
    if members.iter().any(|(key, _)| key == "of") {
        return None;
    }
    let found = members.iter_mut().find(|(key, _)| key == "field")?;
    Some((&mut found.0, &mut found.1))
}

/// A predicate with these columns read as they stand.
// unproved(pending #5243): what `mv-expand` reads, and no stage that is covered
#[verus_verify(external_body)]
fn ask_held(of: &mut Json, names: &BTreeSet<String>) {
    match &mut of.kind {
        Is::List(all) => all.iter_mut().for_each(|one| ask_held(one, names)),
        Is::Object(members) => {
            if let Some((key, value)) = column_of(members)
                && as_text(value).is_some_and(|name| names.contains(name))
            {
                "held".clone_into(key);
                return;
            }
            for (_, one) in members {
                ask_held(one, names);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(of: &[&str]) -> BTreeSet<String> {
        of.iter().map(|&one| one.to_owned()).collect()
    }

    /// A column is read as it stands where its value is what the term gives, and
    /// not where something is made of it.
    #[test]
    fn a_column_that_is_given_is_read_as_it_stands() {
        let field = || Term::field("d", None);
        let mut term = crate::form::copy(field().draft());
        assert_eq!(as_held(&mut term), names(&["d"]));
        assert_eq!(under(&term, "held").and_then(as_text), Some("d"));
        let lower = Term::call("lower", vec![field()]);
        let mut term = crate::form::copy(lower.draft());
        assert!(as_held(&mut term).is_empty());
        let either = Term::call("coalesce", vec![field(), Term::field("e", None)]);
        let mut term = crate::form::copy(either.draft());
        assert_eq!(as_held(&mut term), names(&["d", "e"]));
        assert!(as_held(&mut term).is_empty());
    }

    /// `first` is given a list of two once, whatever the walks over the plan.
    #[test]
    fn a_value_is_put_in_a_list_of_two_once() {
        let value = || crate::form::copy(Term::field("d", None).draft());
        for only_present in [false, true] {
            assert!(is_two(&two(value(), only_present)));
        }
        assert!(!is_two(&value()));
    }
}

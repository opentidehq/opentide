//! An argument that a function writes several times, written once where it is
//! large: a list of one element is mapped to the result, and the element is a
//! list of the argument, so that one without a value has a result too. A query
//! with such calls inside each other would else double with each.
//!
//! Verus: pending #5242

use opentide_mir::{Json, Kind as Is};

use super::value::Val;
use crate::fill::is_small;
use crate::form::{Constant, Term, copy, under};

/// An argument of more parts than this is held. One that is written out costs no
/// level of nesting, and holding it costs several of the few that a module may
/// nest, so that usual nesting is written out. As a held argument is one element
/// however large it is, what calls inside each other give stays in proportion to
/// their number.
const MOST_WRITTEN_AGAIN: usize = 500;

/// The large arguments of a call, each with the name of the element that holds it.
pub(super) type Held = Vec<(String, Term)>;

/// Arguments, each large one as what the element that holds it has, and those
/// that are held, to write around the result (`bound`).
// unproved(pending #5242)
pub(super) fn held(of: Vec<Val>) -> (Vec<Val>, Held) {
    let mut values = Vec::with_capacity(of.len());
    let mut held = Vec::new();
    let mut i = 0;
    while i < of.len() {
        if of[i].term.as_constant().is_none() && !is_small(of[i].term.draft(), MOST_WRITTEN_AGAIN) {
            let name = name_of(i);
            values.push(Val {
                term: Term::call("get", vec![Term::element(&name), first()]),
                ty: of[i].ty,
                one: of[i].one,
            });
            held.push((name, of[i].term.again()));
        } else {
            values.push(of[i].again());
        }
        i += 1;
    }
    (values, held)
}

/// One argument, as `held` does.
// unproved(pending #5242)
pub(super) fn held_one(of: &Val) -> (Val, Held) {
    let (mut values, held) = held(vec![of.again()]);
    let value = match values.pop() {
        Some(value) => value,
        None => of.again(),
    };
    (value, held)
}

/// A result over what was held. The list of an argument without a value is
/// empty, but it is an element, so the result is asked there as well.
// unproved(pending #5242)
pub(super) fn bound(body: Term, mut held: Held) -> Term {
    let mut body = body;
    while let Some((name, of)) = held.pop() {
        let holds = listed(of);
        let mapped = Term::call("list_map", vec![Term::call("list", vec![holds])])
            .with("as", name.as_str())
            .with("do", body);
        body = Term::call("get", vec![mapped, first()]);
    }
    body
}

/// The list of an argument, empty where it has no value.
///
/// An argument that `bound` wrote is the first of a list of one value at most.
/// Its list is then that list itself, which saves four levels of nesting on each
/// call inside another: the list of the first of it has the same first value.
// unproved(pending #5242)
fn listed(of: Term) -> Term {
    match mapped_one(of.draft()) {
        Some(list) => Term::from_json(list),
        None => Term::call("list", vec![of]),
    }
}

/// The list that a term is the first of, where that list maps a list of one
/// argument. It keeps what else the term says, such as its place.
// unproved(pending #5242)
fn mapped_one(of: &Json) -> Option<Json> {
    let [list, place] = arguments(of, "get")? else {
        return None;
    };
    let [source] = arguments(list, "list_map")? else {
        return None;
    };
    let is_first = matches!(under(place, "const")?.kind, Is::Int(0));
    if !is_first || arguments(source, "list")?.len() != 1 {
        return None;
    }
    let mut list = copy(list);
    let (Is::Object(members), Is::Object(said)) = (&mut list.kind, &of.kind) else {
        return None;
    };
    let mut i = 0;
    while i < said.len() {
        if said[i].0 != "call" && said[i].0 != "args" {
            // A key twice is no module.
            if members.iter().any(|(key, _)| *key == said[i].0) {
                return None;
            }
            members.push((said[i].0.clone(), copy(&said[i].1)));
        }
        i += 1;
    }
    Some(list)
}

/// The arguments of a term that calls a function.
// unproved(pending #5242)
fn arguments<'j>(of: &'j Json, function: &str) -> Option<&'j [Json]> {
    match (&under(of, "call")?.kind, &under(of, "args")?.kind) {
        (Is::Str(call), Is::List(args)) if call == function => Some(args),
        _ => None,
    }
}

/// The place of the first of a list.
fn first() -> Term {
    Term::constant(Constant::Int(0))
}

/// The name of the element of the argument at a place.
// unproved(pending #5242)
fn name_of(place: usize) -> String {
    let mut name = String::from("once");
    name.push_str(&place.to_string());
    name
}

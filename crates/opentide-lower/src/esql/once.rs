//! An argument that a function writes several times, written once where it is
//! large: a list of one element is mapped to the result, and the element is a
//! list of the argument, so that one without a value has a result too. A query
//! with such calls inside each other would else double with each.
//!
//! Verus: pending #5242

use super::value::Val;
use crate::fill::{MOST_COPIED, is_small};
use crate::form::{Constant, Term};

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
        if of[i].term.as_constant().is_none() && !is_small(of[i].term.draft(), MOST_COPIED) {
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
        let holds = Term::call("list", vec![of]);
        let mapped = Term::call("list_map", vec![Term::call("list", vec![holds])])
            .with("as", name.as_str())
            .with("do", body);
        body = Term::call("get", vec![mapped, first()]);
    }
    body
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

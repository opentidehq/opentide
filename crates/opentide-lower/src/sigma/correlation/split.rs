//! A row for each element of a key or of a counted value that holds several, and which of these
//! rows is the one that is found.
use crate::form::{Constant, Op, Plan, Predicate, Term, Value as _, text};
use crate::index::test;
use crate::words::{Case, DropKeep, Kind, Maps};

use super::super::unknown;
use super::nth;

/// A value that is compared as a key, or each different element of it in a list. `alone` is the
/// value as the only one, where a list of several is none.
pub(super) fn several(of: &Term, alone: Term) -> Term {
    let plain = each_as_text(of);
    let second = each_as_text(of);
    let lower = Term::call_with(
        "lower",
        vec![second],
        vec![("lists", text("each")), ("case", Case::Ascii.json())],
    );
    let every = Term::open(&unknown("key_case"), plain, lower);
    let different = Term::call("list_distinct", vec![every]);
    Term::open(&unknown("key_lists"), different, alone)
}

/// Each element of a value as a text.
fn each_as_text(of: &Term) -> Term {
    Term::call_with(
        "cast",
        vec![of.again()],
        vec![("lists", text("each")), ("to", Kind::Str.json())],
    )
}

/// A row for each element of a column.
pub(super) fn by_element(plan: Plan, column: &str) -> Plan {
    plan.expand(
        vec![(column.to_owned(), column.to_owned())],
        DropKeep::Keep,
        DropKeep::Keep,
        Maps::One,
    )
}

/// The same, with a column that numbers the elements.
pub(super) fn by_number(plan: Plan, column: &str, index: &str) -> Plan {
    plan.expand_numbered(
        vec![(column.to_owned(), column.to_owned())],
        index,
        DropKeep::Keep,
        DropKeep::Keep,
        Maps::One,
    )
}

/// The rows of the first element of each field: an event is found once.
pub(super) fn firsts(plan: Plan, fields: &[&opentide_sigma::rule::Word]) -> Plan {
    let mut all = Vec::with_capacity(fields.len());
    for field in fields {
        all.push(test(
            Term::field(&nth(&field.text), None),
            Op::Eq(None),
            vec![Term::constant(Constant::Int(0))],
        ));
    }
    plan.filter(Predicate::all(all))
}

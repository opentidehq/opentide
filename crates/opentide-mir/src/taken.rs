//! What stands between the parts of a term or a predicate and its value: the
//! options of a test taken, and truth values together (specs/mir.md,
//! "Predicates").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, listed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFailure;

use crate::compared::{Comparison, Operator};
use crate::given::{Ended, Environment, Kernel, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_of, lacking};
use crate::module::{Op, Test};
use crate::option::word;
use crate::tested::Testing;
#[cfg(verus_keep_ghost)]
use crate::tested::is_test;
#[cfg(verus_keep_ghost)]
use crate::view::{op_of, test_of};

/// How a test compares.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_of(*g)) ==> crate::compared::is_op(
                r,
                e,
                op_of(*op),
            ),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn operator(g: &Environment, op: &Op) -> Result<Operator, Ended> {
    Ok(match op {
        Op::Eq => Operator::Eq,
        Op::Lt => Operator::Lt,
        Op::Le => Operator::Le,
        Op::Gt => Operator::Gt,
        Op::Ge => Operator::Ge,
        Op::Prefix => Operator::Prefix,
        Op::Suffix => Operator::Suffix,
        Op::Contains => Operator::Contains,
        Op::Glob(wildcards) => Operator::Glob(word(g, wildcards)?),
        Op::Regex(..) => return Err(Ended::Lacks(Lacks::Function(Kernel::Regex))),
        Op::Word(..) => return Err(Ended::Lacks(Lacks::Function(Kernel::Words))),
        Op::Cidr => Operator::Cidr,
    })
}

/// A test's options, taken.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env| #[trigger] extends(e, given_of(*g)) ==> is_test(r, e, test_of(*p)),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn testing(g: &Environment, p: &Test) -> Result<Testing, Ended> {
    let convert = match &p.convert {
        Some(to) => Some(word(g, to)?),
        None => None,
    };
    let by = Comparison {
        op: operator(g, &p.op)?,
        case: word(g, &p.case)?,
        convert,
    };
    Ok(Testing {
        by,
        matches: word(g, &p.matches)?,
        elements: word(g, &p.elements)?,
        negated: word(g, &p.negated)?,
        missing: word(g, &p.missing)?,
        both_missing: word(g, &p.both_missing)?,
    })
}

/// Whether one of some truth values is this one.
#[verus_spec(r =>
    ensures
        r == of@.contains(t),
)]
fn has(of: &Vec<Truth>, t: Truth) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != t,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let same = matches!(
            (of[i], t),
            (Truth::True, Truth::True)
                | (Truth::False, Truth::False)
                | (Truth::Unknown, Truth::Unknown)
        );
        if same {
            proof! { assert(of@[i as int] == t); }
            return true;
        }
        i += 1;
    }
    false
}

/// "False if one is false, else unknown if one is unknown, else true."
#[verus_spec(r =>
    ensures
        r == all(of@),
)]
pub(crate) fn every(of: &Vec<Truth>) -> Truth {
    if has(of, Truth::False) {
        Truth::False
    } else if has(of, Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::True
    }
}

/// "The mirror."
#[verus_spec(r =>
    ensures
        r == any(of@),
)]
pub(crate) fn some(of: &Vec<Truth>) -> Truth {
    if has(of, Truth::True) {
        Truth::True
    } else if has(of, Truth::Unknown) {
        Truth::Unknown
    } else {
        Truth::False
    }
}

verus! {

/// What an element function's own part gives for the element with this number.
pub open(crate) spec fn of_item(
    inner: spec_fn(int, Means) -> Fate<Means>,
    items: Seq<Means>,
) -> spec_fn(int) -> Fate<Means> {
    |i: int| inner(i, items[i])
}

/// `list_map`.
pub(crate) proof fn lemma_list_map(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is ListMap,
    ensures
        formal::function(e, f, args, inner) == match each(
            listed(args[0]).len(),
            of_item(inner, listed(args[0])),
        ) {
            Ok(made) => Ok(Means::List(formal::present(made))),
            Err(stop) => Err(stop),
        },
{
    reveal(formal::function);
    broadcast use each_same;

}

/// `list_filter`.
pub(crate) proof fn lemma_list_filter(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is ListFilter,
    ensures
        formal::function(e, f, args, inner) == match each(
            listed(args[0]).len(),
            of_item(inner, listed(args[0])),
        ) {
            Ok(said) => Ok(Means::List(formal::chosen(listed(args[0]), said))),
            Err(stop) => Err(stop),
        },
{
    reveal(formal::function);
    broadcast use each_same;

}

} // verus!

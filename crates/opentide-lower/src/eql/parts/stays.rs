//! Whether an `or` stays in a part of a step's condition (`holds_or`), and which fields it
//! names (`fields_of`).
use opentide_eql::reading::{Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::condition::{Settled, settled};
#[cfg(verus_keep_ghost)]
use super::super::meaning::steps::{
    alike, all_alike, all_same, bare, equate_in, equates, fields_after, fields_in, fields_of,
    holds_or, holds_or_in, is_exact, is_folded, is_function, is_list_or, is_one_in,
    is_rewritten_part, is_sort, is_true, says_same,
};
#[cfg(verus_keep_ghost)]
use super::super::written::lemma_part_is_smaller;
use super::alike::{all_one_text, exact, says_the_same};
#[cfg(verus_keep_ghost)]
use super::alike::{lemma_same_fields, lemma_symmetric, lemma_transitive};
use super::{bare_of, calls_function, same_how, same_sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::parts_of as parts_in;

/// Whether an `or` stays in a part that names a key. That is `holds_or`, but where
/// Elasticsearch may first fold a branch away, which the meaning leaves open: there a branch
/// that is written never to be true is left out, as measured on `k == "x" or 1 == 2`.
#[verus_spec(r =>
    requires
        fields_of(bare(*part).0).len() > 0,
        holds_or(bare(*part).0) == holds_or(*part),
    ensures
        forall|keys: Seq<Text>|
            keys.contains(fields_of(bare(*part).0)[0]) && !#[trigger] is_rewritten_part(
                bare(*part).0,
                keys,
            ) ==> r == holds_or(*part),
)]
pub(super) fn stays_in(part: &Expr) -> bool {
    let core = bare_of(part).0;
    if let Says::Or(branches) = &core.says {
        let folded = some_folded(branches);
        if folded && !one_in(core) {
            let r = !one_in_but_never(core, branches);
            proof! {
                let i = choose|i: int| 0 <= i < branches@.len() && is_folded_anywhere(
                    #[trigger] branches@[i],
                );
                assert forall|keys: Seq<Text>| keys.contains(fields_of(*core)[0]) implies #[trigger]
                    is_rewritten_part(*core, keys) by {
                    assert(is_folded(branches@[i], keys));
                }
            }
            return r;
        }
    }
    stays_or(part)
}

/// Whether a branch is an `and`, `not` of an `or`, or reads no field, which Elasticsearch may
/// fold away.
#[verus_spec(r =>
    ensures
        r ==> exists|i: int|
            0 <= i < branches@.len() && is_folded_anywhere(#[trigger] branches@[i]),
)]
fn some_folded(branches: &[Expr]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= branches.len(),
        decreases branches.len() - n,
    ))]
    while n < branches.len() {
        let (core, negated) = bare_of(&branches[n]);
        let is_and = match &core.says {
            Says::And(_) => !negated,
            Says::Or(_) => negated,
            _ => false,
        };
        if is_and || names_no_field(&branches[n]) {
            proof! { assert(is_folded_anywhere(branches@[n as int])); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether the branches that may be true say the values of one expression.
// unproved(vendor): what Elasticsearch folds away before it asks is its own rule, which
// tests/cases/eql.json holds where it is measured
#[verus_spec(
    requires
        e.says == Says::Or(*branches),
)]
fn one_in_but_never(e: &Expr, branches: &Vec<Expr>) -> bool {
    let of = match first_asked(e, false) {
        Some(asked) => {
            if names_no_field(asked) {
                return false;
            }
            asked
        }
        None => e,
    };
    all_never_or_equate(branches, of, 0)
        || all_never_or_equate(branches, of, 1)
        || all_never_or_equate(branches, of, 2)
}

/// Whether each branch is never true or says that `of` is one of some constants of this sort.
// unproved(vendor): what Elasticsearch folds away before it asks is its own rule, which
// tests/cases/eql.json holds where it is measured
#[expect(clippy::ptr_arg, reason = "the invariant is of the `Vec`")]
#[verus_spec()]
fn all_never_or_equate(branches: &Vec<Expr>, of: &Expr, sort: u8) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= branches.len(),
        decreases branches.len() - n,
    ))]
    while n < branches.len() {
        if !never(&branches[n], false) && !equates_to(&branches[n], false, of, sort) {
            return false;
        }
        n += 1;
    }
    true
}

/// Whether a condition, or where it is `negated` its negation, is written never to be true:
/// `false` or `1 == 2`, and what `not`, `and` and `or` make of it.
// unproved(vendor): what Elasticsearch folds away before it asks is its own rule, which
// tests/cases/eql.json holds where it is measured
#[verus_spec(
    decreases *e,
)]
fn never(e: &Expr, negated: bool) -> bool {
    match &e.says {
        Says::Not(x) => never(x, !negated),
        Says::And(of) | Says::Or(of) => {
            let needs_all = matches!(e.says, Says::Or(_)) != negated;
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= of.len(),
                    e.says == Says::And(*of) || e.says == Says::Or(*of),
                decreases of.len() - n,
            ))]
            while n < of.len() {
                proof! {
                    lemma_part_is_smaller(*e, n as int);
                    assert(parts_in(*e)[n as int] == of@[n as int]);
                }
                if never(&of[n], negated) != needs_all {
                    return !needs_all;
                }
                n += 1;
            }
            needs_all
        }
        _ => matches!(settled(e), Settled::Is(value) if value == negated),
    }
}

/// Whether there is an `or`, other than one that is an `in` or one condition said again, where
/// a condition can stand.
#[verus_spec(r =>
    ensures
        r == holds_or(*e),
    decreases *e,
)]
fn stays_or(e: &Expr) -> bool {
    match &e.says {
        Says::Or(of) => {
            if one_in(e) {
                false
            } else if !of.is_empty() && each_alike(of) {
                proof! {
                    lemma_part_is_smaller(*e, 0);
                    assert(parts_in(*e)[0] == of@[0]);
                }
                stays_or(&of[0])
            } else {
                true
            }
        }
        Says::And(of) => {
            let mut stays = false;
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= of.len(),
                    e.says == Says::And(*of),
                    stays == holds_or_in(*of, n as nat),
                decreases of.len() - n,
            ))]
            while n < of.len() {
                proof! {
                    lemma_part_is_smaller(*e, n as int);
                    assert(parts_in(*e)[n as int] == of@[n as int]);
                }
                stays = stays || stays_or(&of[n]);
                n += 1;
            }
            stays
        }
        Says::Not(x) => stays_or(x),
        Says::Compare(left, _, right) => stays_or(left) || stays_or(right),
        Says::Among { how, values, .. } => list_or(*how, values),
        _ => false,
    }
}

/// Whether two branches are one condition once `not`, `== true` and the like are read.
#[verus_spec(r =>
    ensures
        r == alike(*a, *b),
)]
fn same_condition(a: &Expr, b: &Expr) -> bool {
    let ((one, not), (other, neither)) = (bare_of(a), bare_of(b));
    not == neither && says_the_same(one, other)
}

/// Whether all the branches of an `or` are one condition.
#[verus_spec(r =>
    requires
        branches@.len() > 0,
    ensures
        r == all_alike(branches@),
)]
fn each_alike(branches: &[Expr]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= branches.len(),
            branches@.len() > 0,
            forall|i: int| 0 <= i < n ==> alike(branches@[0], #[trigger] branches@[i]),
        decreases branches.len() - n,
    ))]
    while n < branches.len() {
        if !same_condition(&branches[0], &branches[n]) {
            proof! { assert(!alike(branches@[0], branches@[n as int])); }
            return false;
        }
        n += 1;
    }
    true
}

/// Whether Elasticsearch writes a list as an `or`, and leaves one.
#[verus_spec(r =>
    ensures
        forall|e: Expr|
            (e.says matches Says::Among { how: h, values: v, .. } && h == how && v@ == values@)
                ==> #[trigger] is_list_or(e) == r,
)]
fn list_or(how: How, values: &[Expr]) -> bool {
    if all_one_text(values) {
        return false;
    }
    match how {
        How::Is | How::InFold | How::LikeFold => true,
        How::Like => !each_exact(values, how),
        How::In | How::Regex | How::RegexFold => false,
    }
}

/// Whether no pattern of some has anything in it that stands for other text.
#[verus_spec(r =>
    ensures
        r == (forall|i: int| 0 <= i < values@.len() ==> is_exact(#[trigger] values@[i], how)),
)]
fn each_exact(values: &[Expr], how: How) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values.len(),
            forall|i: int| 0 <= i < n ==> is_exact(#[trigger] values@[i], how),
        decreases values.len() - n,
    ))]
    while n < values.len() {
        if !exact(&values[n], how) {
            proof! { assert(!is_exact(values@[n as int], how)); }
            return false;
        }
        n += 1;
    }
    true
}

/// Whether an `or` says which values one expression that names a field may have, which makes
/// an `in` of it.
#[verus_spec(r =>
    requires
        e.says is Or,
    ensures
        r == is_one_in(*e),
)]
fn one_in(e: &Expr) -> bool {
    let of = match first_asked(e, false) {
        Some(asked) => {
            if names_no_field(asked) {
                proof! { lemma_one_in_needs_field(*e, *asked); }
                return false;
            }
            asked
        }
        None => e,
    };
    let r =
        equates_to(e, false, of, 0) || equates_to(e, false, of, 1) || equates_to(e, false, of, 2);
    proof! { lemma_one_in(*e, *of, r); }
    r
}

/// The first expression a condition may say the values of.
#[verus_spec(r =>
    ensures
        match r {
            Some(a) => Some(*a),
            None => None,
        } == asked_by(*e, negated),
    decreases *e,
)]
fn first_asked(e: &Expr, negated: bool) -> Option<&Expr> {
    match &e.says {
        Says::Not(x) => first_asked(x, !negated),
        Says::Compare(left, sign, right) => {
            let eq = matches!(sign, Sign::Eq | Sign::Ne);
            let differs = matches!(sign, Sign::Ne);
            match (&left.says, &right.says) {
                (_, Says::Bool(truth)) if eq && calls_function(left) => {
                    first_asked(left, negated != (differs == *truth))
                }
                (Says::Bool(truth), _) if eq && calls_function(right) => {
                    first_asked(right, negated != (differs == *truth))
                }
                _ => {
                    if names_no_field(left) {
                        Some(right)
                    } else {
                        Some(left)
                    }
                }
            }
        }
        Says::Or(branches) => {
            if negated {
                return None;
            }
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= branches.len(),
                    e.says == Says::Or(*branches),
                    asked_in(*branches, n as nat) is None,
                    !negated,
                decreases branches.len() - n,
            ))]
            while n < branches.len() {
                proof! {
                    lemma_part_is_smaller(*e, n as int);
                    assert(parts_in(*e)[n as int] == branches@[n as int]);
                }
                let found = first_asked(&branches[n], false);
                if found.is_some() {
                    proof! { lemma_asked_in(*branches, (n + 1) as nat, branches@.len()); }
                    return found;
                }
                n += 1;
            }
            None
        }
        Says::Among { of, .. } => Some(of),
        _ => None,
    }
}

/// Whether a condition, or where it is `negated` its negation, says that `of` is one of some
/// constants of one sort.
#[verus_spec(r =>
    ensures
        r == equates(*e, negated, *of, sort as int),
    decreases *e,
)]
fn equates_to(e: &Expr, negated: bool, of: &Expr, sort: u8) -> bool {
    match &e.says {
        Says::Not(x) => equates_to(x, !negated, of, sort),
        Says::Compare(left, sign, right) => {
            let eq = matches!(sign, Sign::Eq | Sign::Ne);
            let differs = matches!(sign, Sign::Ne);
            match (&left.says, &right.says) {
                (_, Says::Bool(truth)) if eq && calls_function(left) => {
                    equates_to(left, negated != (differs == *truth), of, sort)
                }
                (Says::Bool(truth), _) if eq && calls_function(right) => {
                    equates_to(right, negated != (differs == *truth), of, sort)
                }
                _ => {
                    let asked = if negated { Sign::Ne } else { Sign::Eq };
                    same_sign(*sign, asked)
                        && ((says_the_same(left, of) && sorted(right, sort))
                            || (sorted(left, sort) && says_the_same(right, of)))
                }
            }
        }
        Says::Or(branches) => {
            if negated {
                return false;
            }
            let mut all = true;
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= branches.len(),
                    e.says == Says::Or(*branches),
                    all == equate_in(*branches, n as nat, *of, sort as int),
                decreases branches.len() - n,
            ))]
            while n < branches.len() {
                proof! {
                    lemma_part_is_smaller(*e, n as int);
                    assert(parts_in(*e)[n as int] == branches@[n as int]);
                }
                all = all && equates_to(&branches[n], false, of, sort);
                n += 1;
            }
            all
        }
        Says::Among {
            of: asked,
            negated: not_in,
            how,
            values,
        } => {
            *not_in == negated
                && says_the_same(asked, of)
                && each_constant(values, *how, sort)
                && (matches!(how, How::In)
                    || ((matches!(how, How::Like)
                        || (matches!(how, How::Regex)
                            && (values.len() == 1 || all_one_text(values))))
                        && each_exact(values, *how)))
        }
        _ => false,
    }
}

/// Whether each value of a list is a constant of this sort, or a `null` that `in` drops.
#[verus_spec(r =>
    ensures
        r == (forall|i: int|
            0 <= i < values@.len() ==> (#[trigger] values@[i]).says is Null && how is In
                || is_sort(values@[i], sort as int)),
)]
fn each_constant(values: &[Expr], how: How, sort: u8) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values.len(),
            forall|i: int|
                0 <= i < n ==> (#[trigger] values@[i]).says is Null && how is In || is_sort(
                    values@[i],
                    sort as int,
                ),
        decreases values.len() - n,
    ))]
    while n < values.len() {
        let dropped = matches!(values[n].says, Says::Null) && same_how(how, How::In);
        if !dropped && !sorted(&values[n], sort) {
            proof! {
                assert(!(values@[n as int].says is Null && how is In || is_sort(
                    values@[n as int],
                    sort as int,
                )));
            }
            return false;
        }
        n += 1;
    }
    true
}

/// Whether an expression is a constant of this sort: 0 a text, 1 a number, 2 a truth value.
#[verus_spec(r =>
    ensures
        r == is_sort(*e, sort as int),
)]
fn sorted(e: &Expr, sort: u8) -> bool {
    match &e.says {
        Says::Text(_) => sort == 0,
        Says::Number(_) => sort == 1,
        Says::Signed { .. } | Says::Math(..) => sort == 1 && names_no_field(e),
        Says::Bool(_) => sort == 2,
        _ => false,
    }
}

/// Whether an expression names no field.
#[verus_spec(r =>
    ensures
        r == (fields_of(*e).len() == 0),
)]
fn names_no_field(e: &Expr) -> bool {
    let mut all = Vec::new();
    add_fields(e, &mut all);
    proof! { assert(all@.map_values(|name: &String| name@).len() == all@.len()); }
    all.is_empty()
}

/// Adds the fields an expression names, in the order of the query.
#[verus_spec(
    ensures
        final(all)@.map_values(|name: &String| name@) == old(all)@.map_values(|name: &String| name@)
            + fields_of(*e),
    decreases *e,
)]
pub(super) fn add_fields<'e>(e: &'e Expr, all: &mut Vec<&'e String>) {
    proof_decl! { let ghost before = all@.map_values(|name: &String| name@); }
    match &e.says {
        Says::And(of) | Says::Or(of) | Says::Call { args: of, .. } => add_fields_in(of, all),
        Says::Not(of) | Says::Signed { of, .. } => add_fields(of, all),
        Says::Compare(left, _, right) => {
            add_fields(left, all);
            add_fields(right, all);
            proof! { assert(all@.map_values(|name: &String| name@) =~= before + fields_of(*e)); }
        }
        Says::Among { of, values, .. } => {
            add_fields(of, all);
            add_fields_in(values, all);
            proof! { assert(all@.map_values(|name: &String| name@) =~= before + fields_of(*e)); }
        }
        Says::Math(first, rest) => {
            add_fields(first, all);
            let mut n = 0;
            proof! {
                assert(all@.map_values(|name: &String| name@) =~= before + fields_of(**first) + fields_after(*rest, 0));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= rest.len(),
                    e.says == Says::Math(*first, *rest),
                    all@.map_values(|name: &String| name@) == before + fields_of(**first)
                        + fields_after(*rest, n as nat),
                decreases rest.len() - n,
            ))]
            while n < rest.len() {
                proof! {
                    lemma_part_is_smaller(*e, n + 1);
                    assert(parts_in(*e)[n + 1] == rest@[n as int].1);
                }
                add_fields(&rest[n].1, all);
                proof! {
                    assert(all@.map_values(|name: &String| name@) =~= before + fields_of(**first)
                        + fields_after(*rest, (n + 1) as nat));
                }
                n += 1;
            }
            proof! { assert(all@.map_values(|name: &String| name@) =~= before + fields_of(*e)); }
        }
        Says::Field { name, .. } => {
            all.push(name);
            proof! { assert(all@.map_values(|name: &String| name@) =~= before + fields_of(*e)); }
        }
        Says::Null
        | Says::Bool(_)
        | Says::Text(_)
        | Says::Number(_)
        | Says::Unnamed(_)
        | Says::Lineage { .. }
        | Says::Other(_) => {
            proof! { assert(all@.map_values(|name: &String| name@) =~= before + fields_of(*e)); }
        }
    }
}

/// The same of each of some parts of an expression.
#[expect(clippy::ptr_arg, reason = "the spec is of the `Vec`")]
#[verus_spec(
    ensures
        final(all)@.map_values(|name: &String| name@) == old(all)@.map_values(|name: &String| name@)
            + fields_in(*of, of@.len()),
    decreases *of,
)]
fn add_fields_in<'e>(of: &'e Vec<Expr>, all: &mut Vec<&'e String>) {
    proof_decl! { let ghost before = all@.map_values(|name: &String| name@); }
    let mut n = 0;
    proof! { assert(all@.map_values(|name: &String| name@) =~= before + fields_in(*of, 0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of.len(),
            all@.map_values(|name: &String| name@) == before + fields_in(*of, n as nat),
        decreases of.len() - n,
    ))]
    while n < of.len() {
        add_fields(&of[n], all);
        proof! {
            assert(all@.map_values(|name: &String| name@) =~= before + fields_in(*of, (n + 1) as nat));
        }
        n += 1;
    }
}

verus! {

/// A branch that Elasticsearch may fold away whatever the keys are.
spec fn is_folded_anywhere(branch: Expr) -> bool {
    ||| bare(branch).0.says is And && !bare(branch).1
    ||| bare(branch).0.says is Or && bare(branch).1
    ||| fields_of(branch).len() == 0
}

/// What `first_asked` finds.
spec fn asked_by(e: Expr, negated: bool) -> Option<Expr>
    decreases e, 0nat,
{
    match e.says {
        Says::Not(x) => asked_by(*x, !negated),
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                asked_by(*left, negated != ((sign is Ne) == is_true(*right)))
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                asked_by(*right, negated != ((sign is Ne) == is_true(*left)))
            } else if fields_of(*left).len() == 0 {
                Some(*right)
            } else {
                Some(*left)
            }
        },
        Says::Or(branches) => if negated {
            None
        } else {
            asked_in(branches, branches@.len())
        },
        Says::Among { of, .. } => Some(*of),
        _ => None,
    }
}

/// The first of the first `n` of some branches.
spec fn asked_in(branches: Vec<Expr>, n: nat) -> Option<Expr>
    decreases branches, n,
{
    if n == 0 || n > branches@.len() {
        None
    } else {
        match asked_in(branches, (n - 1) as nat) {
            Some(a) => Some(a),
            None => asked_by(branches@[n - 1], false),
        }
    }
}

/// What the first branches find, more of them find too.
proof fn lemma_asked_in(branches: Vec<Expr>, n: nat, m: nat)
    requires
        n <= m <= branches@.len(),
        asked_in(branches, n) is Some,
    ensures
        asked_in(branches, m) == asked_in(branches, n),
    decreases m - n,
{
    if n < m {
        lemma_asked_in(branches, n, (m - 1) as nat);
    }
}

/// Some branches equate an expression exactly when each does.
proof fn lemma_equate_in(branches: Vec<Expr>, n: nat, of: Expr, sort: int)
    requires
        n <= branches@.len(),
    ensures
        equate_in(branches, n, of, sort) <==> forall|i: int|
            0 <= i < n ==> equates(#[trigger] branches@[i], false, of, sort),
    decreases n,
{
    if n > 0 {
        lemma_equate_in(branches, (n - 1) as nat, of, sort);
        if equate_in(branches, n, of, sort) {
            assert forall|i: int| 0 <= i < n implies equates(
                #[trigger] branches@[i],
                false,
                of,
                sort,
            ) by {}
        }
    }
}

/// A constant of a sort names no field.
proof fn lemma_constant_names_none(e: Expr, sort: int)
    requires
        is_sort(e, sort),
    ensures
        fields_of(e).len() == 0,
{
}

/// What a condition says the values of is the expression found first in it.
proof fn lemma_asked_is_of(e: Expr, negated: bool, of: Expr, sort: int)
    requires
        equates(e, negated, of, sort),
        fields_of(of).len() > 0,
        asked_by(e, negated) is Some,
    ensures
        says_same(asked_by(e, negated)->0, of),
    decreases e, 0nat,
{
    match e.says {
        Says::Not(x) => {
            lemma_asked_is_of(*x, !negated, of, sort);
        },
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                lemma_asked_is_of(*left, negated != ((sign is Ne) == is_true(*right)), of, sort);
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                lemma_asked_is_of(*right, negated != ((sign is Ne) == is_true(*left)), of, sort);
            } else {
                if says_same(*left, of) && is_sort(*right, sort) {
                    lemma_same_fields(*left, of);
                } else {
                    lemma_constant_names_none(*left, sort);
                }
            }
        },
        Says::Or(branches) => {
            lemma_equate_in(branches, branches@.len(), of, sort);
            lemma_asked_in_is_of(branches, branches@.len(), of, sort);
        },
        _ => {},
    }
}

/// The same of the first `n` of some branches.
proof fn lemma_asked_in_is_of(branches: Vec<Expr>, n: nat, of: Expr, sort: int)
    requires
        n <= branches@.len(),
        forall|i: int| 0 <= i < n ==> equates(#[trigger] branches@[i], false, of, sort),
        fields_of(of).len() > 0,
        asked_in(branches, n) is Some,
    ensures
        says_same(asked_in(branches, n)->0, of),
    decreases branches, n,
{
    if n > 0 {
        if asked_in(branches, (n - 1) as nat) is Some {
            lemma_asked_in_is_of(branches, (n - 1) as nat, of, sort);
        } else {
            assert(equates(branches@[n - 1], false, of, sort));
            lemma_asked_is_of(branches@[n - 1], false, of, sort);
        }
    }
}

/// A condition that nothing is found in equates every expression or none.
proof fn lemma_none_asked(e: Expr, negated: bool, of: Expr, other: Expr, sort: int)
    requires
        equates(e, negated, of, sort),
        asked_by(e, negated) is None,
    ensures
        equates(e, negated, other, sort),
    decreases e, 0nat,
{
    match e.says {
        Says::Not(x) => {
            lemma_none_asked(*x, !negated, of, other, sort);
        },
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                lemma_none_asked(
                    *left,
                    negated != ((sign is Ne) == is_true(*right)),
                    of,
                    other,
                    sort,
                );
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                lemma_none_asked(
                    *right,
                    negated != ((sign is Ne) == is_true(*left)),
                    of,
                    other,
                    sort,
                );
            }
        },
        Says::Or(branches) => {
            lemma_equate_in(branches, branches@.len(), of, sort);
            lemma_equate_in(branches, branches@.len(), other, sort);
            assert forall|i: int| 0 <= i < branches@.len() implies equates(
                #[trigger] branches@[i],
                false,
                other,
                sort,
            ) by {
                if asked_by(branches@[i], false) is Some {
                    lemma_asked_in(branches, (i + 1) as nat, branches@.len());
                }
                assert(equates(branches@[i], false, of, sort));
                lemma_none_asked(branches@[i], false, of, other, sort);
            }
        },
        _ => {},
    }
}

/// What equates an expression equates what says the same.
proof fn lemma_equates_alike(e: Expr, negated: bool, of: Expr, other: Expr, sort: int)
    requires
        equates(e, negated, of, sort),
        says_same(of, other),
    ensures
        equates(e, negated, other, sort),
    decreases e, 0nat,
{
    match e.says {
        Says::Not(x) => {
            lemma_equates_alike(*x, !negated, of, other, sort);
        },
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                lemma_equates_alike(
                    *left,
                    negated != ((sign is Ne) == is_true(*right)),
                    of,
                    other,
                    sort,
                );
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                lemma_equates_alike(
                    *right,
                    negated != ((sign is Ne) == is_true(*left)),
                    of,
                    other,
                    sort,
                );
            } else {
                if says_same(*left, of) {
                    lemma_transitive(*left, of, other);
                }
                if says_same(*right, of) {
                    lemma_transitive(*right, of, other);
                }
            }
        },
        Says::Or(branches) => {
            lemma_equate_in(branches, branches@.len(), of, sort);
            lemma_equate_in(branches, branches@.len(), other, sort);
            assert forall|i: int| 0 <= i < branches@.len() implies equates(
                #[trigger] branches@[i],
                false,
                other,
                sort,
            ) by {
                assert(equates(branches@[i], false, of, sort));
                lemma_equates_alike(branches@[i], false, of, other, sort);
            }
        },
        Says::Among { of: asked, .. } => {
            lemma_transitive(*asked, of, other);
        },
        _ => {},
    }
}

/// What equates with a sort that no constant has holds no constant, so any sort does.
proof fn lemma_no_sort(e: Expr, negated: bool, of: Expr, sort: int)
    requires
        equates(e, negated, of, sort),
        sort != 0 && sort != 1 && sort != 2,
    ensures
        equates(e, negated, of, 0),
    decreases e, 0nat,
{
    match e.says {
        Says::Not(x) => {
            lemma_no_sort(*x, !negated, of, sort);
        },
        Says::Compare(left, sign, right) => {
            if (sign is Eq || sign is Ne) && right.says is Bool && is_function(*left) {
                lemma_no_sort(*left, negated != ((sign is Ne) == is_true(*right)), of, sort);
            } else if (sign is Eq || sign is Ne) && left.says is Bool && is_function(*right) {
                lemma_no_sort(*right, negated != ((sign is Ne) == is_true(*left)), of, sort);
            }
        },
        Says::Or(branches) => {
            lemma_equate_in(branches, branches@.len(), of, sort);
            lemma_equate_in(branches, branches@.len(), of, 0);
            assert forall|i: int| 0 <= i < branches@.len() implies equates(
                #[trigger] branches@[i],
                false,
                of,
                0,
            ) by {
                assert(equates(branches@[i], false, of, sort));
                lemma_no_sort(branches@[i], false, of, sort);
            }
        },
        Says::Among { how, values, .. } => {
            assert forall|i: int| 0 <= i < values@.len() implies is_sort(#[trigger] values@[i], 0)
                || (values@[i].says is Null && how is In) by {}
        },
        _ => {},
    }
}

/// Where the expression found first names no field, no `in` can be made.
proof fn lemma_one_in_needs_field(e: Expr, asked: Expr)
    requires
        e.says is Or,
        asked_by(e, false) == Some(asked),
        fields_of(asked).len() == 0,
    ensures
        !is_one_in(e),
{
    let branches = match e.says {
        Says::Or(of) => of,
        _ => arbitrary(),
    };
    if is_one_in(e) {
        let (of, sort) = choose|of: Expr, sort: int| #[trigger]
            equate_in(branches, branches@.len(), of, sort) && fields_of(of).len() > 0;
        assert(equates(e, false, of, sort));
        lemma_asked_is_of(e, false, of, sort);
        lemma_same_fields(asked, of);
    }
}

/// Trying the three sorts with the expression found first is enough.
proof fn lemma_one_in(e: Expr, of: Expr, r: bool)
    requires
        e.says is Or,
        match asked_by(e, false) {
            Some(asked) => of == asked && fields_of(asked).len() > 0,
            None => of == e,
        },
        r == (equates(e, false, of, 0) || equates(e, false, of, 1) || equates(e, false, of, 2)),
    ensures
        r == is_one_in(e),
{
    let branches = match e.says {
        Says::Or(of) => of,
        _ => arbitrary(),
    };
    if r {
        let sort: int = if equates(e, false, of, 0) {
            0
        } else if equates(e, false, of, 1) {
            1
        } else {
            2
        };
        let witness = match asked_by(e, false) {
            Some(asked) => asked,
            None => Expr { at: e.at, says: Says::Field { name: arbitrary(), optional: false } },
        };
        if asked_by(e, false) is None {
            lemma_none_asked(e, false, of, witness, sort);
            assert(fields_of(witness).len() == 1);
        }
        assert(equate_in(branches, branches@.len(), witness, sort));
    }
    if is_one_in(e) {
        let (other, sort) = choose|other: Expr, sort: int| #[trigger]
            equate_in(branches, branches@.len(), other, sort) && fields_of(other).len() > 0;
        assert(equates(e, false, other, sort));
        let tried: int = if sort == 0 || sort == 1 || sort == 2 {
            sort
        } else {
            0
        };
        if tried != sort {
            lemma_no_sort(e, false, other, sort);
        }
        assert(equates(e, false, other, tried));
        match asked_by(e, false) {
            Some(asked) => {
                lemma_asked_is_of(e, false, other, tried);
                lemma_symmetric(asked, other);
                lemma_equates_alike(e, false, other, asked, tried);
            },
            None => {
                lemma_none_asked(e, false, other, e, tried);
            },
        }
        assert(equates(e, false, of, tried));
    }
}

} // verus!

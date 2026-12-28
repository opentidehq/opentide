//! The parts of a step's condition, as Elasticsearch's planner takes them apart: those it
//! asks of other steps too, and the alternatives it may lose.
//!
//! Verus: pending #5241
use std::collections::BTreeSet;

use opentide_eql::reading::{Calc, Events, Expr, How, Says, Sign, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

mod alike;
mod stays;

use super::condition::{Settled, fields_in, literal_of, settled};
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{
    self as meaning, bare, bare_is_part, conjuncts_in, fields_of, holds_or, is_asked, is_function,
    is_rewritten_part, parts_of, place, reads_only,
};
use super::value::{Literal, wild};
#[cfg(verus_keep_ghost)]
use super::whole::is_deep;
#[cfg(verus_keep_ghost)]
use super::written::lemma_part_is_smaller;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::parts_of as parts_in;
use stays::{add_fields, stays_in};

verus! {

/// The fields some keys are; no text for a key that is none.
pub(super) open(super) spec fn named(names: Seq<Option<String>>) -> Seq<Text> {
    names.map_values(
        |name: Option<String>|
            match name {
                Some(name) => name@,
                None => Seq::empty(),
            },
    )
}

/// The parts of a condition, each as written.
pub(super) open(super) spec fn as_written(parts: Seq<(Expr, bool, Expr)>) -> Seq<Expr> {
    parts.map_values(|part: (Expr, bool, Expr)| part.2)
}

/// A part names the fields that what it says names.
proof fn lemma_fields_of_bare(e: Expr)
    ensures
        fields_of(bare(e).0) == fields_of(e),
    decreases e,
{
    match e.says {
        Says::Not(x) => {
            lemma_fields_of_bare(*x);
        },
        Says::Compare(left, _, right) => {
            lemma_fields_of_bare(*left);
            lemma_fields_of_bare(*right);
            if right.says is Bool {
                assert(fields_of(*left) + fields_of(*right) =~= fields_of(*left));
            }
            if left.says is Bool {
                assert(fields_of(*left) + fields_of(*right) =~= fields_of(*right));
            }
        },
        _ => {},
    }
}

/// An `or` stays in a part exactly where one stays in what it says.
proof fn lemma_holds_or_bare(e: Expr)
    ensures
        holds_or(bare(e).0) == holds_or(e),
    decreases e,
{
    match e.says {
        Says::Not(x) => {
            lemma_holds_or_bare(*x);
        },
        Says::Compare(left, _, right) => {
            lemma_holds_or_bare(*left);
            lemma_holds_or_bare(*right);
            if right.says is Bool {
                assert(!holds_or(*right));
            }
            if left.says is Bool {
                assert(!holds_or(*left));
            }
        },
        _ => {},
    }
}

/// The first place is the one that holds the name with none before it.
proof fn lemma_place(names: Seq<Text>, name: Text, n: int)
    requires
        0 <= n < names.len(),
        names[n] == name,
        forall|i: int| 0 <= i < n ==> #[trigger] names[i] != name,
    ensures
        place(names, name) == n,
    decreases n,
{
    if n > 0 {
        assert(names[0] != name);
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] names.drop_first()[i] != name by {
            assert(names.drop_first()[i] == names[i + 1]);
        }
        lemma_place(names.drop_first(), name, n - 1);
    }
}

} // verus!
/// The parts of a step's condition that `and` joins, each as written.
#[verus_spec(r =>
    ensures
        r@.len() == parts_of(*term).len(),
        forall|i: int| 0 <= i < r@.len() ==> *#[trigger] r@[i] == parts_of(*term)[i].2,
)]
pub(super) fn conjuncts(term: &Written) -> Vec<&Expr> {
    let mut all = Vec::new();
    #[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
    if let Some(events) = &term.events {
        if let Some(condition) = &events.condition {
            gather_conjuncts(condition, &mut all);
        }
    }
    proof! {
        assert forall|i: int| 0 <= i < all@.len() implies *#[trigger] all@[i] == parts_of(*term)[i].2 by {
            assert(all@.map_values(|e: &Expr| *e)[i] == as_written(parts_of(*term))[i]);
        }
        assert(all@.map_values(|e: &Expr| *e).len() == as_written(parts_of(*term)).len());
    }
    all
}

/// The place of the key that a part of a step's condition names first, where the other steps
/// are asked the part too: it names keys alone and has no `or` that stays one.
#[verus_spec(r =>
    ensures
        ({
            let (core, keys) = (bare(*part).0, named(names@));
            (forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some) ==> {
                &&& !is_rewritten_part(core, keys) ==> (r is Some <==> is_asked(core, keys))
                &&& r matches Some(p) ==> p < names@.len() && p == place(keys, fields_of(core)[0])
                    && reads_only(core, keys)
            }
        }),
)]
pub(super) fn asked_place(part: &Expr, names: &[Option<String>]) -> Option<usize> {
    let mut fields = Vec::new();
    add_fields(part, &mut fields);
    proof_decl! {
        let ghost (core, keys) = (bare(*part).0, named(names@));
        let ghost read = fields@.map_values(|name: &String| name@);
        let ghost all = forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some;
    }
    proof! {
        assert(read =~= fields_of(*part));
        lemma_fields_of_bare(*part);
        lemma_holds_or_bare(*part);
    }
    if fields.is_empty() {
        return None;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= fields.len(),
            keys == named(names@),
            all == (forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some),
            read == fields@.map_values(|name: &String| name@),
            read == fields_of(core),
            core == bare(*part).0,
            all ==> forall|i: int| 0 <= i < n ==> keys.contains(#[trigger] read[i]),
        decreases fields.len() - n,
    ))]
    while n < fields.len() {
        proof! { assert(read[n as int] == fields@[n as int]@); }
        #[expect(clippy::question_mark, reason = "the proof stands before the return")]
        if place_of(fields[n], names).is_none() {
            proof! {
                assert(all ==> !reads_only(core, keys)) by {
                    if all && reads_only(core, keys) {
                        assert(keys.contains(fields_of(core)[n as int]));
                    }
                }
            }
            return None;
        }
        n += 1;
    }
    // What has an `or` that stays one is asked of its own step only.
    let stays = stays_in(part);
    let r = if stays {
        None
    } else {
        place_of(fields[0], names)
    };
    proof! {
        assert(read[0] == fields@[0]@);
        if all {
            assert(reads_only(core, keys));
            assert(keys.contains(read[0]));
        }
    }
    r
}

/// The first place of a name among the names of the keys.
#[verus_spec(r =>
    ensures
        (forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some) ==> {
            &&& r is Some <==> named(names@).contains(name@)
            &&& r matches Some(p) ==> p < names@.len() && p == place(named(names@), name@)
        },
)]
fn place_of(name: &String, names: &[Option<String>]) -> Option<usize> {
    proof_decl! {
        let ghost keys = named(names@);
        let ghost all = forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= names.len(),
            keys == named(names@),
            all == (forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some),
            all ==> forall|i: int| 0 <= i < n ==> #[trigger] keys[i] != name@,
        decreases names.len() - n,
    ))]
    while n < names.len() {
        let found = match &names[n] {
            Some(key) => key == name,
            None => false,
        };
        if found {
            proof! {
                assert(keys[n as int] == name@);
                if all {
                    lemma_place(keys, name@, n as int);
                }
            }
            return Some(n);
        }
        n += 1;
    }
    None
}

/// Whether two signs are one.
#[verus_spec(r => ensures r == (one == other))]
pub(super) const fn same_sign(one: Sign, other: Sign) -> bool {
    matches!(
        (one, other),
        (Sign::Eq, Sign::Eq)
            | (Sign::Ne, Sign::Ne)
            | (Sign::Lt, Sign::Lt)
            | (Sign::Le, Sign::Le)
            | (Sign::Gt, Sign::Gt)
            | (Sign::Ge, Sign::Ge)
    )
}

/// Whether two operators that look a value up are one.
#[verus_spec(r => ensures r == (one == other))]
pub(super) const fn same_how(one: How, other: How) -> bool {
    matches!(
        (one, other),
        (How::In, How::In)
            | (How::InFold, How::InFold)
            | (How::Is, How::Is)
            | (How::Like, How::Like)
            | (How::LikeFold, How::LikeFold)
            | (How::Regex, How::Regex)
            | (How::RegexFold, How::RegexFold)
    )
}

/// Whether two operators of arithmetic are one.
#[verus_spec(r => ensures r == (one == other))]
pub(super) const fn same_calc(one: Calc, other: Calc) -> bool {
    matches!(
        (one, other),
        (Calc::Add, Calc::Add)
            | (Calc::Subtract, Calc::Subtract)
            | (Calc::Multiply, Calc::Multiply)
            | (Calc::Divide, Calc::Divide)
            | (Calc::Modulo, Calc::Modulo)
    )
}

/// Adds the parts of a condition that `and` joins, also those of a part, each as written.
#[verus_spec(
    ensures
        final(all)@.map_values(|e: &Expr| *e) == old(all)@.map_values(|e: &Expr| *e) + as_written(
            meaning::conjuncts(*node),
        ),
    decreases *node,
)]
fn gather_conjuncts<'e>(node: &'e Expr, all: &mut Vec<&'e Expr>) {
    proof_decl! { let ghost before = all@.map_values(|e: &Expr| *e); }
    let (core, negated) = bare_of(node);
    proof! { bare_is_part(*node); }
    match &core.says {
        Says::And(of) if !negated => {
            let mut n = 0;
            proof! { assert(all@.map_values(|e: &Expr| *e) =~= before + as_written(conjuncts_in(*of, 0))); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= of.len(),
                    core.says == Says::And(*of),
                    *core == *node || is_smaller_than(*core, *node),
                    all@.map_values(|e: &Expr| *e) == before + as_written(conjuncts_in(*of, n as nat)),
                decreases of.len() - n,
            ))]
            while n < of.len() {
                proof! {
                    lemma_part_is_smaller(*core, n as int);
                    assert(parts_in(*core)[n as int] == of@[n as int]);
                }
                gather_conjuncts(&of[n], all);
                proof! {
                    assert(all@.map_values(|e: &Expr| *e) =~= before + as_written(
                        conjuncts_in(*of, (n + 1) as nat),
                    ));
                }
                n += 1;
            }
        }
        _ => {
            all.push(node);
            proof! { assert(all@.map_values(|e: &Expr| *e) =~= before + as_written(meaning::conjuncts(*node))); }
        }
    }
}

/// What a condition says, and whether it says the opposite of it: it is read through `not`,
/// `== true` and the like.
#[verus_spec(r =>
    ensures
        (*r.0, r.1) == bare(*e),
    decreases *e,
)]
fn bare_of(e: &Expr) -> (&Expr, bool) {
    match &e.says {
        Says::Not(of) => {
            let (core, negated) = bare_of(of);
            (core, !negated)
        }
        Says::Compare(left, sign, right) if matches!(sign, Sign::Eq | Sign::Ne) => {
            let differs = matches!(sign, Sign::Ne);
            match (&left.says, &right.says) {
                (_, Says::Bool(truth)) if calls_function(left) => {
                    let (core, negated) = bare_of(left);
                    (core, negated != (differs == *truth))
                }
                (Says::Bool(truth), _) if calls_function(right) => {
                    let (core, negated) = bare_of(right);
                    (core, negated != (differs == *truth))
                }
                _ => (e, false),
            }
        }
        _ => (e, false),
    }
}

/// Whether an expression is something Elasticsearch calls a function.
#[verus_spec(r =>
    ensures
        r == is_function(*e),
)]
fn calls_function(e: &Expr) -> bool {
    !matches!(
        e.says,
        Says::Field { .. }
            | Says::Unnamed(_)
            | Says::Bool(_)
            | Says::Text(_)
            | Says::Number(_)
            | Says::Null
    )
}

/// The condition that `== true` and the like stand beside, and whether it is to hold.
// unproved(pending #5241)
pub(super) fn beside_truth<'e>(
    left: &'e Expr,
    sign: Sign,
    right: &'e Expr,
) -> Option<(&'e Expr, bool)> {
    let (of, truth) = match (&left.says, &right.says) {
        (_, Says::Bool(truth)) => (left, *truth),
        (Says::Bool(truth), _) => (right, *truth),
        _ => return None,
    };
    match sign {
        Sign::Eq => Some((of, truth)),
        Sign::Ne => Some((of, !truth)),
        _ => None,
    }
}

/// Whether Elasticsearch asks a part of a step's condition of the other steps
/// too: one that reads nothing but their keys, and has no `or`.
// unproved(pending #5241)
pub(super) fn is_shared(part: &Expr, keys: &[&str]) -> bool {
    let fields = fields_in(part);
    !fields.is_empty()
        && !alternative(part)
        && fields.iter().all(|(name, _)| keys.contains(&name.as_str()))
}

/// Whether an `or` is left in a condition as Elasticsearch rewrites it.
// unproved(pending #5241)
pub(super) fn alternative(node: &Expr) -> bool {
    match &node.says {
        Says::Or(arms) => !is_one(arms),
        Says::Among { how, values, .. } if several(*how, values) => true,
        _ => node.parts().into_iter().any(alternative),
    }
}

/// Whether a list is one that Elasticsearch writes as an `or`: of `:`, `in~` and
/// `like~` any of two or more values, of `like` one with a wildcard too.
// unproved(pending #5241)
pub(super) fn several(how: How, values: &[Expr]) -> bool {
    differ(values)
        && match how {
            How::Is | How::InFold | How::LikeFold => true,
            How::Like => !values.iter().all(|value| is_exact(how, value)),
            _ => false,
        }
}

/// Whether some values are not one, written several times.
// unproved(pending #5241)
fn differ(values: &[Expr]) -> bool {
    values.iter().any(|value| !value.same(&values[0]))
}

/// Whether an `or` is one condition for Elasticsearch: an `in`, or one written twice.
// unproved(pending #5241)
pub(super) fn is_one(arms: &[Expr]) -> bool {
    is_one_in(arms) || (arms.iter().all(|arm| is_alike(arm, &arms[0])) && !alternative(&arms[0]))
}

/// Whether two arms are the same, where two operators that ask for the same are one.
// unproved(pending #5241)
fn is_alike(one: &Expr, other: &Expr) -> bool {
    match (folded(one), folded(other)) {
        (Some((of, value, not)), Some((other, same, neither))) => {
            not == neither && of.same(other) && value.same(same)
        }
        _ => one.same(other),
    }
}

/// What `of like~ value` compares, and whether it is negated, also where another operator
/// that asks for the same is written: `in~`, `regex~` of an exact pattern, and `:` of one
/// with a wildcard.
// unproved(pending #5241)
fn folded(node: &Expr) -> Option<(&Expr, &Expr, bool)> {
    let Says::Among {
        of,
        negated,
        how,
        values,
    } = &node.says
    else {
        return None;
    };
    let value = values.first().filter(|_| !differ(values))?;
    let like = match how {
        How::InFold | How::LikeFold => true,
        How::RegexFold => is_exact(How::Regex, value),
        How::Is => !is_exact(How::Like, value),
        _ => false,
    };
    like.then_some((&**of, value, *negated))
}

/// Whether the arms of an `or` are one `in`: each is never true or asks for values of
/// one expression, all of one kind.
// unproved(pending #5241)
pub(super) fn is_one_in(arms: &[Expr]) -> bool {
    let mut one = None;
    arms.iter().all(|arm| equates(arm, true, &mut one))
}

/// What an `in` is of, and a value it asks for.
type OneIn<'e> = Option<(&'e Expr, Literal)>;

/// Whether a condition, or where it is not to `hold` its negation, is never true or asks
/// for values of the one expression: with `==`, `in`, or `like` and `regex` of what only one
/// text matches.
// unproved(pending #5241)
fn equates<'e>(node: &'e Expr, hold: bool, one: &mut OneIn<'e>) -> bool {
    if settled(node) == Settled::Is(!hold) {
        return true;
    }
    match &node.says {
        Says::Not(of) => equates(of, !hold, one),
        Says::Or(arms) if hold => arms.iter().all(|arm| equates(arm, true, one)),
        Says::Compare(left, sign, right) => {
            if is_one_of(left, right, one) || is_one_of(right, left, one) {
                return *sign == if hold { Sign::Eq } else { Sign::Ne };
            }
            beside_truth(left, *sign, right)
                .is_some_and(|(of, truth)| equates(of, hold == truth, one))
        }
        Says::Among {
            of,
            negated,
            how,
            values,
        } if *negated != hold => {
            // Several patterns of `regex` are one pattern.
            !(*how == How::Regex && differ(values))
                && values
                    .iter()
                    // `null` in a list asks for nothing.
                    .filter(|value| values.len() == 1 || !matches!(value.says, Says::Null))
                    .all(|value| is_exact(*how, value) && is_one_of(of, value, one))
        }
        _ => false,
    }
}

/// Whether these are the expression and a value of the kind it is compared with elsewhere.
// unproved(pending #5241)
fn is_one_of<'e>(asked: &'e Expr, value: &Expr, one: &mut OneIn<'e>) -> bool {
    let (None, Some(value)) = (literal_of(asked), literal_of(value)) else {
        return false;
    };
    // `== true` beside a condition is no value.
    if matches!(value, Literal::Null | Literal::Bool(_))
        && !matches!(asked.says, Says::Field { .. })
    {
        return false;
    }
    let (of, like) = one.get_or_insert_with(|| (asked, value.clone()));
    of.same(asked) && value.is_like(like)
}

/// Whether an operator with this pattern asks for one text, as `==` does.
// unproved(pending #5241)
fn is_exact(how: How, pattern: &Expr) -> bool {
    match (how, &pattern.says) {
        (How::In, _) => true,
        (How::Like, Says::Text(text)) => !wild(text),
        (How::Regex, Says::Text(text)) => !text.contains([
            '.', '?', '+', '*', '|', '(', ')', '[', ']', '{', '}', '"', '\\', '#', '@', '&', '<',
            '>', '~',
        ]),
        _ => false,
    }
}

/// Whether the brackets name no category and ask alternatives alone.
#[verus_spec(r =>
    ensures
        r ==> (events matches Some(events) && events.category is None && events.condition is Some),
)]
pub(super) fn open_or(events: Option<&Events>) -> bool {
    let Some(events) = events else {
        return false;
    };
    let Some(condition) = &events.condition else {
        return false;
    };
    events.category.is_none() && bare_or(condition, true)
}

/// Whether Elasticsearch asks a condition, or where it is not to `hold` its negation, as
/// alternatives and nothing else.
// unproved(pending #5241): it claims nothing
#[verus_verify(external_body)]
pub(super) fn bare_or(node: &Expr, hold: bool) -> bool {
    match &node.says {
        Says::Not(of) => bare_or(of, !hold),
        Says::And(parts) | Says::Or(parts) => {
            let or = matches!(node.says, Says::Or(_)) == hold;
            // A part that is the same for every event, and decides nothing, goes.
            let gone = Settled::Is(hold != or);
            let left: Vec<&Expr> = parts.iter().filter(|p| settled(p) != gone).collect();
            match left.as_slice() {
                [] => false,
                [one] => bare_or(one, hold),
                _ if or => !(hold && is_one(parts)),
                all => {
                    leaves_or(all, hold) || {
                        // An optional field without a mapping may make a part one that goes.
                        let sure: Vec<&Expr> = parts.iter().filter(|p| !may_go(p, hold)).collect();
                        match sure.as_slice() {
                            [] => parts.iter().any(|part| bare_or(part, hold)),
                            [one] => bare_or(one, hold),
                            all => leaves_or(all, hold),
                        }
                    }
                }
            }
        }
        Says::Compare(left, sign, right) => {
            beside_truth(left, *sign, right).is_some_and(|(of, truth)| bare_or(of, hold == truth))
        }
        Says::Among {
            negated,
            how,
            values,
            ..
        } => *negated != hold && several(*how, values),
        _ => false,
    }
}

/// Whether a part of what is all asked may be true for every event, or false where it is
/// not to `hold`.
// unproved(pending #5241)
fn may_go(part: &Expr, hold: bool) -> bool {
    match settled(part) {
        Settled::Is(is) => is == hold,
        Settled::No => false,
        Settled::Unsure => match &part.says {
            Says::Not(of) => may_go(of, !hold),
            Says::And(parts) | Says::Or(parts) => {
                let unsure = parts.iter().filter(|p| settled(p) == Settled::Unsure);
                let or = matches!(part.says, Says::Or(_)) == hold;
                // What two such parts make together is not said by either.
                unsure.count() > 1
                    || (or && parts.iter().any(|part| may_go(part, hold)))
                    || parts.iter().all(|part| may_go(part, hold))
            }
            _ => may_hold_unread(part, hold),
        },
    }
}

/// Whether a condition, or where it is not to `hold` its negation, may be true for every
/// event where the field it compares has no mapping: of a field and a literal only `!=` is.
// unproved(pending #5241)
fn may_hold_unread(node: &Expr, hold: bool) -> bool {
    let field = |e: &Expr| matches!(e.says, Says::Field { .. });
    let literal = |e: &Expr| literal_of(e).is_some_and(|l| l != Literal::Null);
    match &node.says {
        Says::Compare(left, sign, right)
            if field(left) && literal(right) || literal(left) && field(right) =>
        {
            match sign {
                Sign::Ne => hold,
                Sign::Eq => !hold,
                _ => false,
            }
        }
        Says::Among { of, values, .. } if field(of) && values.iter().all(literal) => false,
        _ => true,
    }
}

/// Whether parts that are all asked leave alternatives: `(a or b) and (a or c)` is
/// `a or (b and c)` for Elasticsearch, which takes out what the parts share.
// unproved(pending #5241)
fn leaves_or(parts: &[&Expr], hold: bool) -> bool {
    let arms: Vec<Vec<Arm>> = parts.iter().map(|part| arms_of(part, hold)).collect();
    arms.iter().all(|arms| arms.len() > 1)
        && arms.iter().enumerate().any(|(n, one)| {
            let mut others = arms[n + 1..].iter().flatten();
            others.any(|other| one.iter().any(|arm| arm.may_be(other)))
        })
}

/// One alternative of a condition, by what it reads and compares with.
struct Arm {
    /// The fields.
    fields: BTreeSet<String>,
    /// The literals, or nothing where one is worked out.
    literals: Option<BTreeSet<String>>,
}

impl Arm {
    // unproved(pending #5241)
    fn of(nodes: &[&Expr]) -> Self {
        let mut arm = Self {
            fields: BTreeSet::new(),
            literals: Some(BTreeSet::new()),
        };
        for node in nodes {
            arm.read(node);
        }
        arm
    }

    // unproved(pending #5241)
    fn read(&mut self, node: &Expr) {
        match &node.says {
            Says::Field { name, .. } => {
                self.fields.insert(name.clone());
            }
            Says::Text(_) | Says::Number(_) => {
                // `01` is 1 and `1.50` is 1.5.
                let value = match literal_of(node) {
                    Some(Literal::Text(text)) => Some(text),
                    Some(Literal::Int(n)) => Some(n.to_string()),
                    Some(Literal::Real(x, _)) => Some(x.to_string()),
                    _ => None,
                };
                match (&mut self.literals, value) {
                    (Some(literals), Some(value)) => {
                        literals.insert(value);
                    }
                    _ => self.literals = None,
                }
            }
            // `a == 1 + 1` is `a == 2`.
            Says::Math(..) | Says::Signed { .. } | Says::Call { .. } | Says::Other(_) => {
                self.literals = None;
            }
            _ => {}
        }
        for part in node.parts() {
            self.read(part);
        }
    }

    /// Whether the two may be one condition for Elasticsearch, once it has left out what is
    /// always so and what another part says: then they read a field and a literal in common.
    // unproved(pending #5241)
    fn may_be(&self, other: &Self) -> bool {
        let one = match (&self.literals, &other.literals) {
            (Some(one), Some(two)) => one.is_empty() || two.is_empty() || !one.is_disjoint(two),
            _ => true,
        };
        one && !self.fields.is_disjoint(&other.fields)
    }
}

/// The alternatives of a condition, or of its negation; itself where it has none.
// unproved(pending #5241)
fn arms_of(node: &Expr, hold: bool) -> Vec<Arm> {
    match &node.says {
        Says::Not(of) => arms_of(of, !hold),
        Says::And(parts) | Says::Or(parts) => {
            let or = matches!(node.says, Says::Or(_)) == hold;
            if or || bare_or(node, hold) {
                parts.iter().flat_map(|part| arms_of(part, hold)).collect()
            } else {
                vec![Arm::of(&[node])]
            }
        }
        Says::Compare(left, sign, right) => match beside_truth(left, *sign, right) {
            Some((of, truth)) => arms_of(of, hold == truth),
            None => vec![Arm::of(&[node])],
        },
        Says::Among {
            of,
            negated,
            how,
            values,
        } if *negated != hold && several(*how, values) => {
            values.iter().map(|value| Arm::of(&[of, value])).collect()
        }
        _ => vec![Arm::of(&[node])],
    }
}

/// Whether the condition of a step is only its text.
#[verus_spec(r => ensures r == is_deep(*term))]
pub(super) fn too_deep(term: &Written) -> bool {
    let Some(events) = &term.events else {
        return false;
    };
    let Some(condition) = &events.condition else {
        return false;
    };
    matches!(condition.says, Says::Other(_))
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_eql::reading::{Asks, read};

    /// The condition of `any where …`.
    fn condition(condition: &str) -> Expr {
        let source = format!("any where {condition}");
        let Asks::Events(events) = read(&source).unwrap().unwrap().asks else {
            panic!("{source}");
        };
        events.condition.unwrap()
    }

    /// Whether a part is asked of the other steps, whose keys are `k` and `j`.
    fn asked(part: &str) -> bool {
        let keys = [Some("k".to_owned()), Some("j".to_owned())];
        asked_place(&condition(part), &keys).is_some()
    }

    #[test]
    fn a_part_is_asked_where_the_first_key_it_names_stands() {
        let keys = [Some("k".to_owned()), None, Some("j".to_owned())];
        let place = |part| asked_place(&condition(part), &keys);
        assert_eq!(place("k == \"x\""), Some(0));
        assert_eq!(place("concat(j, k) == \"qx\""), Some(2));
        assert_eq!(place("k == a"), None);
        assert_eq!(place("true"), None);
    }

    #[test]
    fn an_or_stays_in_a_part_where_the_meaning_says() {
        for part in [
            "\"a\" > k or k < \"a\"",
            "not startsWith(k, \"a\") or startsWith(k, \"a\") == false",
            "k in (null) or k == \"x\"",
            "k == 1 or k == 1 + 0",
            "k == 1 or k == -(1 + 0)",
            "stringContains(k : (\"a\", \"b\"), \"t\")",
            "length(k : (\"a\", \"b\")) == 1",
            "-(k : (\"a\", \"b\")) == 1",
            "k + length(k : (\"a\", \"b\")) == 1",
            "(k == 1 or k > 2) in (true)",
            "k == (child of [x where other])",
        ] {
            assert!(asked(part), "{part}");
        }
        for part in [
            "k in~ (\"x*\") or k like~ \"x*\"",
            "not (k == 1 and (concat(\"a\") == \"x\" or concat(\"a\") == \"y\"))",
            "k : 1",
            "k : (1, 1)",
            "k like~ (1, 1)",
            "k : (null, null) or k == \"x\"",
            "k in~ (1, 1) or k like~ (1, 1)",
        ] {
            assert!(!asked(part), "{part}");
        }
    }

    #[test]
    fn a_branch_written_never_to_be_true_is_left_out() {
        assert!(asked("k == \"x\" or false"));
        assert!(asked("k == \"x\" or 1 == 2"));
        assert!(asked("k == \"x\" or (k == \"y\" and 1 == 2)"));
        assert!(asked("k == \"x\" or not (\"a\" == \"a\")"));
        assert!(asked("k == \"x\" or not (k == \"y\" or true)"));
        assert!(asked("not (k == \"x\" or not (k == \"y\" or true))"));
        assert!(!asked("k == \"x\" or 1 == 1"));
        assert!(asked("k == \"x\" or (k == \"y\" and false)"));
        assert!(asked("k == \"x\" or (not true and k == \"y\")"));
        assert!(!asked("k == \"x\" or true"));
        assert!(!asked("k == \"x\" or (k == \"y\" and k == \"z\")"));
    }
}

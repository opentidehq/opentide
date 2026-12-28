//! The parts of a step's condition, as Elasticsearch's planner takes them apart: those it
//! asks of other steps too, and the alternatives it may lose.
//!
//! Verus: pending #5241
use std::collections::BTreeSet;

use opentide_eql::reading::{Events, Expr, How, Says, Sign, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::condition::{Settled, fields_in, literal_of, settled};
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{bare, fields_of, is_asked, is_rewritten_part, parts_of, place};
use super::value::{Literal, wild};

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

} // verus!
/// The parts of a step's condition that `and` joins, each as written.
// unproved(pending #5241)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.len() == parts_of(*term).len(),
        forall|i: int| 0 <= i < r@.len() ==> *#[trigger] r@[i] == parts_of(*term)[i].2,
)]
pub(super) fn conjuncts(term: &Written) -> Vec<&Expr> {
    let mut all = Vec::new();
    if let Some(condition) = term.events.as_ref().and_then(|e| e.condition.as_ref()) {
        gather_conjuncts(condition, &mut all);
    }
    all
}

/// The place of the key that a part of a step's condition names first, where the other steps
/// are asked the part too: it names keys alone and has no `or`.
// unproved(pending #5241)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        ({
            let (core, keys) = (bare(*part).0, named(names@));
            (forall|i: int| 0 <= i < names@.len() ==> #[trigger] names@[i] is Some)
                && !is_rewritten_part(core, keys) ==> {
                &&& r is Some <==> is_asked(core, keys)
                &&& r matches Some(p) ==> p < names@.len() && p == place(keys, fields_of(core)[0])
            }
        }),
)]
pub(super) fn asked_place(part: &Expr, names: &[Option<String>]) -> Option<usize> {
    let place_of = |name: &String| names.iter().position(|n| n.as_ref() == Some(name));
    let fields = fields_in(part);
    // What has an `or` is asked of its own step only.
    if alternative(part) || fields.iter().any(|(name, _)| place_of(name).is_none()) {
        return None;
    }
    place_of(&fields.first()?.0)
}

/// Whether two expressions are written alike, wherever each stands.
// unproved(pending #5241)
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == super::written::is_written_as(*one, *other))]
pub(super) fn is_same(one: &Expr, other: &Expr) -> bool {
    one.same(other)
}

/// Adds the parts of a condition that `and` joins, also those of a part, each as written.
// unproved(pending #5241)
pub(super) fn gather_conjuncts<'e>(node: &'e Expr, all: &mut Vec<&'e Expr>) {
    if let Says::And(parts) = &unwrapped(node).says {
        for part in parts {
            gather_conjuncts(part, all);
        }
    } else {
        all.push(node);
    }
}

/// What a condition is without the `== true` and the like that stand beside it, and
/// without a `not` of a `not`.
// unproved(pending #5241)
pub(super) fn unwrapped(node: &Expr) -> &Expr {
    let (mut same, mut at, mut holds) = (node, node, true);
    loop {
        let (of, truth) = match &at.says {
            Says::Not(of) => (&**of, false),
            Says::Compare(left, sign, right) => match beside_truth(left, *sign, right) {
                Some(inner) => inner,
                None => return same,
            },
            _ => return same,
        };
        at = of;
        holds = holds == truth;
        if holds {
            same = at;
        }
    }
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
// unproved(pending #5241)
pub(super) fn open_or(events: Option<&Events>) -> bool {
    events.is_some_and(|events| {
        events.category.is_none() && events.condition.as_ref().is_some_and(|c| bare_or(c, true))
    })
}

/// Whether Elasticsearch asks a condition, or where it is not to `hold` its negation, as
/// alternatives and nothing else.
// unproved(pending #5241)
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
// unproved(pending #5241)
pub(super) fn too_deep(term: &Written) -> bool {
    let condition = term.events.as_ref().and_then(|e| e.condition.as_ref());
    condition.is_some_and(|c| matches!(c.says, Says::Other(_)))
}

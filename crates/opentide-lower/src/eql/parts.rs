//! The parts of a step's condition, as Elasticsearch's planner takes them apart: those it
//! asks of other steps too, and the alternatives it may lose.
//!
//! Verus: pending #5241
use std::collections::BTreeSet;

use opentide_eql::reading::{Events, Expr, How, Says, Sign, Term as Written};

use super::condition::{Settled, fields_in, literal_of, settled};
use super::value::{Literal, wild};

/// The parts of a step's condition that `and` joins.
// unproved(pending #5241)
pub(super) fn conjuncts(events: Option<&Events>) -> Vec<&Expr> {
    let mut all = Vec::new();
    if let Some(condition) = events.and_then(|e| e.condition.as_ref()) {
        gather_conjuncts(condition, &mut all);
    }
    all
}

/// Adds the parts of a condition that `and` joins, also those of a part.
// unproved(pending #5241)
pub(super) fn gather_conjuncts<'e>(node: &'e Expr, all: &mut Vec<&'e Expr>) {
    let node = unwrapped(node);
    if let Says::And(parts) = &node.says {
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
        Says::Or(arms) => !is_one_in(arms),
        Says::Among { how, values, .. } if several(*how, values) => true,
        _ => node.parts().into_iter().any(alternative),
    }
}

/// Whether a list is one that Elasticsearch writes as an `or`: of `:`, `in~` and
/// `like~` any of two or more, of `like` one with a wildcard.
// unproved(pending #5241)
pub(super) fn several(how: How, values: &[Expr]) -> bool {
    values.len() > 1
        && match how {
            How::Is | How::InFold | How::LikeFold => true,
            How::Like => values
                .iter()
                .any(|v| matches!(&v.says, Says::Text(text) if wild(text))),
            _ => false,
        }
}

/// Whether the arms of an `or` are one `in`: each is never true or an equality of
/// one field.
// unproved(pending #5241)
pub(super) fn is_one_in(arms: &[Expr]) -> bool {
    let mut field = None;
    for arm in arms {
        if settled(arm) == Settled::Is(false) {
            continue;
        }
        let Some(name) = equated(arm) else {
            return false;
        };
        if *field.get_or_insert(name) != name {
            return false;
        }
    }
    true
}

/// The field that `name == literal` or `name in (...)` compares, and whether it is `?name`:
/// Elasticsearch takes `name` and `?name` for two.
// unproved(pending #5241)
pub(super) fn equated(node: &Expr) -> Option<(&str, bool)> {
    let literal = |e: &Expr| literal_of(e).is_some_and(|l| l != Literal::Null);
    match &node.says {
        Says::Compare(left, Sign::Eq, right) => match (&left.says, &right.says) {
            (Says::Field { name, optional }, _) if literal(right) => Some((name, *optional)),
            (_, Says::Field { name, optional }) if literal(left) => Some((name, *optional)),
            _ => None,
        },
        Says::Among {
            of,
            negated: false,
            how: How::In,
            ..
        } => match &of.says {
            Says::Field { name, optional } => Some((name, *optional)),
            _ => None,
        },
        _ => None,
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
                _ if or => !(hold && is_one_in(parts)),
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

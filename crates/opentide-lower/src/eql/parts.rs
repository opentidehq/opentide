//! The parts of a step's condition, as Elasticsearch's planner takes them apart: those it
//! asks of other steps too, and the alternatives it may lose.
//!
//! Verus: pending #5241

use opentide_eql::reading::{Events, Expr, How, Says, Sign};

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

/// The field that `name == literal` or `name in (...)` compares.
// unproved(pending #5241)
pub(super) fn equated(node: &Expr) -> Option<&str> {
    let literal = |e: &Expr| literal_of(e).is_some_and(|l| l != Literal::Null);
    match &node.says {
        Says::Compare(left, Sign::Eq, right) => match (&left.says, &right.says) {
            (Says::Field { name, .. }, _) if literal(right) => Some(name),
            (_, Says::Field { name, .. }) if literal(left) => Some(name),
            _ => None,
        },
        Says::Among {
            of,
            negated: false,
            how: How::In,
            ..
        } => match &of.says {
            Says::Field { name, .. } => Some(name),
            _ => None,
        },
        _ => None,
    }
}

/// Whether the brackets name no category and ask alternatives alone.
// unproved(pending #5241)
pub(super) fn open_or(events: Option<&Events>) -> bool {
    events.is_some_and(|events| {
        events.category.is_none() && events.condition.as_ref().is_some_and(bare_or)
    })
}

/// Whether Elasticsearch asks a condition as alternatives and nothing else.
// unproved(pending #5241)
pub(super) fn bare_or(node: &Expr) -> bool {
    match &node.says {
        Says::Or(_) => alternative(node),
        // A part that is always true goes, and what each of the others allows may be
        // taken out of them.
        Says::And(parts) => {
            let mut left = parts.iter().filter(|p| settled(p) == Settled::No);
            left.next().is_some_and(bare_or) && left.all(bare_or)
        }
        Says::Not(of) => negated_or(of),
        Says::Compare(left, sign, right) => match beside_truth(left, *sign, right) {
            Some((of, true)) => bare_or(of),
            Some((of, false)) => negated_or(of),
            None => false,
        },
        Says::Among {
            negated: false,
            how,
            values,
            ..
        } => several(*how, values),
        _ => false,
    }
}

/// The same for `not` of an expression.
// unproved(pending #5241)
pub(super) fn negated_or(node: &Expr) -> bool {
    match &node.says {
        Says::And(parts) => {
            let left = parts.iter().filter(|p| settled(p) != Settled::Is(true));
            left.count() > 1
        }
        Says::Not(of) => bare_or(of),
        Says::Compare(left, sign, right) => match beside_truth(left, *sign, right) {
            Some((of, true)) => negated_or(of),
            Some((of, false)) => bare_or(of),
            None => false,
        },
        Says::Among {
            negated: true,
            how,
            values,
            ..
        } => several(*how, values),
        _ => false,
    }
}

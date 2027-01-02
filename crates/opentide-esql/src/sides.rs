//! The sides of an `AND` or an `OR` that Elasticsearch drops before it reads a row.
//!
//! A boolean column can hold a list, and an `AND` or an `OR` of a list is null, whatever its
//! other side is. So there it matters which two sides the engine works out at a time, and
//! which it drops first: a repeated side, one that another holds, `true` in an `AND` and
//! `false` in an `OR` (`BooleanSimplification.java`). Measured on Elasticsearch 9.5.6.
//!
//! Verus: out of scope (rule 5): which sides go, and how the rest is put together, mirrors
//! Elasticsearch's optimizer

use std::cmp::Ordering;

use crate::SyntaxNode;
use crate::syntax::SyntaxKind as K;

/// How often the rules run at most. Every round of a query that was measured is the last or
/// the one before it.
const ROUNDS: usize = 8;

/// An `AND` or an `OR` of two sides, as the query's parentheses put them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Sides {
    /// A side that is none of both, by its number. Two of one number say the same.
    One(usize),
    /// `NOT n IS NULL`, by the number of `n IS NOT NULL`, which says the same: the engine takes
    /// a repetition of the two for one test, and looks for what one of them says in the other.
    Denied(usize),
    /// `true` or `false`.
    Constant(bool),
    /// A `NOT` before an `AND`, an `OR` or another `NOT`.
    Not(Box<Self>),
    /// An `AND` of two sides, or with `false` an `OR`.
    Two(bool, Box<Self>, Box<Self>),
    /// Two sides that the engine made one: what that one is, the number of one of them that is
    /// that too, whether the two are both asked for, and the two.
    Taken(Kind, usize, bool, Box<Self>, Box<Self>),
}

/// What a side is to the others of its chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    /// It is null whatever the row is.
    Null,
    /// A comparison with a constant: of what, by its number, and how.
    Compared(usize, Against),
    /// `x IN (1, 2)` of constants: of what.
    Among(usize),
    /// `n IS NULL`, and with `false` `n IS NOT NULL`: of which column, by its number.
    IsNull(usize, bool),
    /// It reads no column: the translation works it out, and it can be what the engine drops.
    Literal,
    /// Any other.
    Other,
}

/// How a side is compared with a constant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Against {
    /// `==`.
    Same,
    /// `!=`.
    Different,
    /// `>`, and with `true` `>=`.
    Above(bool),
    /// `<`, and with `true` `<=`.
    Below(bool),
}

/// What the sides are, by their numbers.
pub(crate) trait Told {
    /// What a side is.
    fn kind(&self, side: usize) -> Kind;
    /// How the constant of a comparison stands to that of another one of the same thing; none
    /// where that is not known.
    fn order(&self, side: usize, other: usize) -> Option<Ordering>;
    /// A side where the column of a number is null; none for one that does not read it.
    fn of_null(&mut self, side: usize, column: usize) -> Option<usize>;
}

impl Sides {
    /// What the engine makes of the sides before it reads a row. In the condition of a
    /// `WHERE` it also drops each null side of an `OR` (`PruneFilters.java`).
    pub(crate) fn simplified(&self, told: &mut dyn Told, is_where: bool) -> Self {
        let mut of = self.without_dropped();
        // The rules run until nothing changes, and each round leaves fewer sides or none
        // that the next one takes together.
        for _ in 0..ROUNDS {
            let next = of.taken_together(told).without_dropped();
            if next == of {
                break;
            }
            of = next;
        }
        if is_where {
            return of.without_nulls(told).without_dropped();
        }
        of
    }

    /// The sides with those that are one taken together. Where the engine finds such two, it
    /// puts the whole chain together anew: two and two, and in another order.
    fn taken_together(&self, told: &mut dyn Told) -> Self {
        let and = match self {
            Self::Two(and, ..) => and,
            Self::Not(of) => return Self::Not(Box::new(of.taken_together(told))),
            _ => return self.clone(),
        };
        let of = self.each_side(*and, &mut |side| side.taken_together(told));
        let sides: Vec<Self> = of.split(*and).into_iter().cloned().collect();
        let mut anew = Self::beside_a_value(*and, &sides, told);
        for rule in [Self::beside_nulls, Self::by_bounds] {
            let next = rule(*and, anew.as_ref().unwrap_or(&sides), told);
            anew = next.or(anew);
        }
        let together = anew.and_then(|sides| Self::plain_pairs(*and, sides));
        together.unwrap_or(of).by_values(told)
    }

    /// Several sides two and two, with nothing dropped. None of none.
    fn plain_pairs(and: bool, of: Vec<Self>) -> Option<Self> {
        Self::in_pairs(and, of, &|and, left, right| {
            Self::Two(and, Box::new(left), Box::new(right))
        })
    }

    /// Two sides that the engine makes one, which is what `this` is.
    fn taken(and: bool, kind: Kind, this: Self, other: Self) -> Self {
        match &this {
            Self::One(n) | Self::Taken(_, n, ..) if this != other => {
                Self::Taken(kind, *n, and, Box::new(this.clone()), Box::new(other))
            }
            _ => this,
        }
    }

    /// The same chain with another side for each.
    fn each_side(&self, and: bool, other: &mut dyn FnMut(&Self) -> Self) -> Self {
        match self {
            Self::Two(of, left, right) if *of == and => Self::Two(
                and,
                Box::new(left.each_side(and, other)),
                Box::new(right.each_side(and, other)),
            ),
            _ => other(self),
        }
    }

    /// The sides of an `AND` beside `n IS NULL`, where `n` is null in each other one, and
    /// beside `n IS NOT NULL` (`PropagateNullable.java`). None where no other reads `n`.
    fn beside_nulls(and: bool, sides: &[Self], told: &mut dyn Told) -> Option<Vec<Self>> {
        if !and {
            return None;
        }
        let columns = |of: bool| -> Vec<usize> {
            let columns = sides.iter().filter_map(|side| match side {
                Self::One(n) => match told.kind(*n) {
                    Kind::IsNull(column, is_null) if is_null == of => Some(column),
                    _ => None,
                },
                _ => None,
            });
            columns.collect()
        };
        let (nulls, values) = (columns(true), columns(false));
        if nulls.iter().any(|column| values.contains(column)) {
            return Some(vec![Self::Constant(false)]);
        }
        let mut of = sides.to_vec();
        let mut is_new = false;
        // `n IS NOT NULL` settles `NOT n IS NULL`, and is settled by it: no test of `n` is left.
        for side in &mut of {
            if let Self::One(n) = side
                && matches!(told.kind(*n), Kind::IsNull(..))
                && sides.contains(&Self::Denied(*n))
            {
                *side = Self::Constant(true);
                is_new = true;
            }
        }
        for (columns, is_null) in [(nulls, true), (values, false)] {
            for column in columns {
                for side in &mut of {
                    let is_test =
                        matches!(side, Self::One(n) if matches!(told.kind(*n), Kind::IsNull(..)));
                    if !is_test && let Some(next) = side.where_null(column, is_null, told) {
                        *side = next;
                        is_new = true;
                    }
                }
            }
        }
        is_new.then_some(of)
    }

    /// A side where a column is null, or is not. None where that changes nothing.
    fn where_null(&self, column: usize, is_null: bool, told: &mut dyn Told) -> Option<Self> {
        match self {
            Self::One(n) => match told.kind(*n) {
                Kind::IsNull(of, asks) if of == column => Some(Self::Constant(asks == is_null)),
                _ if is_null => told.of_null(*n, column).map(Self::One),
                _ => None,
            },
            Self::Denied(n) => match told.kind(*n) {
                Kind::IsNull(of, asks) if of == column => Some(Self::Constant(asks == is_null)),
                _ => None,
            },
            Self::Constant(_) => None,
            Self::Not(of) => {
                let of = of.where_null(column, is_null, told)?;
                Some(Self::Not(Box::new(of)))
            }
            Self::Two(and, left, right) | Self::Taken(_, _, and, left, right) => {
                let (one, two) = (
                    left.where_null(column, is_null, told),
                    right.where_null(column, is_null, told),
                );
                (one.is_some() || two.is_some()).then(|| {
                    Self::Two(
                        *and,
                        one.map_or_else(|| left.clone(), Box::new),
                        two.map_or_else(|| right.clone(), Box::new),
                    )
                })
            }
        }
    }

    /// What a side is.
    fn kind(&self, told: &dyn Told) -> Kind {
        match self {
            Self::One(n) | Self::Denied(n) => told.kind(*n),
            Self::Taken(kind, ..) => *kind,
            _ => Kind::Other,
        }
    }

    /// How the constant of a comparison stands to that of another.
    fn order(&self, other: &Self, told: &dyn Told) -> Option<Ordering> {
        match (self, other) {
            (
                Self::One(one) | Self::Taken(_, one, ..),
                Self::One(two) | Self::Taken(_, two, ..),
            ) => told.order(*one, *two),
            _ => None,
        }
    }

    /// The numbers of the sides that are left.
    pub(crate) fn numbers(&self, out: &mut Vec<usize>) {
        match self {
            Self::One(n) | Self::Denied(n) => out.push(*n),
            Self::Constant(_) => {}
            Self::Not(of) => of.numbers(out),
            Self::Two(_, left, right) | Self::Taken(_, _, _, left, right) => {
                left.numbers(out);
                right.numbers(out);
            }
        }
    }

    /// The sides without each that `n == 1` settles: `n > 0` in an `AND`, and in an `OR`
    /// `n == 1` itself beside `n > 0`. The comparisons with a constant come last then, `==`
    /// before `!=` before the bounds (`PropagateEquals.java`). None where there is no such.
    fn beside_a_value(and: bool, sides: &[Self], told: &dyn Told) -> Option<Vec<Self>> {
        let kinds: Vec<Kind> = sides.iter().map(|side| side.kind(told)).collect();
        let settled = |value: usize, other: usize| {
            let (Kind::Compared(of, Against::Same), Kind::Compared(to, how)) =
                (kinds[value], kinds[other])
            else {
                return false;
            };
            let order = (of == to).then(|| sides[value].order(&sides[other], told));
            order.flatten().is_some_and(|order| match how {
                // Beside `n != 1` the engine keeps `n == 2`.
                Against::Same | Against::Different => false,
                // `n == 1 OR n > 1` is `n >= 1`.
                Against::Above(with) => order.is_gt() || order.is_eq() && (with || !and),
                Against::Below(with) => order.is_lt() || order.is_eq() && (with || !and),
            })
        };
        let count = sides.len();
        let excludes = |value: usize, other: usize| {
            let (Kind::Compared(of, Against::Same), Kind::Compared(to, how)) =
                (kinds[value], kinds[other])
            else {
                return false;
            };
            let order = (of == to).then(|| sides[value].order(&sides[other], told));
            order.flatten().is_some_and(|order| match how {
                Against::Same => order.is_ne(),
                Against::Different => false,
                Against::Above(with) => order.is_lt() || order.is_eq() && !with,
                Against::Below(with) => order.is_gt() || order.is_eq() && !with,
            })
        };
        if and && (0..count).any(|value| (0..count).any(|other| excludes(value, other))) {
            return Some(vec![Self::Constant(false)]);
        }
        let pair = (0..count).find_map(|value| {
            let other = (0..count).find(|other| settled(value, *other))?;
            Some(if and { (value, other) } else { (other, value) })
        });
        // The one that stays keeps the other, which changes nothing of what it is.
        let (stays, goes) = pair?;
        let mut out: Vec<(u8, Self)> = Vec::with_capacity(count);
        for (n, side) in sides.iter().enumerate() {
            let place = match kinds[n] {
                Kind::Compared(_, Against::Same) => 1,
                Kind::Compared(_, Against::Different) => 2,
                Kind::Compared(..) => 3,
                _ => 0,
            };
            if n == stays {
                // `n == 1 OR n > 1` is `n >= 1`, and an `AND` keeps the `==`.
                let is_same = side.order(&sides[goes], told).is_some_and(Ordering::is_eq);
                let kind = match kinds[n] {
                    Kind::Compared(of, Against::Above(false)) if is_same => {
                        Kind::Compared(of, Against::Above(true))
                    }
                    Kind::Compared(of, Against::Below(false)) if is_same => {
                        Kind::Compared(of, Against::Below(true))
                    }
                    kind => kind,
                };
                let both = Self::taken(and, kind, side.clone(), sides[goes].clone());
                out.push((place, both));
            } else if n != goes {
                out.push((place, side.clone()));
            }
        }
        out.sort_by_key(|(place, _)| *place);
        Some(out.into_iter().map(|(_, side)| side).collect())
    }

    /// The sides of which two are bounds of one thing on one side of it, as `n > 1` and `n >=
    /// 3`: the comparisons with a constant come last, in an `AND` only the bounds
    /// (`CombineBinaryComparisons.java`). None without such two.
    fn by_bounds(and: bool, sides: &[Self], told: &mut dyn Told) -> Option<Vec<Self>> {
        let (mut others, mut compared) = (Vec::new(), Vec::<(Kind, Self)>::new());
        let mut is_new = false;
        for side in sides {
            let of = match side.kind(told) {
                Kind::Compared(of, Against::Above(_)) => Kind::Compared(of, Against::Above(true)),
                Kind::Compared(of, Against::Below(_)) => Kind::Compared(of, Against::Below(true)),
                of @ Kind::Compared(..) if !and => of,
                _ => {
                    others.push(side.clone());
                    continue;
                }
            };
            let is_bound = !matches!(of, Kind::Compared(_, Against::Same | Against::Different));
            match compared
                .iter_mut()
                .find(|(other, _)| is_bound && *other == of)
            {
                Some((_, all)) => {
                    let (stays, goes) = if all.is_behind(side, and, told) {
                        (side, &*all)
                    } else {
                        (&*all, side)
                    };
                    *all = Self::taken(and, stays.kind(told), stays.clone(), goes.clone());
                    is_new = true;
                }
                None => compared.push((of, side.clone())),
            }
        }
        others.extend(compared.into_iter().map(|(_, side)| side));
        is_new.then_some(others)
    }

    /// Whether another bound on the same side is the one that the engine keeps of the two: the
    /// closer one in an `AND`, and in an `OR` the wider.
    fn is_behind(&self, other: &Self, and: bool, told: &dyn Told) -> bool {
        let (Kind::Compared(_, mine), Kind::Compared(_, its)) = (self.kind(told), other.kind(told))
        else {
            return false;
        };
        let Some(order) = self.order(other, told) else {
            return false;
        };
        match (mine, its) {
            (Against::Above(mine), Against::Above(its)) => match order {
                Ordering::Equal => mine == and && its != and,
                _ => order.is_lt() == and,
            },
            (Against::Below(mine), Against::Below(its)) => match order {
                Ordering::Equal => mine == and && its != and,
                _ => order.is_gt() == and,
            },
            _ => false,
        }
    }

    /// The sides with one test for each thing that an `OR` compares with several values, as
    /// `n == 1` and `n IN (2, 3)`: these come last (`CombineDisjunctions.java`). The engine
    /// looks at the innermost two first, and leaves an `OR` as it is that has one test of each.
    fn by_values(&self, told: &dyn Told) -> Self {
        let (and, left, right) = match self {
            Self::Two(and, left, right) => (and, left, right),
            Self::Not(of) => return Self::Not(Box::new(of.by_values(told))),
            _ => return self.clone(),
        };
        let of = Self::Two(
            *and,
            Box::new(left.by_values(told)),
            Box::new(right.by_values(told)),
        );
        if *and {
            return of;
        }
        let (mut others, mut values) = (Vec::new(), Vec::<(usize, Self)>::new());
        let mut is_new = false;
        for side in of.split(false) {
            let (Kind::Compared(thing, Against::Same) | Kind::Among(thing)) = side.kind(told)
            else {
                others.push(side.clone());
                continue;
            };
            match values.iter_mut().find(|(other, _)| *other == thing) {
                Some((_, all)) => {
                    let kind = Kind::Among(thing);
                    *all = Self::taken(false, kind, all.clone(), side.clone());
                    is_new = true;
                }
                None => values.push((thing, side.clone())),
            }
        }
        others.extend(values.into_iter().map(|(_, side)| side));
        let anew = is_new.then(|| Self::plain_pairs(false, others)).flatten();
        anew.unwrap_or(of)
    }

    /// The sides of a condition of a `WHERE` without the null ones of an `OR`. An `AND` with a
    /// null side keeps no row, and is that side; the `NOT` of a null is the null.
    fn without_nulls(&self, told: &dyn Told) -> Self {
        let is_null = |side: &Self| matches!(side, Self::One(n) if told.kind(*n) == Kind::Null);
        let (and, left, right) = match self {
            Self::Two(and, left, right) => (and, left, right),
            Self::Not(of) => {
                let of = of.without_nulls(told);
                return if is_null(&of) {
                    of
                } else {
                    Self::Not(Box::new(of))
                };
            }
            _ => return self.clone(),
        };
        let (left, right) = (left.without_nulls(told), right.without_nulls(told));
        match (is_null(&left), is_null(&right)) {
            (true, _) if *and && !right.has_literal(told) => left,
            (_, true) if *and && !left.has_literal(told) => right,
            (true, _) if !*and && !right.has_literal(told) => right,
            (_, true) if !*and && !left.has_literal(told) => left,
            _ => Self::Two(*and, Box::new(left), Box::new(right)),
        }
    }

    /// Whether a side is only of literals, as `1 == 2`.
    fn has_literal(&self, told: &dyn Told) -> bool {
        let mut sides = Vec::new();
        self.numbers(&mut sides);
        sides.iter().any(|n| told.kind(*n) == Kind::Literal)
    }

    /// What is left once the engine dropped what it drops, from the innermost two on.
    fn without_dropped(&self) -> Self {
        match self {
            Self::Two(and, left, right) => {
                Self::join(*and, left.without_dropped(), right.without_dropped())
            }
            Self::Not(of) => match of.without_dropped() {
                Self::Constant(of) => Self::Constant(!of),
                Self::Not(of) => *of,
                of => Self::Not(Box::new(of)),
            },
            _ => self.clone(),
        }
    }

    /// Whether no side on the right of a chain is one of the same connective in parentheses.
    pub(crate) fn is_flat(&self) -> bool {
        match self {
            Self::Two(and, left, right) => {
                !matches!(&**right, Self::Two(of, ..) if of == and)
                    && left.is_flat()
                    && right.is_flat()
            }
            Self::Not(of) => of.is_flat(),
            _ => true,
        }
    }

    /// Two sides, and what the engine drops of them.
    fn join(and: bool, left: Self, right: Self) -> Self {
        for (this, other) in [(&left, &right), (&right, &left)] {
            if *this == Self::Constant(and) {
                return other.clone();
            }
        }
        if left == Self::Constant(!and) || right == Self::Constant(!and) {
            return Self::Constant(!and);
        }
        if left.says_as(&right) {
            return left;
        }
        // `(a OR b) AND (a OR c)` is `a OR (b AND c)`, and `(a OR b) AND a` is `a`.
        let (lefts, rights) = (left.split(!and), right.split(!and));
        let is_in = |side: &Self, of: &[&Self]| of.iter().any(|other| other.says_as(side));
        let common: Vec<Self> = lefts
            .iter()
            .copied()
            .filter(|s| is_in(s, &rights))
            .cloned()
            .collect();
        if common.is_empty() {
            return Self::Two(and, Box::new(left), Box::new(right));
        }
        let others = |of: &[&Self]| -> Vec<Self> {
            let others = of.iter().filter(|s| !common.iter().any(|c| c.says_as(s)));
            others.map(|s| (*s).clone()).collect()
        };
        let (more_left, more_right) = (others(&lefts), others(&rights));
        let rest = match (
            Self::all_of(!and, more_left),
            Self::all_of(!and, more_right),
        ) {
            (Some(left), Some(right)) => Some(Self::join(and, left, right)),
            _ => None,
        };
        let mut kept = common;
        kept.extend(rest);
        Self::all_of(!and, kept).unwrap_or(Self::Constant(and))
    }

    /// The sides that are one now by this connective, or the one that it is: an `AND` that is
    /// one side of an `OR` stays one. No list is among them.
    fn taken_sides(&self, and: bool) -> Vec<&Self> {
        match self {
            Self::Taken(_, _, of, ..) if *of == and => self.chain(),
            _ => vec![self],
        }
    }

    /// The sides of a chain that the engine works out from the left; one that stands in
    /// parentheses on the right is one side.
    pub(crate) fn chain(&self) -> Vec<&Self> {
        let and = match self {
            Self::Two(and, ..) => and,
            Self::Taken(_, _, and, left, right) => {
                let mut out = left.taken_sides(*and);
                out.extend(right.taken_sides(*and));
                return out;
            }
            _ => return vec![self],
        };
        let (mut out, mut first) = (Vec::new(), self);
        while let Self::Two(of, left, right) = first
            && of == and
        {
            out.push(&**right);
            first = left;
        }
        out.push(first);
        out.reverse();
        out
    }

    /// The sides of a chain of one connective, whatever its parentheses.
    fn split(&self, and: bool) -> Vec<&Self> {
        let mut out = Vec::new();
        let mut stack = vec![self];
        while let Some(side) = stack.pop() {
            match side {
                Self::Two(of, left, right) if *of == and => stack.extend([&**right, &**left]),
                _ => out.push(side),
            }
        }
        out
    }

    /// Several sides as the engine puts them together: two and two, and again. None of none.
    fn all_of(and: bool, of: Vec<Self>) -> Option<Self> {
        Self::in_pairs(and, of, &Self::join)
    }

    /// Several sides put together two and two, and again. None of none.
    fn in_pairs(
        and: bool,
        mut of: Vec<Self>,
        join: &dyn Fn(bool, Self, Self) -> Self,
    ) -> Option<Self> {
        while of.len() > 1 {
            let mut pairs = Vec::with_capacity(of.len().div_ceil(2));
            let mut sides = of.into_iter();
            while let Some(left) = sides.next() {
                pairs.push(match sides.next() {
                    Some(right) => join(and, left, right),
                    None => left,
                });
            }
            of = pairs;
        }
        of.pop()
    }

    /// Whether two say the same, the two sides of a connective in either order.
    fn says_as(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Not(of), Self::Not(other)) => of.says_as(other),
            (Self::One(n), Self::Denied(other)) | (Self::Denied(n), Self::One(other)) => n == other,
            (Self::Two(a, left, right), Self::Two(b, one, two)) => {
                a == b
                    && (left.says_as(one) && right.says_as(two)
                        || left.says_as(two) && right.says_as(one))
            }
            _ => self == other,
        }
    }
}

/// Whether the value of a side can be a list of booleans: a column, and a function that gives
/// back what it is given.
// unproved(library): it reads a `rowan` node
pub(crate) fn can_be_list(node: &SyntaxNode) -> bool {
    match node.kind() {
        K::QUALIFIED_NAME | K::INLINE_CAST => true,
        K::FUNCTION_CALL => {
            let text = node.text().to_string().to_ascii_lowercase();
            ["case", "coalesce", "to_boolean", "to_bool", "mv_"]
                .iter()
                .any(|name| text.starts_with(name))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use super::{Against, Kind, Sides, Told};

    /// `1` to `3` are `n == 1` to `n == 3`, `4` is `n > 1`, `5` `n IS NULL`, `6` a null,
    /// `9` `n != 1`, `16` is only of literals, `17` is `n > 2`, `18` `n >= 1`, `20` to `22` are
    /// `n < 0` to `n < 2`; any other is a column of its own. `10 + side` is that side where `n`
    /// is null.
    struct Of;

    impl Told for Of {
        fn kind(&self, side: usize) -> Kind {
            match side {
                1..=3 => Kind::Compared(0, Against::Same),
                4 | 17 => Kind::Compared(0, Against::Above(false)),
                18 => Kind::Compared(0, Against::Above(true)),
                20..=22 => Kind::Compared(0, Against::Below(false)),
                5 => Kind::IsNull(0, true),
                6 | 11..=14 => Kind::Null,
                9 => Kind::Compared(0, Against::Different),
                16 => Kind::Literal,
                _ => Kind::Other,
            }
        }
        fn order(&self, side: usize, other: usize) -> Option<Ordering> {
            let value = |side: usize| match side {
                4 | 9 | 18 | 21 => 1,
                17 | 22 => 2,
                20 => 0,
                _ => side,
            };
            Some(value(side).cmp(&value(other)))
        }
        fn of_null(&mut self, side: usize, _: usize) -> Option<usize> {
            (1..=4).contains(&side).then_some(side + 10)
        }
    }

    fn one(n: usize) -> Sides {
        Sides::One(n)
    }
    fn all(a: Sides, b: Sides) -> Sides {
        Sides::join(true, a, b)
    }
    fn any(a: Sides, b: Sides) -> Sides {
        Sides::join(false, a, b)
    }
    /// The sides, `&` for an `AND`, `|` for an `OR`, each two in parentheses.
    fn said(of: &Sides) -> String {
        match of {
            Sides::One(n) => n.to_string(),
            Sides::Denied(n) => format!("~{n}"),
            Sides::Constant(of) => of.to_string(),
            Sides::Not(of) => format!("!{}", said(of)),
            Sides::Two(and, a, b) => {
                format!("({} {} {})", said(a), if *and { '&' } else { '|' }, said(b))
            }
            Sides::Taken(_, _, and, a, b) => {
                format!("[{} {} {}]", said(a), if *and { '&' } else { '|' }, said(b))
            }
        }
    }

    #[test]
    fn sides_that_the_engine_drops_are_gone() {
        for (of, expected) in [
            (any(one(1), one(1)), "1"),
            (all(one(1), one(1)), "1"),
            (all(Sides::Constant(true), one(1)), "1"),
            (any(one(1), Sides::Constant(false)), "1"),
            (all(one(1), Sides::Constant(false)), "false"),
            (any(Sides::Constant(true), one(1)), "true"),
            (any(any(one(1), one(1)), one(2)), "(1 | 2)"),
            // The engine compares two sides at a time, so this one stays.
            (any(any(one(1), one(2)), one(1)), "((1 | 2) | 1)"),
            (any(one(1), any(one(2), one(1))), "(1 | (2 | 1))"),
            (any(all(one(1), one(2)), one(2)), "2"),
            (all(one(2), any(one(1), one(2))), "2"),
            (any(all(one(1), one(2)), all(one(2), one(1))), "(1 & 2)"),
            (
                any(all(one(1), one(2)), all(one(1), one(3))),
                "(1 & (2 | 3))",
            ),
            (
                all(any(one(1), one(2)), any(one(3), one(2))),
                "(2 | (1 & 3))",
            ),
            (any(all(one(1), one(2)), one(3)), "((1 & 2) | 3)"),
        ] {
            assert_eq!(said(&of), expected);
        }
    }
    /// A chain as the query writes it.
    fn chain(and: bool, of: &[usize]) -> Sides {
        let sides = of.iter().map(|n| one(*n));
        let two = |a, b| Sides::Two(and, Box::new(a), Box::new(b));
        sides.reduce(two).unwrap_or(Sides::Constant(and))
    }

    #[test]
    fn sides_of_one_column_are_taken_together() {
        for (of, is_where, expected) in [
            // One test of a value stays where it is.
            (chain(false, &[1, 7, 8]), false, "((1 | 7) | 8)"),
            // Two are one `IN`, which comes last.
            (chain(false, &[1, 7, 8, 2]), false, "((7 | 8) | [1 | 2])"),
            // The innermost two first, which leaves one test of the column.
            (chain(false, &[1, 2, 7, 8]), false, "(([1 | 2] | 7) | 8)"),
            // `n == 2` adds nothing to `n > 1`, and takes nothing from it in an `AND`.
            (chain(false, &[2, 7, 4]), false, "(7 | [4 | 2])"),
            (chain(true, &[2, 7, 4]), false, "(7 & [2 & 4])"),
            (chain(true, &[1, 7, 5]), false, "((11 & 7) & 5)"),
            (chain(false, &[7, 6, 8]), false, "((7 | 6) | 8)"),
            (chain(false, &[7, 6, 7]), true, "7"),
            // No row has two values, which the engine knows before it looks for a null.
            (chain(true, &[1, 7, 2]), false, "false"),
            (chain(true, &[1, 7, 4]), false, "false"),
            (chain(true, &[2, 7, 9]), false, "((2 & 7) & 9)"),
            (Sides::Not(Box::new(chain(true, &[7, 6, 8]))), true, "6"),
            // What is only of literals is the translation's to work out.
            (
                Sides::Not(Box::new(chain(false, &[6, 16]))),
                true,
                "!(6 | 16)",
            ),
            (Sides::Not(Box::new(chain(true, &[1, 5]))), true, "11"),
            (
                Sides::Not(Box::new(Sides::Not(Box::new(one(7))))),
                false,
                "7",
            ),
            (
                Sides::Not(Box::new(all(Sides::Constant(false), one(7)))),
                false,
                "true",
            ),
        ] {
            assert_eq!(said(&of.simplified(&mut Of, is_where)), expected, "{of:?}");
        }
    }

    #[test]
    fn a_test_for_null_and_its_denied_opposite_settle_each_other() {
        let denied = || Sides::Denied(5);
        for (of, expected) in [
            // Beside a third side no test of the column is left.
            (all(one(5), all(one(7), denied())), "7"),
            (all(denied(), all(one(7), one(5))), "7"),
            // One spelling twice is one test, and an `OR` keeps it.
            (all(denied(), denied()), "~5"),
            (any(one(7), denied()), "(7 | ~5)"),
        ] {
            let mut told = Of;
            assert_eq!(said(&of.simplified(&mut told, true)), expected);
        }
    }

    /// The sides of a chain with another one in it, as the translation writes them.
    #[test]
    fn a_side_that_is_an_and_stays_one_side_of_an_or() {
        let of = |and, left: Sides, right| Sides::Two(and, Box::new(left), Box::new(right));
        for (of, expected) in [
            // `(n > 1 AND n == 2) OR c OR n == 3`.
            (
                of(false, of(false, chain(true, &[4, 2]), one(7)), one(3)),
                vec!["7", "[[2 & 4] | 3]", "[2 & 4]", "3"],
            ),
            // `(n > 1 OR n == 2) AND c AND n > 1`.
            (
                of(true, of(true, chain(false, &[4, 2]), one(7)), one(4)),
                vec!["7", "[[4 | 2] & 4]", "[4 | 2]", "4"],
            ),
            // `(n == 1 OR n == 2) OR c OR n == 3`: one `IN` of three.
            (
                of(false, of(false, chain(false, &[1, 2]), one(7)), one(3)),
                vec!["7", "[[1 | 2] | 3]", "1", "2", "3"],
            ),
        ] {
            let simplified = of.simplified(&mut Of, false);
            let chain = simplified.chain();
            let mut sides: Vec<String> = chain.iter().map(|side| said(side)).collect();
            for side in chain.iter().filter(|side| matches!(side, Sides::Taken(..))) {
                sides.extend(side.chain().into_iter().map(said));
            }
            assert_eq!(sides, expected, "{of:?}");
        }
    }

    /// Of two tests that are one, what the rest of the chain is beside: the bound that both
    /// come to, which is not always the one that is written first.
    #[test]
    fn two_bounds_are_the_bound_that_they_come_to() {
        // Two sides by one connective, beside `c` and another test by the other.
        let of = |and: bool, [one, two]: [usize; 2], with| {
            let inner = Box::new(chain(!and, &[one, two]));
            let beside = Box::new(Sides::Two(and, inner, Box::new(Sides::One(7))));
            Sides::Two(and, beside, Box::new(Sides::One(with)))
        };
        for (of, expected) in [
            // `n > 1 OR n == 1` is `n >= 1`, which `n == 1` meets.
            (of(true, [4, 1], 1), "(7 & [1 & [4 | 1]])"),
            (of(true, [21, 1], 1), "(7 & [1 & [21 | 1]])"),
            // An `OR` has the wider bound, in either order, and `>=` is wider than `>`.
            (of(true, [17, 4], 2), "(7 & [2 & [4 | 17]])"),
            (of(true, [4, 17], 2), "(7 & [2 & [4 | 17]])"),
            (of(true, [4, 18], 1), "(7 & [1 & [18 | 4]])"),
            (of(true, [18, 4], 1), "(7 & [1 & [18 | 4]])"),
            (of(true, [21, 22], 1), "(7 & [1 & [22 | 21]])"),
            (of(true, [22, 21], 1), "(7 & [1 & [22 | 21]])"),
            // None of them is met: `n > 2` and `n > 1` by `n == 1`.
            (of(true, [17, 4], 1), "false"),
            // An `AND` has the closer bound. `n == 1 OR n > 2` stays as it is.
            (of(false, [4, 17], 1), "(([17 & 4] | 7) | 1)"),
            (of(false, [17, 4], 2), "(7 | [[17 & 4] | 2])"),
            (of(false, [18, 4], 1), "(7 | [[4 & 18] | 1])"),
            (of(false, [22, 21], 2), "(([21 & 22] | 7) | 2)"),
        ] {
            assert_eq!(said(&of.simplified(&mut Of, false)), expected, "{of:?}");
        }
    }
}

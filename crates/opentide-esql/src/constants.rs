//! The columns that have one value for all rows, and what they make of a condition.
//!
//! Elasticsearch writes the value of such a column into the conditions after it, and works out
//! each part that reads nothing else before it reads a row (`PropagateEvalFoldables.java`). A
//! part that is null then is dropped from an `OR`, and makes an `AND` null: with `c` null,
//! `NOT (c == 1 OR m == 1)` is `NOT m == 1`, and passes rows that a null would leave out
//! (`PruneFilters.java`). Measured on Elasticsearch 9.5.6.
//!
//! Verus: out of scope (rule 5): which parts go mirrors Elasticsearch's optimizer

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::ByteSpan;

use crate::reading::{Compare, Expr, Kind, NULL_OF_NULL, Says};

/// The columns that have one value for all rows at a place, and those that such a one makes null.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Constants(BTreeMap<String, Constant>);

/// What is known of such a column.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Constant {
    pub(crate) is: Is,
    /// Whether an `INLINE STATS` gives it, which the engine has run only where no `LIMIT` is
    /// after it.
    pub(crate) is_run: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Is {
    /// One value for all rows, never null.
    There,
    /// One value for all rows.
    One,
    /// Null for all rows where one of these columns is, as `n / c`.
    Of(Vec<String>),
    /// Maybe one of these: what it is depends on where a row is from, or is not read here.
    Open,
}

impl Constants {
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn get(&self, name: &str) -> Option<&Constant> {
        self.0.get(name)
    }

    /// Sets a column, or takes it away where nothing is known of it.
    pub(crate) fn set(&mut self, name: String, to: Option<Constant>) {
        self.lose(|of| *of == name);
        match to {
            Some(mut to) => {
                if matches!(&to.is, Is::Of(names) if names.contains(&name)) {
                    to.is = Is::Open;
                }
                self.0.insert(name, to)
            }
            None => self.0.remove(&name),
        };
    }

    /// Calls a column another name.
    pub(crate) fn rename(&mut self, from: &str, to: String) {
        let of = self.0.remove(from);
        self.set(to.clone(), of);
        for of in self.0.values_mut() {
            if let Is::Of(names) = &mut of.is {
                names
                    .iter_mut()
                    .filter(|name| *name == from)
                    .for_each(|name| name.clone_from(&to));
            }
        }
    }

    /// Says that some columns are gone, or are others now.
    pub(crate) fn lose(&mut self, is_gone: impl Fn(&String) -> bool) {
        for of in self.0.values_mut() {
            if matches!(&of.is, Is::Of(names) if names.iter().any(&is_gone)) {
                of.is = Is::Open;
            }
        }
    }

    /// What a `LIMIT` leaves.
    pub(crate) fn limit(&mut self) {
        self.0.retain(|_, of| !of.is_run);
    }

    /// After a command of which it is not known what it sets.
    pub(crate) fn open(&mut self) {
        self.0.values_mut().for_each(|of| of.is = Is::Open);
    }

    /// Those of rows that come from here or from there.
    pub(crate) fn meet(&mut self, mut other: Self) {
        for (name, of) in &mut self.0 {
            match other.0.remove(name) {
                Some(other) => {
                    of.is_run |= other.is_run;
                    of.is = match (&of.is, other.is) {
                        (Is::There, Is::There) => Is::There,
                        (Is::There | Is::One, Is::There | Is::One) => Is::One,
                        (one, two) if *one == two => two,
                        _ => Is::Open,
                    };
                }
                None => of.is = Is::Open,
            }
        }
        other.open();
        self.0.extend(other.0);
    }

    /// Whether an expression has one value for all rows, and if so whether that is never null.
    fn of(&self, of: &Expr) -> Option<bool> {
        let all = |parts: &[Expr]| {
            parts
                .iter()
                .try_fold(true, |all, of| Some(self.of(of)? && all))
        };
        match &of.says {
            Says::Null => Some(false),
            Says::Bool(_) | Says::Number(_) | Says::Interval(..) | Says::Text(Some(_)) => {
                Some(true)
            }
            Says::List(parts) => {
                let all = parts.iter().all(|(_, of)| self.of(of).is_some());
                all.then_some(false)
            }
            Says::Name(Some(name)) => match self.get(name)?.is {
                Is::There => Some(true),
                Is::One => Some(false),
                _ => None,
            },
            Says::Minus(of) if matches!(of.says, Says::Number(_)) => Some(true),
            // A sum can be too large, and a text no number.
            Says::Minus(of) | Says::Cast(of, _) => self.of(of).map(|_| false),
            Says::Chain(first, rest) => {
                let all =
                    self.of(first).is_some() && rest.iter().all(|(_, of)| self.of(of).is_some());
                all.then_some(false)
            }
            Says::Call(call) if !matches!(call.kind, Kind::Aggregate) => {
                all(&call.args).map(|_| false)
            }
            Says::All(parts) | Says::Any(parts) => all(parts),
            Says::Not(of) => self.of(of),
            Says::Compare(_, left, right) => Some(self.of(left)? & self.of(right)?),
            Says::In(of, _, values) => Some(self.of(of)? & all(values)?),
            Says::IsNull(of, _) => self.of(of).map(|_| true),
            Says::Like(like) => Some(self.of(&like.of)? & all(&like.patterns)?),
            _ => None,
        }
    }

    /// Whether a part is worked out before a row is read, for a column in it.
    pub(crate) fn is_told(&self, of: &Expr) -> bool {
        !self.is_empty() && of.has_name && self.of(of).is_some()
    }

    /// Whether what is left of a condition without the parts that are worked out is one `IN`.
    pub(crate) fn is_alone(&self, of: &Expr) -> bool {
        match &of.says {
            Says::In(..) => true,
            Says::Not(of) => self.is_alone(of),
            Says::All(parts) | Says::Any(parts) => {
                let mut rest = parts.iter().filter(|of| !self.is_told(of));
                rest.next().is_some_and(|of| self.is_alone(of)) && rest.next().is_none()
            }
            _ => false,
        }
    }

    /// Whether a condition has a part that is worked out.
    pub(crate) fn tell(&self, of: &Expr) -> bool {
        let tell = |of: &Expr| self.tell(of);
        self.is_told(of)
            || match &of.says {
                Says::All(parts) | Says::Any(parts) => parts.iter().any(tell),
                Says::Not(of) => tell(of),
                Says::Compare(_, left, right) => tell(left) || tell(right),
                _ => false,
            }
    }

    /// A condition of a `WHERE` as the engine reads it with these columns, and the places of each
    /// `AND` and `OR` in it that is not what the query writes then. None where that is not known:
    /// for a part that can be null in an `AND` or an `OR` that is in another under a `NOT`.
    pub(crate) fn told(&self, of: Expr) -> Option<(Expr, Vec<ByteSpan>)> {
        let mut places = BTreeSet::new();
        connectives(&of, &mut places);
        let mut told = Told {
            constants: self,
            places,
            changed: Vec::new(),
        };
        let of = told.holds(of)?;
        Some((of, told.changed))
    }
}

/// What makes a condition what the engine reads.
struct Told<'a> {
    constants: &'a Constants,
    /// Where an `AND` or an `OR` is. The lowering tells two apart by their places, so one that
    /// the query doesn't write gets a place of its own.
    places: BTreeSet<(usize, usize)>,
    /// Where one is another than the query writes.
    changed: Vec<ByteSpan>,
}

impl Told<'_> {
    /// A part that has to be true, so that null and false are the same.
    fn holds(&mut self, of: Expr) -> Option<Expr> {
        let says = match of.says {
            Says::All(parts) => Says::All(self.each(parts)?),
            Says::Any(parts) => Says::Any(self.each(parts)?),
            Says::Not(ref inner) if is_connective(inner) => return self.denied(of),
            Says::Compare(Compare::Eq | Compare::Ne, ref left, ref right)
                if is_connective(left) || is_connective(right) =>
            {
                return self.denied(of);
            }
            says => says,
        };
        Some(Expr { says, ..of })
    }

    fn each(&mut self, parts: Vec<Expr>) -> Option<Vec<Expr>> {
        parts.into_iter().map(|of| self.holds(of)).collect()
    }

    /// A `NOT` of an `AND` or an `OR`, or one that is compared with `true` or `false`.
    fn denied(&mut self, of: Expr) -> Option<Expr> {
        let (mut inner, mut is_denied) = (&of, false);
        loop {
            inner = match &inner.says {
                Says::Not(of) => {
                    is_denied = !is_denied;
                    of
                }
                Says::Compare(op, of, value) | Says::Compare(op, value, of)
                    if matches!(value.says, Says::Bool(_)) =>
                {
                    is_denied ^= (*op == Compare::Eq) == (value.says == Says::Bool(false));
                    of
                }
                Says::All(_) | Says::Any(_) => break,
                _ => return Some(of),
            };
        }
        let (Says::All(parts) | Says::Any(parts)) = &inner.says else {
            return Some(of);
        };
        if !is_denied {
            let inner = self.holds(inner.clone())?;
            return Some(replaced(of, &inner.says));
        }
        let is_and = matches!(inner.says, Says::All(_));
        let (told, rest): (Vec<&Expr>, Vec<&Expr>) =
            parts.iter().partition(|of| self.constants.of(of).is_some());
        let can_be_null = |of: &&Expr| self.constants.of(of) == Some(false);
        let told_null = told.iter().any(can_be_null);
        let nulls: Vec<Vec<Expr>> = rest.iter().map(|of| self.constants.nulls(of)).collect();
        let is_null = nulls.iter().any(|of| !of.is_empty());
        let is_plain = rest.iter().all(|of| !self.constants.nests(of));
        if !told_null && !is_null && is_plain || rest.is_empty() {
            return Some(of);
        }
        // `false OR null` is null and `false AND null` is false, which takes more to say.
        let is_every = !is_and && nulls.iter().all(|of| !of.is_empty());
        // `t AND c IS NOT NULL` can be false for all rows, which takes more to say too.
        let is_plain = is_plain
            && !rest
                .iter()
                .any(|of| is_connective(of) && self.constants.tell(of));
        let is_settled = is_and && contradict(&rest);
        if !is_plain || is_every || is_settled || is_and && is_null && !told.is_empty() {
            return None;
        }
        let told: Vec<Expr> = told.into_iter().cloned().collect();
        let told_nulls = |of: &Expr| vec![is_null_of(of)];
        let told = self.join(told, is_and);
        let first = told.map(|of| {
            let nulls = if told_null {
                told_nulls(&of)
            } else {
                Vec::new()
            };
            (of, nulls)
        });
        let rest: Vec<Expr> = rest.into_iter().cloned().collect();
        let all: Vec<(Expr, Vec<Expr>)> = first
            .into_iter()
            .chain(rest.into_iter().zip(nulls))
            .collect();
        let place = inner.at;
        self.changed.push(place);
        if is_and {
            // `NOT (a AND b)` is not true where the engine makes a null of it.
            let (parts, nulls): (Vec<Expr>, Vec<Vec<Expr>>) = all.into_iter().unzip();
            let at = self.place(parts.first()?);
            let parts = [made(at, Says::All(parts))].into_iter();
            let parts = parts.chain(nulls.into_iter().flatten()).collect();
            return Some(replaced(of, &Says::Any(parts)));
        }
        let parts: Option<Vec<Expr>> = all
            .into_iter()
            .map(|(of, nulls)| self.without(of, nulls))
            .collect();
        Some(replaced(of, &Says::Any(parts?)))
    }

    /// Some parts as one.
    fn join(&mut self, mut parts: Vec<Expr>, is_and: bool) -> Option<Expr> {
        if parts.len() < 2 {
            return parts.pop();
        }
        let at = self.place(parts.first()?);
        Some(made(at, joined(parts, is_and)))
    }

    /// A part, but false where one of these is null for all rows.
    fn without(&mut self, of: Expr, nulls: Vec<Expr>) -> Option<Expr> {
        let Some(first) = nulls.first() else {
            return Some(of);
        };
        let at = self.place(first);
        let there = nulls.into_iter().map(|null| match null.says {
            Says::IsNull(inner, _) => Expr {
                says: Says::IsNull(inner, true),
                ..null
            },
            _ => null,
        });
        let parts = [of].into_iter().chain(there).collect();
        Some(made(at, Says::All(parts)))
    }

    /// A place in a part where no `AND` and no `OR` is yet.
    fn place(&mut self, of: &Expr) -> ByteSpan {
        let mut at = of.at;
        while at.end > at.start + 1 && !self.places.insert((at.start, at.end)) {
            at.end -= 1;
        }
        at
    }
}

impl Constants {
    /// When a part is null for all rows, though it reads other columns: `c == m` where `c` is.
    fn nulls(&self, of: &Expr) -> Vec<Expr> {
        let mut nulls = Vec::new();
        let mut stack = vec![of];
        while let Some(of) = stack.pop() {
            if self.is_told(of) {
                if self.of(of) == Some(false) {
                    nulls.push(is_null_of(of));
                }
                continue;
            }
            match &of.says {
                Says::Name(Some(name)) => {
                    if let Some(Is::Of(names)) = self.get(name).map(|of| &of.is) {
                        let names = names.iter().map(|name| Expr {
                            says: Says::Name(Some(name.clone())),
                            ..of.clone()
                        });
                        nulls.extend(names.map(|of| is_null_of(&of)));
                    }
                }
                Says::Not(of) | Says::Minus(of) | Says::Cast(of, _) | Says::In(of, ..) => {
                    stack.push(of);
                }
                Says::Compare(_, left, right) => stack.extend([&**left, &**right]),
                Says::Chain(first, rest) => {
                    stack.push(first);
                    stack.extend(rest.iter().map(|(_, of)| of));
                }
                Says::Like(like) => stack.push(&like.of),
                Says::Call(call) if NULL_OF_NULL.contains(&call.name.as_str()) => {
                    stack.extend(&call.args);
                }
                _ => {}
            }
        }
        nulls
    }

    /// Whether a side is an `AND` or an `OR` with a part that can be null for all rows.
    fn nests(&self, of: &Expr) -> bool {
        match &of.says {
            Says::All(parts) | Says::Any(parts) => parts.iter().any(|of| {
                self.of(of) == Some(false) || !self.nulls(of).is_empty() || self.nests(of)
            }),
            Says::Not(of) => self.nests(of),
            Says::Compare(_, left, right) => self.nests(left) || self.nests(right),
            _ => false,
        }
    }
}

/// Whether two sides of an `AND` may not both hold for any row: the engine finds that before it
/// finds a null.
fn contradict(sides: &[&Expr]) -> bool {
    let number = |of: &Expr| match &of.says {
        Says::Number(text) => text.parse::<f64>().ok(),
        _ => None,
    };
    let is_range = |low: &Expr, high: &Expr| match (&low.says, &high.says) {
        (
            Says::Compare(Compare::Gt | Compare::Ge, _, low),
            Says::Compare(Compare::Lt | Compare::Le, _, high),
        ) => matches!((number(low), number(high)), (Some(low), Some(high)) if low < high),
        _ => false,
    };
    let of = |side: &Expr| match &side.says {
        Says::Compare(_, of, _) | Says::In(of, ..) | Says::IsNull(of, _) => match &of.says {
            Says::Name(name) => name.clone(),
            _ => None,
        },
        _ => None,
    };
    sides.iter().enumerate().any(|(n, one)| {
        let mut others = sides.iter().skip(n + 1);
        of(one).is_some()
            && others.any(|two| of(one) == of(two) && !is_range(one, two) && !is_range(two, one))
    })
}

/// Whether a part is an `AND` or an `OR`, or a `NOT` of one.
fn is_connective(of: &Expr) -> bool {
    match &of.says {
        Says::All(_) | Says::Any(_) => true,
        Says::Not(of) => is_connective(of),
        Says::Compare(_, left, right) => is_connective(left) || is_connective(right),
        _ => false,
    }
}

/// A condition with other parts in the `AND` or the `OR` that its `NOT`s are around.
fn replaced(of: Expr, by: &Says) -> Expr {
    let says = match of.says {
        Says::All(_) | Says::Any(_) => by.clone(),
        Says::Not(of) => Says::Not(Box::new(replaced(*of, by))),
        Says::Compare(op, left, right) => Says::Compare(
            op,
            Box::new(replaced(*left, by)),
            Box::new(replaced(*right, by)),
        ),
        says => says,
    };
    Expr { says, ..of }
}

/// `a IS NULL`.
fn is_null_of(of: &Expr) -> Expr {
    Expr {
        says: Says::IsNull(Box::new(of.clone()), false),
        ..of.clone()
    }
}

/// The places of each `AND` and `OR` in a condition.
fn connectives(of: &Expr, places: &mut BTreeSet<(usize, usize)>) {
    match &of.says {
        Says::All(parts) | Says::Any(parts) => {
            places.insert((of.at.start, of.at.end));
            for of in parts {
                connectives(of, places);
            }
        }
        Says::Not(of) => connectives(of, places),
        Says::Compare(_, left, right) => {
            connectives(left, places);
            connectives(right, places);
        }
        _ => {}
    }
}

fn joined(parts: Vec<Expr>, is_and: bool) -> Says {
    if is_and {
        Says::All(parts)
    } else {
        Says::Any(parts)
    }
}

/// An expression of columns that the query does not write.
fn made(at: ByteSpan, says: Says) -> Expr {
    Expr {
        at,
        outer: at,
        has_parameter: false,
        has_name: true,
        says,
    }
}

//! Which event variables `condition` lets a detection have no event of, and
//! the tests it makes of how many there are.
//!
//! `$e` and `#e > 0` hold only of an event that is there; `!$e`, `#e = 0` and
//! one branch of an `or` also hold where there is none. An input that the whole
//! condition cannot hold without is joined with an inner join, and any other
//! with an outer one, above which the condition counts its events.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use super::boxes::simple;
#[cfg(verus_keep_ghost)]
use super::expr::{gives_truth, lemma_still};

use std::collections::BTreeSet;

use opentide_yaral::reading::{Kind, Least, Part, Query, Says};
use vstd::prelude::*;

use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{grows, has_own, input_of};
use super::query::{assignment, bare_variable, compared_to_none, counted, part_of, said};
use super::{Ctx, Lowering, NEST, walk};
use crate::form::{Boxed, Constant, Op, Predicate, Term, Why};
use crate::words::Truth;

/// The marker of a row of an input whose rows have no id.
pub(super) const ROW: &str = "$row";

/// The operand of `not x` and `!x`.
// unproved(pending #5246)
pub(super) fn denied(part: &Part) -> Option<&Part> {
    match &part.is {
        Kind::Not(of) => Some(of),
        _ => None,
    }
}

/// The parts of `any of [..]`, and how many have to hold. A number past every
/// list is more than it has.
// unproved(pending #5246)
pub(super) fn some_of(of: &Part) -> Option<(usize, &[Part])> {
    let Kind::Of(least, parts) = &of.is else {
        return None;
    };
    let least = match *least {
        Least::Any => 1,
        Least::All => parts.len(),
        Least::Number(n) => n,
        Least::Past => usize::MAX,
    };
    Some((least, parts))
}

/// The most parts of `any of [..]` that are lowered.
const PARTS: usize = 100;

/// Those that at least `least` of the sets have.
fn shared(sets: &[BTreeSet<usize>], least: usize) -> BTreeSet<usize> {
    let all: BTreeSet<usize> = sets.iter().flatten().copied().collect();
    all.into_iter()
        .filter(|i| sets.iter().filter(|s| s.contains(i)).count() >= least)
        .collect()
}

verus! {

/// The input that `$e`, `#e` or, for a data table, `#table` names.
pub(super) open spec fn counted_input(l: Lowering, name: Seq<char>) -> Option<int> {
    match input_of(l, name) {
        Some(i) => Some(i),
        None => input_of(l, "%"@ + name),
    }
}

/// Whether a part counts the rows of an input that have no id.
pub(super) open spec fn counts_rows(l: Lowering, part: Part) -> bool {
    match part.is {
        Kind::Variable(name) | Kind::Count(name) => counted_input(l, name@) matches Some(i)
            && !has_own(l.inputs@[i].source),
        _ => false,
    }
}

} // verus!

impl Lowering<'_, '_> {
    /// The input that `$e`, `#e` or, for a data table, `#table` names.
    #[verus_spec(r =>
        ensures
            match r {
                Some(i) => counted_input(*self, name@) == Some(i as int) && i < self.inputs@.len(),
                None => counted_input(*self, name@) is None,
            },
    )]
    pub(super) fn input_counted(&self, name: &str) -> Option<usize> {
        let own = self.input_named(name);
        if own.is_some() {
            return own;
        }
        proof! { reveal_strlit("%"); }
        let mut table = "%".to_owned();
        table.push_str(name);
        self.input_named(table.as_str())
    }

    /// Whether a side of a comparison is the count of an input whose rows have
    /// no id: how many there are is known only as none or some.
    #[verus_spec(r =>
        ensures
            r == counts_rows(*self, *side),
    )]
    fn has_only_rows(&self, side: &Part) -> bool {
        let (Kind::Variable(name) | Kind::Count(name)) = &side.is else {
            return false;
        };
        match self.input_counted(name.as_str()) {
            Some(input) => !matches!(
                self.inputs[input].source,
                Source::Events | Source::Detections
            ),
            None => false,
        }
    }

    /// Whether a side of a comparison is `0`, written so.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn is_written_zero(&self, side: &Part) -> bool {
        matches!(side.is, Kind::Int(0)) && self.session.written(side.at) == "0"
    }

    /// The inputs a variable of the condition stands for: a placeholder, all
    /// those that bind it.
    fn inputs_of(&self, name: &str) -> BTreeSet<usize> {
        match (self.input_counted(name), self.placeholders.get(name)) {
            (Some(input), _) => BTreeSet::from([input]),
            (None, Some(found)) => found.inputs.iter().copied().collect(),
            (None, None) => BTreeSet::new(),
        }
    }

    /// The inputs that have to have an event for `expr` to be `sense`.
    // unproved(pending #5246)
    fn needed(&self, expr: &Part, sense: bool, depth: u32) -> BTreeSet<usize> {
        if depth >= NEST {
            return BTreeSet::new();
        }
        if let Some(inner) = denied(expr) {
            return self.needed(inner, !sense, depth + 1);
        }
        let (parts, least) = match &expr.is {
            Kind::And(parts) => {
                let all = parts.len();
                (parts.as_slice(), if sense { all } else { 1 })
            }
            Kind::Or(parts) => {
                let all = parts.len();
                (parts.as_slice(), if sense { 1 } else { all })
            }
            Kind::Of(..) => {
                let Some((least, parts)) = some_of(expr) else {
                    return BTreeSet::new();
                };
                let all = parts.len();
                (
                    parts,
                    if sense {
                        least
                    } else {
                        (all + 1).saturating_sub(least)
                    },
                )
            }
            _ => {
                return match part_of(expr) {
                    // What it says where there is no event is not `sense`.
                    Some((name, of_none)) if of_none != sense => self.inputs_of(&name),
                    _ => BTreeSet::new(),
                };
            }
        };
        // With at least `least` of them, an input is needed that all but
        // fewer than `least` of them need.
        let sets: Vec<_> = parts
            .iter()
            .map(|p| self.needed(p, sense, depth + 1))
            .collect();
        let without = (parts.len() + 1).saturating_sub(least);
        shared(&sets, without.max(1))
    }

    /// Finds the inputs a detection may have no event of.
    // unproved(pending #5246)
    pub(super) fn find_optional(&mut self, parts: &Query) {
        let mut named = BTreeSet::new();
        let mut needed = BTreeSet::new();
        for statement in &parts.condition {
            let Says::Part(expr) = &statement.says else {
                continue;
            };
            needed.append(&mut self.needed(expr, true, 0));
            for part in walk(expr) {
                // The variable of a field's path is named too.
                let name = match &part.is {
                    Kind::Field(path) if !path.of.is_empty() => Some(path.of.clone()),
                    _ => counted(part).map(|(name, _)| name),
                };
                if let Some(name) = name {
                    named.append(&mut self.inputs_of(&name));
                }
            }
        }
        // One the condition does not name has to be there.
        self.optional = named.difference(&needed).copied().collect();
    }

    /// Whether every input may have no event, so that no join can start from
    /// one that has.
    pub(super) fn all_optional(&self) -> bool {
        self.inputs.len() > 1 && self.optional.len() == self.inputs.len()
    }

    /// Whether a rule without `match` has to count, which makes its detections
    /// groups.
    // unproved(pending #5246)
    pub(super) fn counts_in(&self, parts: &Query) -> bool {
        let counted =
            |v: &String| self.input_named(v).is_none() && self.placeholders.contains_key(v);
        parts.condition.iter().any(|statement| {
            if let Says::Cross(variables) = &statement.says {
                return variables.iter().any(counted);
            }
            said(statement).is_some_and(|expr| {
                walk(expr).any(|part| match &part.is {
                    Kind::Count(_) => true,
                    Kind::Variable(v) => counted(v),
                    Kind::Field(path) => !path.of.is_empty() && counted(&path.of),
                    _ => false,
                })
            })
        })
    }

    /// What is missing in a joined row that has no event of an input.
    pub(super) fn there(&self, input: usize, ctx: Ctx) -> Term {
        let own = self
            .inputs
            .get(input)
            .is_some_and(|i| matches!(i.source, Source::Events | Source::Detections));
        self.named(input, if own { "$id" } else { ROW }, ctx)
    }

    /// `$e` or `#e` as a test of how many there are, or nothing where a part
    /// says something else.
    #[verus_spec(r =>
        ensures
            part.is matches Kind::Compare(left, _, right, _) ==> {
                &&& r is None ==> *final(self) == *old(self)
                &&& r is Some ==> counts_rows(*old(self), *left) || counts_rows(*old(self), *right)
                &&& simple(*part) ==> grows(*old(self), *final(self))
            },
    )]
    pub(super) fn existence(&mut self, part: &Part, ctx: Ctx) -> Option<Predicate> {
        if let Kind::Compare(left, _, right, _) = &part.is {
            proof! { lemma_still(*self); }
            let rows = self.has_only_rows(left) || self.has_only_rows(right);
            if !rows || self.is_written_zero(left) || self.is_written_zero(right) {
                return None;
            }
            return Some(self.boxed_as(part, "yaral.count", ctx));
        }
        self.existence_of(part, ctx)
    }

    /// The same of `$e` and `#e` alone.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn existence_of(&mut self, part: &Part, ctx: Ctx) -> Option<Predicate> {
        let at = part.at;
        let place = self.session.place(at);
        let zero = Term::constant(Constant::Int(0)).at(place, &[]);
        // A count alone states that there is one: `#e > 0`.
        if let Kind::Count(name) = &part.is {
            if !matches!(ctx, Ctx::Grouped) {
                return None;
            }
            let count = self.count_of(name, at, ctx);
            return Some(
                Predicate::test(count, Op::Gt, vec![zero], Truth::False)
                    .at(place, self.session.via()),
            );
        }
        let Kind::Variable(_) = part.is else {
            return None;
        };
        let (name, _) = counted(part)?;
        let input = self.input_counted(&name);
        if input.is_none() && !self.placeholders.contains_key(&name) {
            return None;
        }
        if let Some(input) = input
            && !self.optional.contains(&input)
        {
            return Some(Predicate::literal(Truth::True).at(place, self.session.via()));
        }
        if !matches!(ctx, Ctx::Grouped) {
            return None;
        }
        let count = self.count_of(&name, at, ctx);
        Some(Predicate::test(count, Op::Gt, vec![zero], Truth::False).at(place, self.session.via()))
    }

    /// Whether an input's rows have no id, so that two alike cannot be told
    /// from one.
    pub(super) fn has_no_id(&self, input: usize) -> bool {
        self.inputs
            .get(input)
            .is_some_and(|i| !matches!(i.source, Source::Events | Source::Detections))
    }

    /// `any of [..]`, `all of [..]` and `2 of [..]`.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn of_truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let Some((least, parts)) = some_of(expr) else {
            return self.boxed_truth(expr, ctx);
        };
        // One of more parts is a box as a whole, with its text: never a test
        // of the first of them.
        if parts.len() > PARTS {
            return self.boxed_truth(expr, ctx);
        }
        let place = self.session.place(expr.at);
        let all = parts.len();
        let parts: Vec<Predicate> = parts
            .iter()
            .map(|p| self.truth(p, ctx, depth + 1))
            .collect();
        // `all` and `any` where they say the same. Else the parts that hold are
        // counted, which for none asked is always enough, and for more than
        // there are never.
        if all > 0 && least == all {
            return Predicate::all(parts);
        }
        if all > 0 && least == 1 {
            return Predicate::some_of(parts);
        }
        let held = parts.into_iter().map(|p| Term::bool(p).at(place, &[]));
        let held = Term::call("list", held.collect()).at(place, &[]);
        let element = Predicate::truth(Term::element("$held").at(place, &[])).at(place, &[]);
        let held = Term::call("list_filter", vec![held])
            .with("as", "$held")
            .with("where", element)
            .at(place, &[]);
        let count = Term::call("size", vec![held]).at(place, &[]);
        let least = i64::try_from(least).unwrap_or(i64::MAX);
        let least = Term::constant(Constant::Int(least)).at(place, &[]);
        Predicate::test(count, Op::Ge, vec![least], Truth::False)
    }

    /// Whether the condition may hold of a window without events, whose counts
    /// and sums are 0. What is not known may.
    // unproved(pending #5246)
    pub(super) fn may_hold_of_none(&self, parts: &Query) -> bool {
        let zero: BTreeSet<String> = parts
            .outcome
            .iter()
            .filter_map(|statement| {
                let (left, _, right) = assignment(statement)?;
                let name = bare_variable(left)?;
                let Kind::Call(call) = &right.is else {
                    return None;
                };
                let zero = matches!(call.name.as_str(), "count" | "count_distinct" | "sum");
                zero.then_some(name)
            })
            .collect();
        !parts.condition.is_empty()
            && parts
                .condition
                .iter()
                .all(|statement| match &statement.says {
                    Says::Part(expr) => holds_of_none(expr, &zero, 0) != Some(false),
                    Says::Cross(_) | Says::Outer(_) => true,
                })
    }

    /// The box of the windows that have no event.
    pub(super) fn empty_windows(&self) -> Boxed {
        Boxed::new("yaral.empty_windows", Why::Unsupported, Vec::new())
    }
}

/// What a condition says of a window without events, if that is known. `zero`
/// has the outcome variables that are 0 there.
// unproved(pending #5246)
fn holds_of_none(expr: &Part, zero: &BTreeSet<String>, depth: u32) -> Option<bool> {
    if depth >= NEST {
        return None;
    }
    if let Some(inner) = denied(expr) {
        return holds_of_none(inner, zero, depth + 1).map(|b| !b);
    }
    let says = |parts: &[Part], decides: bool| {
        let parts: Vec<Option<bool>> = parts
            .iter()
            .map(|p| holds_of_none(p, zero, depth + 1))
            .collect();
        if parts.contains(&Some(decides)) {
            Some(decides)
        } else if parts.contains(&None) {
            None
        } else {
            Some(!decides)
        }
    };
    match &expr.is {
        Kind::And(parts) => says(parts, false),
        Kind::Or(parts) => says(parts, true),
        Kind::Variable(name) if zero.contains(name) => None,
        Kind::Compare(left, sign, right, _) => {
            let named = |e: &Part| {
                let (name, count) = counted(e)?;
                (count || zero.contains(&name)).then_some(name)
            };
            compared_to_none(left, *sign, right, &named).map(|(_, of_none)| of_none)
        }
        Kind::Of(..) => {
            let (least, parts) = some_of(expr)?;
            let parts: Vec<Option<bool>> = parts
                .iter()
                .map(|p| holds_of_none(p, zero, depth + 1))
                .collect();
            let count = |what| parts.iter().filter(|p| **p == what).count();
            if count(Some(true)) >= least {
                Some(true)
            } else {
                (count(Some(true)) + count(None) < least).then_some(false)
            }
        }
        _ => part_of(expr).map(|(_, of_none)| of_none),
    }
}

verus! {

/// Whether [`Lowering::of_truth`] is proved of a part. It is not yet: no part is covered.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    false
}

} // verus!

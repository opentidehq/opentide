//! `any` and `all` of a path: the test that reads it, around every repeated
//! level of the path.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part, Sign};
use vstd::prelude::*;

use super::aggs::AGGREGATES;
#[cfg(verus_keep_ghost)]
use super::boxes::{lemma_simple_all, simple, simple_one};
use super::expr::itself;
use super::fields::{self, Zero};
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{pointed, preorder};
use super::{Ctx, Lowering, walk};
use crate::form::{Constant, Op, Predicate, Term};
use crate::profile::Lowers;
use crate::words::Truth;

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether an `any` or `all` is in a part.
    #[verus_spec(r =>
        ensures
            simple(*expr) ==> !r,
    )]
    pub(super) fn has_quantifier(expr: &Part) -> bool {
        let mut parts = Vec::new();
        parts_of(expr, &mut parts);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                pointed(parts@) =~= preorder(*expr),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if matches!(parts[i].is, Kind::Each(..)) {
                proof! {
                    if simple(*expr) {
                        lemma_simple_all(*expr);
                        assert(simple_one(pointed(parts@)[i as int]));
                    }
                }
                return true;
            }
            i += 1;
        }
        false
    }
}

impl Lowering<'_, '_> {
    /// `any` or `all` of a path around the test that reads it, over every
    /// repeated level.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    pub(super) fn quantify(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Option<Predicate> {
        if self.quantified_inside(expr) {
            return None;
        }
        let (at, all, path) = walk(expr).find_map(|p| match &p.is {
            Kind::Each(all, path) => Some((p.at, *all, path)),
            _ => None,
        })?;
        let path = itself(path);
        if !matches!(path.is, Kind::Field(_)) {
            return None;
        }
        let (input, path) = self.locate(path)?;
        let place = self.session.place(at);
        let made = self.levels(input, &path, place, ctx)?;
        let levels = made.levels;
        // No page says which list the `any` of a path through two repeated fields goes over.
        if levels.len() > 1 {
            return None;
        }
        let saved = self.quantified.replace((at, made.leaf));
        let body = self.test_of(expr, ctx, depth);
        self.quantified = saved;
        // The outermost level is the test as the query writes it.
        let whole = self.session.place(expr.at);
        let over = |levels: &[(Term, String)], body: Predicate, padded: bool| {
            let mut body = body;
            for (level, (list_term, element)) in levels.iter().enumerate().rev() {
                let list_term = if padded {
                    let zero = made
                        .zero
                        .term(self.profile)
                        .unwrap_or_else(|| Term::constant(Constant::Missing));
                    let empty = Predicate::test(
                        Term::call("size", vec![list_term.again()]).at(place, &[]),
                        Op::Eq(None),
                        vec![Term::constant(Constant::Int(0)).at(place, &[])],
                        Truth::False,
                    )
                    .at(place, &[]);
                    Term::choose(
                        vec![(
                            empty,
                            Term::call("list", vec![zero.at(place, &[])]).at(place, &[]),
                        )],
                        Some(list_term.again()),
                    )
                    .at(place, &[])
                } else {
                    list_term.again()
                };
                body = if all {
                    Predicate::every(list_term, element, body)
                } else {
                    Predicate::some(list_term, element, body)
                }
                .at(if level == 0 { whole } else { place }, &[]);
            }
            body
        };
        // Where the path itself is beside a text, an empty one that is not that
        // text changes neither: `any` finds nothing in it, and `all` nothing
        // against it.
        if matches!(made.zero, Zero::Text) && asks_for_a_text(expr, all) {
            return Some(over(&levels, body, false));
        }
        let again = body.again();
        let plain = over(&levels, body, false);
        let padded = over(&levels, again, true);
        Some(Predicate::open(
            &self.profile.unknown("empty_list"),
            plain,
            padded,
        ))
    }

    /// The repeated levels of a path, or nothing where it has none or there are
    /// groups, which have no lists of an event.
    pub(super) fn levels(
        &mut self,
        input: usize,
        path: &fields::Path,
        place: ByteSpan,
        ctx: Ctx,
    ) -> Option<fields::Quantified> {
        if ctx == Ctx::Grouped {
            return None;
        }
        let one = self.inputs.get_mut(input)?;
        let mut made = one.quantified(self.profile, path, place);
        // The column of the outermost list is where the join reads it.
        let (list_term, _) = made.levels.first_mut()?;
        let outer = crate::form::under(list_term.draft(), "field").and_then(|f| match &f.kind {
            opentide_mir::Kind::Str(name) => Some(name.clone()),
            _ => None,
        });
        if let Some(outer) = outer {
            *list_term = self.named(input, &outer, ctx).at(place, self.session.via());
        }
        Some(made)
    }

    /// The test a comparison, a list test or a call makes, with the quantified
    /// path standing for one element.
    // unproved(pending #5246)
    pub(super) fn test_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        match &expr.is {
            Kind::Compare(..) => self.comparison_of(expr, ctx, depth),
            Kind::In(..) => self.within_of(expr, ctx, depth),
            Kind::Call(call) => self.call_truth_of(expr, call, ctx, depth),
            _ => self.boxed_truth(expr, ctx),
        }
    }

    /// Whether an `any` or `all` in a test is not one the test itself reads: it
    /// is of a test inside it, which what is around can turn round, or of what
    /// an aggregate reads, over the rows of a group where no element stands.
    /// A quantifier around this test would then say something else.
    // unproved(pending #5246)
    fn quantified_inside(&self, expr: &Part) -> bool {
        walk(expr).enumerate().any(|(n, part)| match &part.is {
            Kind::Call(call) if AGGREGATES.contains(&call.name.as_str()) => {
                Self::has_quantifier(part)
            }
            // The first part is the test itself.
            Kind::Call(call) => {
                let row = self.profile.row("function", &call.name);
                n > 0
                    && row.is_some_and(|row| matches!(row.lowers, Lowers::Test(_)))
                    && Self::has_quantifier(part)
                    && !only_asks_whether(expr, part)
            }
            Kind::Compare(..) | Kind::In(..) => {
                n > 0 && Self::has_quantifier(part) && !only_asks_whether(expr, part)
            }
            // The test itself is none of these.
            Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Of(..) => Self::has_quantifier(part),
            Kind::If(of) => of.first().is_some_and(Self::has_quantifier),
            _ => false,
        })
    }
}

/// Whether a test is `inside = true` or `inside != false`, which says what
/// `inside` alone does.
// unproved(pending #5246)
fn only_asks_whether(test: &Part, inside: &Part) -> bool {
    let Kind::Compare(left, sign, right, _) = &test.is else {
        return false;
    };
    let same = match sign {
        Sign::Eq => true,
        Sign::Ne => false,
        _ => return false,
    };
    let is_inside = |side: &Part| itself(side).at == inside.at;
    let says = |side: &Part| matches!(side.is, Kind::Bool(truth) if truth == same);
    is_inside(left) && says(right) || is_inside(right) && says(left)
}

/// Whether a quantified test is `any … = "text"` or `all … != "text"`, of a
/// text that is not empty, with the `any` or `all` itself as the other side.
/// Around the path, a call can make a text of its own from an empty one, such
/// as `strings.coalesce(any $e.a, "x")`, so the empty list is open there.
// unproved(pending #5246)
fn asks_for_a_text(expr: &Part, all: bool) -> bool {
    let Kind::Compare(left, sign, right, _) = &expr.is else {
        return false;
    };
    let wanted = if all { Sign::Ne } else { Sign::Eq };
    let each = |side: &Part| matches!(side.is, Kind::Each(..));
    let text = |side: &Part| super::funcs::string_of(side).is_some_and(|t| !t.is_empty());
    *sign == wanted && (each(left) && text(right) || each(right) && text(left))
}

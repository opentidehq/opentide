//! `SORT`, `LIMIT`, and the limit that ends every query.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Expr, Key, Query, Step};

use super::expr::{Lower, Rank, Stands, pure};
use super::stats::end;
use super::value::{Ty, Val};
use super::{Context, DEFAULT_ROWS, MOST_ROWS};
use crate::form::{
    Argument, Boxed, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Why,
};
use crate::words::{BoxRows, Dir, MissingKey, Place, Truth};

/// What a pipeline has at one point beside its columns.
#[derive(Default)]
pub(super) struct Pipe {
    /// The columns a `SORT` put its keys in, which the next cut reads.
    pub(super) order: Vec<(String, Dir, Place)>,
    /// The most rows there can be.
    pub(super) most: Option<u32>,
}

impl Pipe {
    // unproved(pending #5242)
    pub(super) fn order(&self) -> Order {
        Order(
            self.order
                .iter()
                .map(|(name, dir, place)| (Term::field(name, None), (*dir).into(), (*place).into()))
                .collect(),
        )
    }

    // unproved(pending #5242)
    pub(super) fn at_most(&mut self, n: u32) {
        self.most = Some(self.most.map_or(n, |most| most.min(n)));
    }
}

impl Lower<'_> {
    // unproved(pending #5242)
    pub(super) fn sort(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        keys: &[Key],
        rest: &[Step],
        pipe: &mut Pipe,
    ) -> Plan {
        let next = rest.iter().find(|c| {
            matches!(
                c.does,
                Does::Limit(..)
                    | Does::Stats(_)
                    | Does::Sort(_)
                    | Does::Fork(_)
                    | Does::Join(_)
                    | Does::Expand(_)
            )
        });
        let because = match next.map(|c| &c.does) {
            Some(Does::Sort(_)) => Some("Another SORT follows before anything reads the order."),
            Some(Does::Stats(_)) => Some("An aggregation reads no order."),
            Some(Does::Fork(_) | Does::Join(_)) => {
                Some("Nobody says that the next command keeps the order.")
            }
            None if pipe.most.is_some_and(|most| most <= self.last_cut) => {
                Some("It orders the rows a result shows, and cuts none.")
            }
            _ => None,
        };
        self.carried.clear();
        pipe.order.clear();
        if let Some(because) = because {
            self.s.leave_out(at, because);
            return plan;
        }
        let mut set = Vec::new();
        for key in keys {
            let dir = if key.is_descending {
                Dir::Desc
            } else {
                Dir::Asc
            };
            let place = key
                .nulls_first
                .map(|first| if first { Place::First } else { Place::Last });
            let by = self.value(&key.by, Stands::default());
            let place = place.unwrap_or(if matches!(dir, Dir::Asc) {
                Place::Last
            } else {
                Place::First
            });
            self.named += 1;
            let name = format!("$sort.{}", self.named);
            let last = matches!(dir, Dir::Desc);
            let boxed = Term::boxed(pure("order of the field's type", vec![by.term.again()]));
            let term = match self.rank(&by) {
                Rank::Other if by.ty == Ty::Ip && by.one => {
                    // These come before every IPv4 address.
                    let own = format!("$sort.{}.low", self.named);
                    let low = Predicate::test(
                        by.term.again(),
                        Op::Cidr,
                        vec![Term::text("::/80")],
                        Truth::Unknown,
                    );
                    let number = |n| Term::constant(Constant::Int(n));
                    let there = Predicate::present(by.term.again());
                    let low = Term::choose(vec![(low, number(0)), (there, number(1))], None);
                    set.push((own.clone(), low));
                    self.carried.push(own.clone());
                    pipe.order.push((own, dir, place));
                    by.term
                }
                rank => rank.choose(end(by, last), boxed),
            };
            set.push((name.clone(), term));
            self.carried.push(name.clone());
            pipe.order.push((name, dir, place));
        }
        plan.map(set)
    }

    // unproved(pending #5242)
    pub(super) fn limit(
        &mut self,
        plan: Plan,
        count: &Expr,
        keys: &[Expr],
        pipe: &mut Pipe,
    ) -> Plan {
        let count = self.value(count, Stands::default());
        let Some(count) = count.int().and_then(|n| u32::try_from(n).ok()) else {
            let args = vec![Argument::Of(count.term)];
            let of = Boxed::new("LIMIT", Why::Unresolved, args);
            return Plan::boxed(of, vec![plan], BoxRows::Some).sets(Vec::new());
        };
        let keys: Vec<Val> = (keys.iter())
            .map(|n| self.value(n, Stands::default()))
            .collect();
        if keys.is_empty() {
            pipe.at_most(count);
        }
        let keys = Keys::by(keys.into_iter().map(|k| k.term).collect(), MissingKey::Same);
        plan.keep(Limit::stated(count), keys, pipe.order())
    }

    /// The limit that ends every query: the rule's, or the engine's.
    // unproved(pending #5242)
    pub(super) fn cut(
        &mut self,
        plan: Plan,
        query: &Query,
        pipe: &mut Pipe,
        context: Context,
    ) -> Plan {
        let (most, from) = match (context.limit, query.is_limited) {
            (Some(most), _) if most <= MOST_ROWS => (most, From::Rule),
            (Some(_), _) | (None, true) => (MOST_ROWS, From::Engine),
            (None, false) => (DEFAULT_ROWS, From::Default),
        };
        if pipe.most.is_some_and(|rows| rows <= most) {
            return plan;
        }
        plan.keep(Limit::by(from, most), Keys::None, pipe.order())
    }
}

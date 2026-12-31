//! `SORT`, `LIMIT`, and the limit that ends every query.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Expr, Key, Query, Says, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

use super::expr::{Lower, Rank, Stands, pure, terms};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, keeps, typed, whole_literal};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{
    Turns, at_most_rows, first_step, lemma_gives_first, lemma_gives_limit, lemma_gives_uncut,
    limit_step, order_says, turned,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::Flow;
use super::stats::end;
use super::value::{Ty, Val, number as read};
use super::{Context, DEFAULT_ROWS, MOST_ROWS};
use crate::form::{
    Argument, Boxed, Choice, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Why,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_term};
use crate::words::{BoxRows, Dir, MissingKey, Place, Truth};

verus! {

broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;

} // verus!

/// What a pipeline has at one point beside its columns.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Default)]
pub(super) struct Pipe {
    /// The columns a `SORT` put its keys in, which the next cut reads.
    pub(super) order: Vec<(String, Dir, Place)>,
    /// The most rows there can be.
    pub(super) most: Option<u32>,
}

verus! {

impl Pipe {
    /// The columns that the next cut reads.
    pub(super) open spec fn turns(self) -> Turns {
        self.order@.map_values(|k: (String, Dir, Place)| (k.0@, k.1, k.2))
    }
}

} // verus!
#[verus_verify]
impl Pipe {
    #[verus_spec(r =>
        ensures
            order_says(r, self.turns()),
    )]
    pub(super) fn order(&self) -> Order {
        let mut keys: Vec<(Term, Choice<Dir>, Choice<Place>)> =
            Vec::with_capacity(self.order.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.order@.len(),
                keys@.len() == i,
                forall|k: int| #![trigger keys@[k]]
                    0 <= k < i ==> {
                        &&& forall|x: means::Term| #[trigger]
                            says_term(keys@[k].0.formal(), x) ==> x == means::Term::Field(self.order@[k].0@, None)
                        &&& keys@[k].1.formal() == self.order@[k].1.formal()
                        &&& keys@[k].2.formal() == self.order@[k].2.formal()
                    },
            decreases self.order@.len() - i,
        ))]
        while i < self.order.len() {
            let (name, dir, place) = &self.order[i];
            keys.push((
                Term::field(name, None),
                Choice::of(*dir),
                Choice::of(*place),
            ));
            i += 1;
        }
        Order(keys)
    }

    /// The most rows there can be, once a `LIMIT` says one more.
    #[verus_spec(
        ensures
            final(self).order == old(self).order,
            final(self).most == Some(match old(self).most {
                Some(most) => if most < n { most } else { n },
                None => n,
            }),
    )]
    pub(super) fn at_most(&mut self, n: u32) {
        self.most = Some(match self.most {
            Some(most) if most < n => most,
            _ => n,
        });
    }
}

#[verus_verify]
impl Lower<'_> {
    // unproved(pending #5242)
    #[verus_verify(external_body)]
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
            // Of a list it is the least value or the greatest, which the engine is told.
            let way = Term::text(if last { "DESC" } else { "ASC" });
            let asked = vec![by.term.again(), way];
            let boxed = Term::boxed(pure("order of the field's type", asked));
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

    /// `LIMIT n BY …`, or one whose number is not read.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn limit_other(
        &mut self,
        plan: Plan,
        count: Val,
        most: Option<u32>,
        keys: &[Expr],
        pipe: &Pipe,
    ) -> Plan {
        let Some(count) = most else {
            let args = vec![Argument::Of(count.term)];
            let of = Boxed::new("LIMIT", Why::Unresolved, args);
            return Plan::boxed(of, vec![plan], BoxRows::Some).sets(Vec::new());
        };
        let keys = terms(self.values(keys, Stands::default()));
        plan.keep(
            Limit::stated(count),
            Keys::by(keys, MissingKey::Same),
            pipe.order(),
        )
    }

    /// `LIMIT`: the first rows, in the order of the last `SORT`.
    ///
    /// For every table that its input may give, put in an order that the sort allows,
    /// it gives the first rows of it: [`stages::limit_command`], and any of them where
    /// the query has no order there. The meaning of a `LIMIT n BY …` is not claimed.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            final(pipe).order == old(pipe).order,
            is_limit(*old(self), *count, keys@) ==> {
                &&& final(pipe).most == Some(match old(pipe).most {
                    Some(most) => if most < whole_literal(*count)->0 { most } else { whole_literal(*count)->0 as u32 },
                    None => whole_literal(*count)->0 as u32,
                })
                &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))]
                    gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))
                        ==> gives(
                            r.formal(),
                            h,
                            cols_of(old(self).env),
                            series,
                            turned(old(pipe).turns(), then(may, limit_step(h.t, *count))),
                        )
            },
    )]
    pub(super) fn limit(
        &mut self,
        plan: Plan,
        count: &Expr,
        keys: &[Expr],
        pipe: &mut Pipe,
    ) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost by = pipe.turns();
        }
        let nowhere = Stands {
            choosing: false,
            several: false,
            under_not: false,
        };
        let number = self.value(count, nowhere);
        // A number the query writes is read from its text, which says that it is one.
        let said = match &count.says {
            Says::Number(written) => match read(written) {
                Some((Constant::Int(n), _)) => Some(n),
                _ => None,
            },
            _ => number.int(),
        };
        #[expect(
            clippy::checked_conversions,
            reason = "vstd says what this comparison is"
        )]
        let most = match said {
            Some(n) if 0 <= n && n <= i64::from(u32::MAX) =>
            {
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "it is one of them"
                )]
                Some(n as u32)
            }
            _ => None,
        };
        let Some(most) = most else {
            return self.limit_other(plan, number, None, keys, pipe);
        };
        if !keys.is_empty() {
            return self.limit_other(plan, number, Some(most), keys, pipe);
        }
        pipe.at_most(most);
        let order = pipe.order();
        proof_decl! { let ghost turns = order; }
        let made = plan.keep(Limit::stated(most), Keys::None, order);
        proof! {
            if is_limit(before, *count, keys@) {
                assert(pipe.turns() == by);
                lemma_keep_members(made.formal(), input, most.formal(), turns);
                assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #[trigger] gives(input, h, cols_of(before.env), series, turned(by, may))
                    implies gives(
                        made.formal(),
                        h,
                        cols_of(before.env),
                        series,
                        turned(by, then(may, limit_step(h.t, *count))),
                    ) by {
                    lemma_gives_limit(
                        input, turns, by, *count, most, made.formal(), h, cols_of(before.env), series, may,
                    );
                }
            }
        }
        made
    }

    /// The limit that ends every query: the rule's, or the engine's.
    ///
    /// It takes the first rows, in the order of the last `SORT`; where there can be no
    /// more of them, it leaves the plan as it is.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))]
                gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))
                    && (old(pipe).most matches Some(most) ==> at_most_rows(may, most as nat))
                    ==> gives(
                        r.formal(),
                        h,
                        cols_of(old(self).env),
                        series,
                        turned(old(pipe).turns(), then(may, first_step(last_cut(context, query.is_limited) as int))),
                    ),
    )]
    #[expect(clippy::collapsible_if, reason = "Verus does not take let chains")]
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
        proof_decl! {
            let ghost input = plan.formal();
            let ghost by = pipe.turns();
            let ghost cols = cols_of(self.env);
        }
        if let Some(rows) = pipe.most {
            if rows <= most {
                proof! {
                    assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #[trigger] gives(input, h, cols, series, turned(by, may)) && at_most_rows(may, rows as nat)
                        implies gives(input, h, cols, series, turned(by, then(may, first_step(most as int)))) by {
                        lemma_gives_uncut(input, by, most as int, rows as nat, h, cols, series, may);
                    }
                }
                return plan;
            }
        }
        let order = pipe.order();
        proof_decl! { let ghost turns = order; }
        let made = plan.keep(Limit::by(from, most), Keys::None, order);
        proof! {
            let count = by_whom(most.formal(), from);
            lemma_keep_members(made.formal(), input, count, turns);
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #[trigger] gives(input, h, cols, series, turned(by, may))
                implies gives(made.formal(), h, cols, series, turned(by, then(may, first_step(most as int)))) by {
                lemma_gives_first(input, count, turns, by, most, made.formal(), h, cols, series, may);
            }
        }
        made
    }
}

verus! {

/// A `LIMIT` that says how many rows, as Elasticsearch takes them: a number that is no
/// fraction, which its parser refuses past 2^31 (measured: `LIMIT 3000000000`).
pub(super) open spec fn is_limit(l: Lower<'_>, count: Expr, keys: Seq<Expr>) -> bool {
    &&& l.aggs is None
    &&& keys.len() == 0
    &&& count.says is Number
    &&& typed(cols_of(l.env), count)
    &&& whole_literal(count) matches Some(n) && 0 <= n <= u32::MAX
}

/// How many rows the end of a query keeps.
pub(super) open spec fn last_cut(context: Context, is_limited: bool) -> u32 {
    match context.limit {
        Some(most) => if most <= MOST_ROWS {
            most
        } else {
            MOST_ROWS
        },
        None => if is_limited {
            MOST_ROWS
        } else {
            DEFAULT_ROWS
        },
    }
}

/// What is under each name of a `keep` that has no `per`.
proof fn lemma_keep_members(node: Json, input: Json, count: Json, order: Order)
    requires
        is_node(
            node,
            "keep"@,
            seq![("input"@, input), ("n"@, count), ("per"@, each(Keys::<Term>::None.of()))]
                + Keys::<Term>::None.options() + seq![("order"@, order.chosen())],
        ),
    ensures
        is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, count),
                ("per"@, Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
{
    assert(each(Keys::<Term>::None.of()) == Json::List(Seq::empty())) by {
        assert(each(Keys::<Term>::None.of())->List_0 =~= Seq::empty());
    }
    assert(seq![("input"@, input), ("n"@, count), ("per"@, each(Keys::<Term>::None.of()))] + Keys::<
        Term,
    >::None.options() + seq![("order"@, order.chosen())] =~= seq![
        ("input"@, input),
        ("n"@, count),
        ("per"@, Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ]);
}

} // verus!

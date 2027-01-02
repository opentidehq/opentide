//! `SORT`, `LIMIT`, and the limit that ends every query.
//!
//! Verus: proved in #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Expr, Key, Pipeline, Query, Says, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::carries;
use super::columns::has_name;
#[cfg(verus_keep_ghost)]
use super::columns_proof::{texts_in, tidy};
use super::compared::is_in;
#[cfg(verus_keep_ghost)]
use super::compared_proof::held;
use super::expr::{Lower, Rank, Stands, terms, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, cols_of, extends, fits_64, keeps, keeps_all_but_carried, mapping_of, typed,
    whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::keyed_proof::{
    asked_way, engine_key, key_of, key_ready, lemma_end_worth, lemma_low_worth, lemma_own_key,
    lemma_text_there, low_of, own_key,
};
#[cfg(verus_keep_ghost)]
use super::limited_proof::{covers_limit, lemma_gives_limit_by, limit_by_step};
use super::lists::some_here;
#[cfg(verus_keep_ghost)]
use super::lists_proof::{lemma_listing, lemma_open_worth};
#[cfg(verus_keep_ghost)]
use super::ordered_proof::in_text;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{
    Turns, at_most_rows, first_step, lemma_gives_first, lemma_gives_limit, lemma_gives_uncut,
    limit_step, order_says, sort_column, turned,
};
#[cfg(verus_keep_ghost)]
use super::sorting_proof::{covers_sort, keys_static};
#[cfg(verus_keep_ghost)]
use super::sorts_proof::{
    branch_reads, key_terms, lemma_gives_mixed, lemma_more_names, lemma_more_terms,
    lemma_names_carry, lemma_no_terms, lemma_sort_made, mixed_step, names_stand, some_reach_end,
    sort_left, terms_give, times, ways_stand,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, series_stats};
#[cfg(verus_keep_ghost)]
use super::turned_proof::{sort_step, way_of};
use super::value::{Ty, Val, number as read};
use super::{Context, DEFAULT_ROWS, DEFAULT_SERIES, MOST_ROWS, MOST_SERIES};
use crate::eql::value::decimal;
use crate::form::{
    Argument, Boxed, Choice, Constant, From, Keys, Limit, Order, Plan, Predicate, Term, Why,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen, Value as _};
use crate::index::pure as engine_box;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth};
#[cfg(verus_keep_ghost)]
use crate::told::{gives as gives_term, lemma_asks_worth, lemma_constant_worth, worth};
use crate::words::{BoxRows, Dir, MissingKey, Place};

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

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
/// Whether the query is a `TS` with a `STATS`, of which the engine gives more rows.
#[verus_spec(r =>
    ensures
        r == series_stats(steps@),
)]
fn is_series_stats(steps: &[Step]) -> bool {
    if steps.is_empty() {
        return false;
    }
    let is_series = match &steps[0].does {
        Does::From(source) => source.is_series,
        _ => false,
    };
    let mut has_stats = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            has_stats == exists|k: int| 0 <= k < i && (#[trigger] steps@[k]).does is Stats,
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        has_stats = has_stats || matches!(steps[i].does, Does::Stats(_));
        i += 1;
    }
    is_series && has_stats
}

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

/// The least of the values of a sort key, or the greatest, as a module orders them:
/// [`own_key`].
#[verus_verify]
#[verus_spec(r =>
    ensures
        plainly(of.term.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of.term, at, v) && (of.one ==> !(v is List)) && fits_64(listed(v).len() as int)
                ==> worth(w, r, at, own_key(v, greatest)),
)]
pub(super) fn end(of: Val, greatest: bool) -> Term {
    if of.one {
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger]
                worth(w, of.term, at, v) && !(v is List) implies worth(w, of.term, at, own_key(v, greatest)) by {
                if !(v is Missing) {
                    lemma_own_key(v, greatest);
                    assert(own_key(v, greatest) == v);
                }
            }
        }
        return of.term;
    }
    proof_decl! { let ghost given = of.term; }
    let at = Term::constant(Constant::Int(if greatest { -1 } else { 0 }));
    let args = vec![of.term];
    proof_decl! { let ghost taken = args@; }
    let all = Term::call("list_sort", args);
    proof_decl! { let ghost all_of = all; }
    let sorted = some_here(all, of.ty).term;
    let ends = vec![sorted, at];
    proof_decl! { let ghost last = ends@; }
    let r = Term::call("get", ends);
    proof! {
        assert(taken =~= seq![given]);
        assert(last =~= seq![sorted, at]);
        lemma_listing(all_of, "list_sort"@, taken);
        lemma_listing(r, "get"@, last);
        reveal_strlit("list_sort");
        reveal_strlit("get");
        reveal_strlit("list_concat");
        reveal_strlit("list_distinct");
        reveal_strlit("slice");
        assert forall|w: World, here: Scope, v: Value| #[trigger]
            worth(w, given, here, v) && fits_64(listed(v).len() as int) implies worth(
            w,
            r,
            here,
            own_key(v, greatest),
        ) by {
            let place = if greatest { -1 } else { 0 };
            lemma_constant_worth(w, Constant::Int(place as i64), at, here);
            lemma_end_worth(w, here, given, all_of, sorted, at, r, v, greatest);
        }
    }
    r
}

/// Whether a branch of a `FORK` reads the order of its rows: [`branch_reads`].
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == branch_reads(steps@),
)]
fn reads_order(steps: &[Step]) -> Option<bool> {
    let mut i = 0;
    proof! { assert(steps@.skip(0) =~= steps@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            branch_reads(steps@) == branch_reads(steps@.skip(i as int)),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof! { assert(steps@.skip(i as int).skip(1) =~= steps@.skip(i + 1)); }
        match &steps[i].does {
            Does::Limit(..) | Does::Expand(_) | Does::Fork(_) => return Some(true),
            Does::Sort(_) | Does::Join(_) => return Some(false),
            Does::Stats(of) if !of.is_inline => return Some(false),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Whether the rows of some branch keep the order before the `FORK`, or `None` where a branch
/// reads it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is None <==> exists|i: int| 0 <= i < of@.len() && branch_reads((#[trigger] of@[i]).steps@) == Some(true),
        r matches Some(some) ==> some == some_reach_end(of@),
)]
fn ends_in_order(of: &[Pipeline]) -> Option<bool> {
    let mut some = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            some == exists|k: int| 0 <= k < i && branch_reads((#[trigger] of@[k]).steps@) is None,
            forall|k: int| 0 <= k < i ==> branch_reads((#[trigger] of@[k]).steps@) != Some(true),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        match reads_order(&of[i].steps) {
            Some(true) => {
                proof! { assert(branch_reads(of@[i as int].steps@) == Some(true)); }
                return None;
            }
            Some(false) => {}
            None => {
                proof! { assert(branch_reads(of@[i as int].steps@) is None); }
                some = true;
            }
        }
        i += 1;
    }
    Some(some)
}

/// Why nothing reads the order of a `SORT`, where nothing does: [`sort_left`].
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is Some <==> sort_left(rest@, most, last_cut),
)]
pub(super) fn left_out(rest: &[Step], most: Option<u32>, last_cut: u32) -> Option<&'static str> {
    let mut now = most;
    let mut i = 0;
    proof! {
        reveal(sort_left);
        assert(rest@.skip(0) =~= rest@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rest@.len(),
            sort_left(rest@, most, last_cut) == sort_left(rest@.skip(i as int), now, last_cut),
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        proof! {
            reveal(sort_left);
            assert(rest@.skip(i as int).skip(1) =~= rest@.skip(i + 1));
        }
        match &rest[i].does {
            Does::Limit(..) | Does::Expand(_) => return None,
            Does::Sort(_) => {
                return Some("Another SORT follows before anything reads the order.");
            }
            Does::Stats(of) if !of.is_inline => return Some("An aggregation reads no order."),
            Does::Join(_) => {
                return Some("Nobody says that the next command keeps the order.");
            }
            Does::Fork(branches) => match ends_in_order(branches) {
                None => return None,
                Some(false) => return Some("No branch of the FORK reads the order or keeps it."),
                Some(true) => now = most_times(now, branches.len()),
            },
            _ => {}
        }
        i += 1;
    }
    match now {
        Some(most) if most <= last_cut => Some("It orders the rows a result shows, and cuts none."),
        _ => None,
    }
}

/// The most rows that `n` branches give, each of which has at most `most`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == times(most, n as nat),
)]
fn most_times(most: Option<u32>, n: usize) -> Option<u32> {
    let most = u64::from(most?);
    let n = u64::try_from(n).ok()?;
    let most = most.checked_mul(n)?;
    u32::try_from(most).ok()
}

/// The number that a `LIMIT` writes.
#[verus_verify]
#[verus_spec]
fn said(count: &Expr) -> Option<u32> {
    #[expect(clippy::manual_let_else, reason = "the form the proof reads")]
    let written = match &count.says {
        Says::Number(written) => written,
        _ => return None,
    };
    match read(written) {
        Some((Constant::Int(n), _)) => u32::try_from(n).ok(),
        _ => None,
    }
}

/// The most rows there can be behind some commands, where there are at most `most` before, as
/// far as the query's text says it.
#[verus_verify]
#[verus_spec]
pub(super) fn most_behind(steps: &[Step], most: Option<u32>) -> Option<u32> {
    let mut pipe = Pipe {
        order: Vec::new(),
        most,
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        match &steps[i].does {
            Does::Limit(count, keys) if keys.is_empty() => {
                if let Some(n) = said(count) {
                    pipe.at_most(n);
                }
            }
            Does::Row(_) => pipe.most = Some(1),
            Does::Stats(of) if !of.is_inline => {
                pipe.most = if of.by.is_empty() { Some(1) } else { None };
            }
            Does::Expand(_) | Does::Join(_) | Does::Fork(_) | Does::From(_) => pipe.most = None,
            _ => {}
        }
        i += 1;
    }
    pipe.most
}

#[verus_verify]
impl Lower<'_> {
    /// The columns that a `SORT` writes of the value of one key: what its order goes by, and
    /// before it, for an address, whether it comes before every IPv4 one.
    #[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
    #[verus_spec(r =>
        ensures
            r.0 is Some == (by.ty is Ip && by.one),
            forall|w: World, at: Scope, v: Value| #[trigger]
                held(w, at, by, v) && admits(w.module, w.env) && key_ready(by.ty, v) ==> {
                    &&& worth(w, r.1, at, key_of(w.env, by.ty, mapping_of(by), by.one, v, greatest))
                    &&& r.0 matches Some(low) ==> worth(w, low, at, low_of(v))
                },
    )]
    fn sort_key(&self, by: Val, greatest: bool) -> (Option<Term>, Term) {
        proof_decl! { let ghost given = by; }
        let rank = self.rank(&by);
        if matches!(by.ty, Ty::Ip) && by.one {
            // These come before every IPv4 address.
            let low = is_in(&by, "::/80");
            let there = Predicate::present(by.term.again());
            let zero = whole(0);
            let first = whole(1);
            proof_decl! {
                let ghost low_of_it = low;
                let ghost there_of_it = there;
                let ghost zero_of_it = zero;
                let ghost first_of_it = first;
            }
            let cases = vec![(low, zero), (there, first)];
            proof! { assert(cases@ =~= seq![(low_of_it, zero_of_it), (there_of_it, first_of_it)]); }
            let made = Term::choose(cases, None);
            proof! {
                assert forall|w: World, at: Scope, v: Value| #[trigger]
                    held(w, at, given, v) && admits(w.module, w.env) && key_ready(given.ty, v)
                    implies worth(w, made, at, low_of(v)) && worth(w, given.term, at, v) by {
                    assert(elsewhere(at, at));
                    assert(stays_truth(w, low_of_it, at, in_text(w, v, "::/80"@)));
                    lemma_low_worth(
                        w, at, low_of_it, there_of_it, given.term, zero_of_it, first_of_it, made, v,
                    );
                }
            }
            return (Some(made), by.term);
        }
        // Of a list it is the least value or the greatest, which the engine is told.
        let way = Term::text(if greatest { "DESC" } else { "ASC" });
        proof_decl! { let ghost way_of_it = way; }
        let asked = vec![by.term.again(), way];
        proof_decl! { let ghost asks_these = asked@; }
        let boxed = engine_box("order of the field's type", asked);
        proof_decl! { let ghost boxed_of_it = boxed; let ghost how = rank; }
        let own = end(by, greatest);
        proof_decl! { let ghost own_of_it = own; }
        let r = match rank {
            Rank::Own => own,
            Rank::Other => boxed,
            Rank::Open(why) => Term::open(&why, own, boxed),
        };
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger]
                held(w, at, given, v) && admits(w.module, w.env) && key_ready(given.ty, v)
                implies worth(
                w,
                r,
                at,
                key_of(w.env, given.ty, mapping_of(given), given.one, v, greatest),
            ) by {
                assert(elsewhere(at, at));
                assert(worth(w, given.term, at, v));
                lemma_text_there(w, way_of_it, at, asked_way(v, greatest)[1]->Str_0);
                assert(worth(w, own_of_it, at, own_key(v, greatest)));
                let values = asked_way(v, greatest);
                assert(worth(w, asks_these[0], at, values[0]));
                assert(worth(w, asks_these[1], at, values[1]));
                assert forall|x: means::Term| #[trigger] says_term(boxed_of_it.formal(), x) implies gives_term(
                    w,
                    x,
                    at,
                    engine_key(w.env, v, greatest),
                ) by {
                    lemma_asks_worth(w, x, "order of the field's type"@, asks_these, at, values);
                }
                match how {
                    Rank::Open(why) => {
                        lemma_open_worth(
                            w, r, why, own_of_it, boxed_of_it, at,
                            key_of(w.env, given.ty, mapping_of(given), given.one, v, greatest),
                        );
                    },
                    _ => {},
                }
            }
        }
        (None, r)
    }

    /// The names of the columns of the next key: its own, and the one before it that an
    /// address takes. No key has them yet.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            *final(self) == (Lower { named: final(self).named, ..*old(self) }),
            sort_column(r.0@) && sort_column(r.1@) && r.0@ != r.1@,
            !texts_in(used@).contains(r.0@),
            !texts_in(used@).contains(r.1@),
    )]
    pub(super) fn sort_names(&mut self, used: &[String]) -> (String, String) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == (Lower { named: self.named, ..*old(self) }),
        ))]
        loop {
            self.named = self.named.wrapping_add(1);
            let mut own = String::new();
            own.push_str("$sort.");
            decimal(self.named as u64, &mut own);
            let mut low = own.clone();
            low.push_str(".low");
            proof! {
                reveal_strlit(".low");
                let head = "$sort."@;
                assert(own@ =~= head + opentide_semantics::text::decimal(self.named as nat));
                assert(own@.take(head.len() as int) =~= head);
                assert(low@.take(head.len() as int) =~= head);
                assert(low@.len() == own@.len() + 4);
            }
            if !has_name(used, &own) && !has_name(used, &low) {
                return (own, low);
            }
        }
    }

    /// `SORT`: each row with the columns of its keys, which the next cut reads.
    ///
    /// For every table that its input may give, in any order that these columns allow, it
    /// gives what [`stages::sort_command`](super::stages::sort_command) says. Where nothing
    /// reads the order ([`sort_left`]) the plan stays as it is, and it gives the rows in any
    /// order.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
    #[verus_spec(r =>
        ensures
            keeps_all_but_carried(*old(self), *final(self)),
            final(pipe).most == old(pipe).most,
            carries(texts_in(final(self).carried@), final(pipe).turns()),
            sort_left(rest@, old(pipe).most, old(self).last_cut) ==> {
                &&& final(pipe).turns() == Seq::<(Text, Dir, Place)>::empty()
                &&& r.formal() == plan.formal()
                &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))]
                    gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))
                        ==> gives(
                            r.formal(),
                            h,
                            cols_of(old(self).env),
                            series,
                            turned(final(pipe).turns(), then(may, mixed_step())),
                        )
            },
            old(self).aggs is None && !sort_left(rest@, old(pipe).most, old(self).last_cut) ==> exists|flags: Seq<bool>|
                #![trigger flags.len()]
                flags.len() == keys@.len() && forall|
                h: How,
                series: bool,
                may: spec_fn(Flow) -> bool,
            |
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may)), keys_static(h.t, cols_of(old(self).env), keys@, flags)]
                h.t.text == old(self).text@ && h.named == old(self).s.named()
                    && gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))
                    && tidy(plan.formal(), h, cols_of(old(self).env))
                    && keys_static(h.t, cols_of(old(self).env), keys@, flags)
                    && covers_sort(plan.formal(), h, cols_of(old(self).env), keys@) ==> {
                    let more = How { t: h.t, named: final(self).s.named() };
                    &&& gives(
                        r.formal(),
                        more,
                        cols_of(old(self).env),
                        series,
                        turned(final(pipe).turns(), then(may, sort_step(h.t, keys@))),
                    )
                    &&& tidy(r.formal(), more, cols_of(old(self).env))
                },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    pub(super) fn sort(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        keys: &[Key],
        rest: &[Step],
        pipe: &mut Pipe,
    ) -> Plan {
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
            let ghost had = pipe.turns();
            let ghost cols = cols_of(self.env);
        }
        let because = left_out(rest, pipe.most, self.last_cut);
        self.carried.clear();
        pipe.order.clear();
        proof! {
            assert(pipe.turns() =~= Seq::empty());
            assert(texts_in(self.carried@) =~= Seq::empty());
        }
        if let Some(because) = because {
            self.s.leave_out(at, because);
            proof! {
                assert(extends(start, *self));
                assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #[trigger] gives(input, h, cols, series, turned(had, may))
                    implies gives(input, h, cols, series, turned(pipe.turns(), then(may, mixed_step()))) by {
                    lemma_gives_mixed(input, h, cols, series, had, may);
                }
            }
            return plan;
        }
        // A query in a key has columns of its own.
        let mut carried: Vec<String> = Vec::new();
        let mut set: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost mut flags: Seq<bool> = Seq::empty(); }
        proof! {
            lemma_no_terms(start, flags);
            assert(keys@.take(0) =~= Seq::empty());
            assert(set@ =~= Seq::empty());
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                flags.len() == i,
                keeps_all_but_carried(start, *self),
                start == *old(self),
                pipe.most == old(pipe).most,
                terms_give(start, set@, keys@.take(i as int), flags),
                ways_stand(start, pipe.turns(), keys@.take(i as int), flags),
                names_stand(set@, pipe.turns(), carried@),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let key = &keys[i];
            let dir = if key.is_descending {
                Dir::Desc
            } else {
                Dir::Asc
            };
            let is_first = match key.nulls_first {
                Some(first) => first,
                None => key.is_descending,
            };
            let place = if is_first { Place::First } else { Place::Last };
            let nowhere = Stands {
                choosing: false,
                several: false,
                under_not: false,
            };
            proof_decl! {
                let ghost read = *self;
                let ghost carried_then = carried@;
                let ghost by_then = pipe.turns();
                let ghost set_then = set@;
                let ghost mut add: Seq<(String, Term)> = Seq::empty();
                let ghost mut carry: Seq<String> = Seq::empty();
            }
            let by = self.value(&key.by, nowhere);
            proof_decl! { let ghost of = by; }
            let (name, first) = self.sort_names(&carried);
            let (low, term) = self.sort_key(by, key.is_descending);
            if let Some(low) = low {
                let again = first.clone();
                proof! { carry = carry.push(again); }
                carried.push(again);
                pipe.order.push((first.clone(), dir, place));
                set.push((first, low));
                proof! { add = add.push((first, low)); }
            }
            let again = name.clone();
            proof! { carry = carry.push(again); }
            carried.push(again);
            pipe.order.push((name.clone(), dir, place));
            set.push((name, term));
            proof! {
                add = add.push((name, term));
                let more = Seq::new(add.len(), |n: int| (add[n].0@, dir, place));
                assert(set@ =~= set_then + add);
                assert(pipe.turns() =~= by_then + more);
                assert(carried@ =~= carried_then + carry);
                assert(names_stand(add, more, carry));
                lemma_more_names(set_then, by_then, carried_then, add, more, carry);
                assert((dir, place) == way_of(*key));
                assert(key_terms(of, *key, add));
                lemma_more_terms(start, read, of, keys@.take(i as int), flags, *key, set_then, add, by_then, more);
                assert(keys@.take(i as int).push(*key) =~= keys@.take(i + 1));
                flags = flags.push(of.one);
            }
            i += 1;
        }
        proof! {
            assert(keys@.take(i as int) =~= keys@);
            lemma_names_carry(set@, pipe.turns(), carried@);
        }
        self.carried = carried;
        let made = plan.map(set);
        proof! {
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols, series, turned(had, may)), keys_static(h.t, cols, keys@, flags)]
                h.t.text == start.text@ && h.named == start.s.named()
                    && gives(input, h, cols, series, turned(had, may)) && tidy(input, h, cols)
                    && keys_static(h.t, cols, keys@, flags) && covers_sort(input, h, cols, keys@)
                    && start.aggs is None implies {
                    let more = How { t: h.t, named: self.s.named() };
                    &&& gives(made.formal(), more, cols, series, turned(pipe.turns(), then(may, sort_step(h.t, keys@))))
                    &&& tidy(made.formal(), more, cols)
                } by {
                lemma_sort_made(
                    start, input, made.formal(), set@, had, pipe.turns(), carried@, h,
                    How { t: h.t, named: self.s.named() }, series, keys@, flags, may,
                );
            }
            assert(flags.len() == keys@.len());
        }
        made
    }

    /// A `LIMIT` whose number is not read: a question to the engine.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
    )]
    fn limit_unread(&mut self, plan: Plan, count: Val) -> Plan {
        let args = vec![Argument::Of(count.term)];
        let of = Boxed::new("LIMIT", Why::Unresolved, args);
        Plan::boxed(of, vec![plan], BoxRows::Some).sets(Vec::new())
    }

    /// `LIMIT n BY …`: the first rows of each key, in the order of the last `SORT`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verus_verify(spinoff_prover))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool, of: Expr|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(pipe.turns(), may)), whole_literal(of)]
                old(self).aggs is None && keys@.len() > 0 && all_proved(keys@)
                    && (forall|i: int| 0 <= i < keys@.len() ==> !written_only(#[trigger] keys@[i]))
                    && of.says is Number && whole_literal(of) == Some(count as int)
                    && h.t.text == old(self).text@ && h.named.is_prefix_of(old(self).s.named())
                    && gives(plan.formal(), h, cols_of(old(self).env), series, turned(pipe.turns(), may))
                    && covers_limit(plan.formal(), h, cols_of(old(self).env), keys@) ==> {
                    let more = How { t: h.t, named: final(self).s.named() };
                    &&& gives(
                        r.formal(),
                        more,
                        cols_of(old(self).env),
                        series,
                        turned(pipe.turns(), then(may, limit_by_step(h.t, of, keys@))),
                    )
                    &&& tidy(plan.formal(), h, cols_of(old(self).env)) ==> tidy(r.formal(), more, cols_of(old(self).env))
                },
    )]
    fn limit_by(&mut self, plan: Plan, count: u32, keys: &[Expr], pipe: &Pipe) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
        }
        let nowhere = Stands {
            choosing: false,
            several: false,
            under_not: false,
        };
        let values = self.values(keys, nowhere);
        proof_decl! { let ghost given = values@; }
        let per = terms(values);
        proof_decl! { let ghost terms_of = per@; }
        let order = pipe.order();
        proof_decl! { let ghost turns = order; }
        let made = plan.keep(Limit::stated(count), Keys::by(per, MissingKey::Same), order);
        proof! {
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool, of: Expr|
                #![trigger gives(input, h, cols, series, turned(pipe.turns(), may)), whole_literal(of)]
                before.aggs is None && keys@.len() > 0 && all_proved(keys@)
                    && (forall|i: int| 0 <= i < keys@.len() ==> !written_only(#[trigger] keys@[i]))
                    && of.says is Number && whole_literal(of) == Some(count as int)
                    && h.t.text == before.text@ && h.named.is_prefix_of(before.s.named())
                    && gives(input, h, cols, series, turned(pipe.turns(), may))
                    && covers_limit(input, h, cols, keys@) implies {
                    let more = How { t: h.t, named: self.s.named() };
                    &&& gives(made.formal(), more, cols, series, turned(pipe.turns(), then(may, limit_by_step(h.t, of, keys@))))
                    &&& tidy(input, h, cols) ==> tidy(made.formal(), more, cols)
                } by {
                lemma_prefix(h.named, before.s.named(), self.s.named());
                lemma_by_members(made.formal(), input, count.formal(), terms_of, turns);
                lemma_gives_limit_by(
                    before, given, of, keys@, input, turns, pipe.turns(), count, made.formal(), h,
                    How { t: h.t, named: self.s.named() }, series, may,
                );
            }
        }
        made
    }

    /// `LIMIT`: the first rows, in the order of the last `SORT`.
    ///
    /// For every table that its input may give, put in an order that the sort allows,
    /// it gives the first rows of it: [`stages::limit_command`], and any of them where
    /// the query has no order there; with `BY …`, those of each key
    /// ([`stages::limited_by`](super::stages::limited_by)).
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
                        ) && (tidy(plan.formal(), h, cols_of(old(self).env))
                            ==> tidy(r.formal(), h, cols_of(old(self).env)))
            },
            is_limit_by(*old(self), *count, keys@) ==> {
                &&& final(pipe).most == old(pipe).most
                &&& forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))]
                    h.t.text == old(self).text@ && h.named == old(self).s.named()
                        && gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))
                        && covers_limit(plan.formal(), h, cols_of(old(self).env), keys@) ==> {
                        let more = How { t: h.t, named: final(self).s.named() };
                        &&& gives(
                            r.formal(),
                            more,
                            cols_of(old(self).env),
                            series,
                            turned(old(pipe).turns(), then(may, limit_by_step(h.t, *count, keys@))),
                        )
                        &&& tidy(plan.formal(), h, cols_of(old(self).env))
                            ==> tidy(r.formal(), more, cols_of(old(self).env))
                    }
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
            return self.limit_unread(plan, number);
        };
        if !keys.is_empty() {
            proof_decl! { let ghost mid = *self; }
            let made = self.limit_by(plan, most, keys, pipe);
            proof! {
                if is_limit_by(before, *count, keys@) {
                    assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(input, h, cols_of(before.env), series, turned(by, may))]
                        h.t.text == before.text@ && h.named == before.s.named()
                            && gives(input, h, cols_of(before.env), series, turned(by, may))
                            && covers_limit(input, h, cols_of(before.env), keys@) implies {
                            let more = How { t: h.t, named: self.s.named() };
                            &&& gives(made.formal(), more, cols_of(before.env), series, turned(by, then(may, limit_by_step(h.t, *count, keys@))))
                            &&& tidy(input, h, cols_of(before.env)) ==> tidy(made.formal(), more, cols_of(before.env))
                        } by {
                        assert(extends(before, mid));
                        assert(gives(input, h, cols_of(mid.env), series, turned(by, may)));
                        assert(whole_literal(*count) == Some(most as int));
                    }
                }
            }
            return made;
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
                    ) && (tidy(input, h, cols_of(before.env)) ==> tidy(made.formal(), h, cols_of(before.env))) by {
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
                        turned(old(pipe).turns(), then(may, first_step(last_cut(context, query.is_limited, series_stats(query.main.steps@)) as int))),
                    ) && (tidy(plan.formal(), h, cols_of(old(self).env))
                        ==> tidy(r.formal(), h, cols_of(old(self).env))),
    )]
    #[expect(clippy::collapsible_if, reason = "Verus does not take let chains")]
    pub(super) fn cut(
        &mut self,
        plan: Plan,
        query: &Query,
        pipe: &mut Pipe,
        context: Context,
    ) -> Plan {
        let (default_rows, most_rows) = if is_series_stats(&query.main.steps) {
            (DEFAULT_SERIES, MOST_SERIES)
        } else {
            (DEFAULT_ROWS, MOST_ROWS)
        };
        let (most, from) = match (context.limit, query.is_limited) {
            (Some(most), _) if most <= most_rows => (most, From::Rule),
            (Some(_), _) | (None, true) => (most_rows, From::Engine),
            (None, false) => (default_rows, From::Default),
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
                implies gives(made.formal(), h, cols, series, turned(by, then(may, first_step(most as int))))
                    && (tidy(input, h, cols) ==> tidy(made.formal(), h, cols)) by {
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

/// A `LIMIT n BY …` whose keys are proved, none of them a `*`.
pub(super) open spec fn is_limit_by(l: Lower<'_>, count: Expr, keys: Seq<Expr>) -> bool {
    &&& l.aggs is None
    &&& keys.len() > 0
    &&& all_proved(keys)
    &&& forall|i: int| 0 <= i < keys.len() ==> !written_only(#[trigger] keys[i])
    &&& count.says is Number
    &&& typed(cols_of(l.env), count)
    &&& whole_literal(count) matches Some(n) && 0 <= n <= u32::MAX
}

/// How many rows the end of a query keeps.
pub(super) open spec fn last_cut(context: Context, is_limited: bool, series: bool) -> u32 {
    let (default_rows, most_rows) = if series {
        (DEFAULT_SERIES, MOST_SERIES)
    } else {
        (DEFAULT_ROWS, MOST_ROWS)
    };
    match context.limit {
        Some(most) => if most <= most_rows {
            most
        } else {
            most_rows
        },
        None => if is_limited {
            most_rows
        } else {
            default_rows
        },
    }
}

/// What stands in front of some stands in front of those with more behind them.
proof fn lemma_prefix<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == c.subrange(
        0,
        a.len() as int,
    )[i] by {
        assert(a[i] == b.subrange(0, a.len() as int)[i]);
        assert(b[i] == c.subrange(0, b.len() as int)[i]);
    }
    assert(a =~= c.subrange(0, a.len() as int));
}

/// What is under each name of a `keep` that has keys.
proof fn lemma_by_members(node: Json, input: Json, count: Json, per: Seq<Term>, order: Order)
    requires
        is_node(
            node,
            "keep"@,
            seq![("input"@, input), ("n"@, count), ("per"@, each(per))] + seq![
                ("missing_key"@, MissingKey::Same.chosen()),
            ] + seq![("order"@, order.chosen())],
        ),
    ensures
        is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, count),
                ("per"@, each(per)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("order"@, order.formal()),
            ],
        ),
{
    assert(seq![("input"@, input), ("n"@, count), ("per"@, each(per))] + seq![
        ("missing_key"@, MissingKey::Same.chosen()),
    ] + seq![("order"@, order.chosen())] =~= seq![
        ("input"@, input),
        ("n"@, count),
        ("per"@, each(per)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("order"@, order.formal()),
    ]);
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

//! `x IN (FROM …)` in an `AND` or `OR` under a `NOT`: what the run is asked beside the `WHERE`.
//!
//! Elasticsearch runs the query in parentheses first. Where it gives rows and only nulls, the
//! `IN` is a null before a row is read, and its optimizer then takes the `AND` or `OR` away
//! around it ([`meaning::null_decides`]). Which rows a `NOT` of that keeps is not what the
//! truth of each row says, so the module asks the engine of such a run
//! ([`Lower::or_asked`]), and only of such a run.
//!
//! Verus: proved in #5242

use opentide_esql::reading::{Expr, Pipeline, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::as_truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::condition_proof::{lemma_stays_all, lemma_stays_any, lemma_stays_not};
use super::expr::{Lower, pure_of};
#[cfg(verus_keep_ghost)]
use super::fits::{covered, finds_in, fits, said_of, steady_under, truth_of, written_only};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, null_decides, null_found, one_column};
use super::queried::{found_name, more_rows, some};
#[cfg(verus_keep_ghost)]
use super::queried_proof::{
    found_under, has_null, has_some, lemma_all_two, lemma_any_two, lemma_counts, reads_found,
    says_above, says_more,
};
#[cfg(verus_keep_ghost)]
use super::staged::{chooses, choosing, events_seen};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{box_says, lemma_dressed_term, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{as_known, comes_to, lemma_truth_comes, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::lemma_row_box_gives;
#[cfg(verus_keep_ghost)]
use crate::words::{OnFailure, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{any, not};

verus! {

/// Whether a predicate is false in each run that the null of none of these queries decides.
spec fn doubts_of(r: Predicate, of: Expr, under: bool, beside: bool) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger null_decides(q, of, under, beside), stays_truth(w, r, at, Truth::False)]
        q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && finds_in(w, of)
            && !null_decides(q, of, under, beside) ==> stays_truth(w, r, at, Truth::False)
}

/// The same of each of some from this one on, which were put behind others.
spec fn all_doubt(
    before: Seq<Predicate>,
    after: Seq<Predicate>,
    of: Expr,
    under: bool,
    beside: bool,
) -> bool {
    &&& before.len() <= after.len()
    &&& forall|k: int| 0 <= k < before.len() ==> #[trigger] after[k] == before[k]
    &&& forall|k: int|
        before.len() <= k < after.len() ==> doubts_of(#[trigger] after[k], of, under, beside)
}

/// What doubts a part of an `AND` or `OR` doubts the whole.
proof fn lemma_part_doubts(
    r: Predicate,
    of: Expr,
    parts: Seq<Expr>,
    i: int,
    under: bool,
    beside: bool,
)
    requires
        (of.says matches Says::All(those) && those@ == parts) || (of.says matches Says::Any(those)
            && those@ == parts),
        0 <= i < parts.len(),
        doubts_of(r, parts[i], under, under),
    ensures
        doubts_of(r, of, under, beside),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger null_decides(q, of, under, beside), stays_truth(w, r, at, Truth::False)]
        q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && finds_in(w, of)
            && !null_decides(q, of, under, beside) implies stays_truth(w, r, at, Truth::False) by {
        assert(finds_in(w, parts[i]));
        assert(!null_decides(q, parts[i], under, under));
    }
}

/// Whether a predicate is the truth of a box of this name that reads the row alone.
pub(super) open spec fn is_row_box(p: means::Predicate, name: Text) -> bool {
    p matches means::Predicate::Truth(means::Term::Opaque(call)) && {
        &&& call.name == name
        &&& call.reads is Args
        &&& call.repeats is Always
        &&& call.on_failure == Some(OnFailure::Missing)
        &&& call.holds is None
        &&& call.args.len() == 1
        &&& call.args[0] is Row
    }
}

/// The same of a predicate as it is written.
pub(super) open spec fn asks_row(r: Predicate, name: Text) -> bool {
    forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> is_row_box(p, name)
}

/// The engine has one answer for it on a row.
proof fn lemma_question(r: Predicate, name: Text, w: World, at: Scope) -> (t: Truth)
    requires
        asks_row(r, name),
        admits(w.module, w.env),
    ensures
        stays_truth(w, r, at, t),
{
    let v = answer(w.env, name, seq![Value::Map(visible(at.row))]);
    let t = as_truth(one(v));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            assert(is_row_box(p, name));
            let x = p->Truth_0;
            lemma_row_box_gives(w, x->Opaque_0, here);
            lemma_truth_comes(w, x, here, v);
        }
    }
    t
}

/// A predicate that is false beside one that has any truth is false with it, and where none of
/// them doubts, what is said stands.
#[verifier::spinoff_prover]
proof fn lemma_undoubted(
    w: World,
    at: Scope,
    t: Truth,
    other: Truth,
    found: Seq<Predicate>,
    again: Seq<Predicate>,
    doubt: Predicate,
    once_more: Predicate,
    sure: Predicate,
    asks: Seq<Predicate>,
    stands: Seq<Predicate>,
    sides: Seq<Predicate>,
    r: Predicate,
)
    requires
        forall|k: int|
            0 <= k < found.len() ==> stays_truth(w, #[trigger] found[k], at, Truth::False),
        forall|k: int|
            0 <= k < again.len() ==> stays_truth(w, #[trigger] again[k], at, Truth::False),
        asks.len() == 2 && asks[0] == doubt && stays_truth(w, asks[1], at, other),
        stands.len() == 2 && stands[0] == sure && stays_truth(w, stands[1], at, t),
        sides.len() == 2,
        forall|p: means::Predicate| #[trigger]
            says(doubt.formal(), p) ==> (p matches means::Predicate::Any(ps)
                && crate::made::each_says(found, ps)),
        forall|p: means::Predicate| #[trigger]
            says(once_more.formal(), p) ==> (p matches means::Predicate::Any(ps)
                && crate::made::each_says(again, ps)),
        forall|p: means::Predicate| #[trigger]
            says(sure.formal(), p) ==> (p matches means::Predicate::Not(x) && says(
                once_more.formal(),
                *x,
            )),
        forall|p: means::Predicate| #[trigger]
            says(sides[0].formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(asks, ps)),
        forall|p: means::Predicate| #[trigger]
            says(sides[1].formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(stands, ps)),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                sides,
                ps,
            )),
    ensures
        stays_truth(w, r, at, t),
{
    let none = Seq::new(found.len(), |k: int| Truth::False);
    let none_again = Seq::new(again.len(), |k: int| Truth::False);
    lemma_stays_any(w, doubt, found, at, none);
    lemma_stays_any(w, once_more, again, at, none_again);
    assert(any(none) is False && any(none_again) is False) by {
        assert(!none.contains(Truth::True) && !none.contains(Truth::Unknown));
        assert(!none_again.contains(Truth::True) && !none_again.contains(Truth::Unknown));
    }
    lemma_stays_not(w, sure, once_more, at, Truth::False);
    lemma_stays_all(w, sides[0], asks, at, seq![Truth::False, other]);
    lemma_stays_all(w, sides[1], stands, at, seq![Truth::True, t]);
    lemma_all_two(Truth::False, other);
    lemma_all_two(Truth::True, t);
    lemma_stays_any(w, r, sides, at, seq![Truth::False, t]);
    lemma_any_two(Truth::False, t);
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// A `WHERE` that is asked of the engine of each run in which its rows are the engine's to
    /// say, and that is `meets` of every other.
    #[verus_spec(r =>
        ensures
            truth_of(*self, meets, *cond, choosing()) ==> chooses(*self, r, *cond),
    )]
    pub(super) fn or_asked(&self, cond: &Expr, meets: Predicate) -> Predicate {
        let mut found = Vec::new();
        self.doubts(cond, false, false, &mut found);
        if found.is_empty() {
            return meets;
        }
        let mut again = Vec::new();
        self.doubts(cond, false, false, &mut again);
        proof_decl! { let ghost (one, two, said) = (found@, again@, meets); }
        let doubt = Predicate::some_of(found);
        let asked = self.where_question(cond);
        proof_decl! { let ghost question = asked; }
        proof_decl! { let ghost asks_name = choose|name: Text| asks_row(question, name); }
        proof_decl! { let ghost doubted = doubt; }
        let asks = vec![doubt, asked];
        proof_decl! { let ghost asks_all = asks@; }
        let asks = Predicate::all(asks);
        proof_decl! { let ghost first = asks; }
        let once_more = Predicate::some_of(again);
        proof_decl! { let ghost more = once_more; }
        let sure = Predicate::not(once_more);
        proof_decl! { let ghost is_sure = sure; }
        let stands = vec![sure, meets];
        proof_decl! { let ghost stands_all = stands@; }
        let stands = Predicate::all(stands);
        proof_decl! { let ghost second = stands; }
        let sides = vec![asks, stands];
        proof_decl! { let ghost both = sides@; }
        let r = Predicate::some_of(sides);
        proof! {
            if truth_of(*self, said, *cond, choosing()) {
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger stays_truth(w, r, at, said_of(q, *cond, choosing()))]
                    fits(*self, q, w, at) && covered(q, true, *cond) && steady_under(q, choosing(), *cond)
                        && finds_in(w, *cond) && !written_only(*cond) && !null_decides(q, *cond, false, false)
                    implies stays_truth(w, r, at, said_of(q, *cond, choosing())) by {
                    let t = said_of(q, *cond, choosing());
                    assert(stays_truth(w, said, at, t));
                    let other = lemma_question(question, asks_name, w, at);
                    assert forall|k: int| 0 <= k < one.len() implies stays_truth(w, #[trigger] one[k], at, Truth::False) by {
                        assert(doubts_of(one[k], *cond, false, false));
                    }
                    assert forall|k: int| 0 <= k < two.len() implies stays_truth(w, #[trigger] two[k], at, Truth::False) by {
                        assert(doubts_of(two[k], *cond, false, false));
                    }
                    assert(asks_all[1] == question && stands_all[1] == said);
                    assert(both[0] == first && both[1] == second);
                    lemma_undoubted(
                        w, at, t, other, one, two, doubted, more, is_sure, asks_all, stands_all, both, r,
                    );
                }
            }
        }
        r
    }

    /// For each query that a condition looks in, whose null may decide of the rows, whether the
    /// run has that null ([`null_decides`]).
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        ensures
            all_doubt(old(found)@, final(found)@, *of, under, beside),
    )]
    fn doubts(&self, of: &Expr, under: bool, beside: bool, found: &mut Vec<Predicate>) {
        match &of.says {
            Says::All(parts) | Says::Any(parts) => {
                proof_decl! { let ghost before = found@; }
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= parts@.len(),
                        before == old(found)@,
                        (of.says matches Says::All(those) && those@ == parts@)
                            || (of.says matches Says::Any(those) && those@ == parts@),
                        all_doubt(before, found@, *of, under, beside),
                    decreases parts@.len() - i,
                ))]
                while i < parts.len() {
                    proof_decl! { let ghost had = found@; }
                    self.doubts(&parts[i], under, under, found);
                    proof! {
                        assert forall|k: int| before.len() <= k < found@.len()
                            implies doubts_of(#[trigger] found@[k], *of, under, beside) by {
                            if k >= had.len() {
                                lemma_part_doubts(found@[k], *of, parts@, i as int, under, beside);
                            } else {
                                assert(found@[k] == had[k]);
                            }
                        }
                        assert forall|k: int| 0 <= k < before.len() implies #[trigger] found@[k] == before[k] by {
                            assert(found@[k] == had[k]);
                        }
                    }
                    i += 1;
                }
            }
            Says::Not(x) => {
                self.doubts(x, true, beside, found);
                proof! {
                    assert forall|k: int| old(found)@.len() <= k < found@.len()
                        implies doubts_of(#[trigger] found@[k], *of, under, beside) by {
                        assert(doubts_of(found@[k], **x, true, beside));
                        assert forall|q: Asked, w: World, at: Scope|
                            #![trigger null_decides(q, *of, under, beside), stays_truth(w, found@[k], at, Truth::False)]
                            q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && finds_in(w, *of)
                                && !null_decides(q, *of, under, beside) implies stays_truth(w, found@[k], at, Truth::False) by {
                            assert(finds_in(w, **x) && !null_decides(q, **x, true, beside));
                        }
                    }
                }
            }
            Says::InQuery(left, _, sub) if beside => {
                let r = self.doubt(left, sub);
                proof! {
                    assert(doubts_of(r, *of, under, beside)) by {
                        assert forall|q: Asked, w: World, at: Scope|
                            #![trigger null_decides(q, *of, under, beside), stays_truth(w, r, at, Truth::False)]
                            q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && finds_in(w, *of)
                                && !null_decides(q, *of, under, beside) implies stays_truth(w, r, at, Truth::False) by {
                            assert(reads_found(w, **sub));
                            assert(!null_found(q, **left, one_column(q.env, q.now, q.events, **sub)));
                        }
                    }
                }
                found.push(r);
            }
            _ => {}
        }
    }

    /// Whether the run has a null for `left IN (sub)` before a row is read ([`null_found`]): it
    /// has rows and no value, or, where `left` is written, one null.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger null_found(q, *left, one_column(q.env, q.now, q.events, *sub)), stays_truth(w, r, at, Truth::False)]
                q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && reads_found(w, *sub)
                    && !null_found(q, *left, one_column(q.env, q.now, q.events, *sub))
                    ==> stays_truth(w, r, at, Truth::False),
    )]
    fn doubt(&self, left: &Expr, sub: &Pipeline) -> Predicate {
        let name = found_name(sub.at, false);
        let found = Plan::named(&name);
        proof_decl! { let ghost node = found.formal(); }
        if !matches!(left.says, Says::Name(Some(_))) {
            let r = some(&found, "nulls");
            proof! {
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger null_found(q, *left, one_column(q.env, q.now, q.events, *sub)), stays_truth(w, r, at, Truth::False)]
                    q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && reads_found(w, *sub)
                        && !null_found(q, *left, one_column(q.env, q.now, q.events, *sub))
                    implies stays_truth(w, r, at, Truth::False) by {
                    let (rows, nulls) = lemma_counts(w, node, *sub);
                    let values = one_column(q.env, q.now, q.events, *sub);
                    assert(!has_null(values)) by {
                        reveal(has_null);
                    }
                    assert(says_more(w, r, at, Value::Int(nulls)));
                }
            }
            return r;
        }
        let rows = some(&found, "rows");
        proof_decl! { let ghost any_row = rows; }
        let more = more_rows(&found);
        proof_decl! { let ghost any_value = more; }
        let none = Predicate::not(more);
        proof_decl! { let ghost no_value = none; }
        let both = vec![rows, none];
        proof_decl! { let ghost parts = both@; }
        let r = Predicate::all(both);
        proof! {
            assert(parts =~= seq![any_row, no_value]);
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger null_found(q, *left, one_column(q.env, q.now, q.events, *sub)), stays_truth(w, r, at, Truth::False)]
                q.env == w.env && q.now == w.run.now && q.events == events_seen(w.run) && reads_found(w, *sub)
                    && !null_found(q, *left, one_column(q.env, q.now, q.events, *sub))
                implies stays_truth(w, r, at, Truth::False) by {
                let (n, m) = lemma_counts(w, node, *sub);
                let values = one_column(q.env, q.now, q.events, *sub);
                assert(says_more(w, any_row, at, Value::Int(n)));
                assert(says_above(w, any_value, at, Value::Int(n), Value::Int(m)));
                lemma_stays_not(w, no_value, any_value, at, as_known(n > m));
                let ts = seq![as_known(n > 0), not(as_known(n > m))];
                lemma_stays_all(w, r, parts, at, ts);
                lemma_all_two(as_known(n > 0), not(as_known(n > m)));
                assert(n == 0 || has_some(values)) by {
                    reveal(has_some);
                }
            }
        }
        r
    }

    /// A `WHERE` as a question to the engine: its text, and the row.
    #[verus_spec(r =>
        ensures
            exists|name: Text| asks_row(r, name),
    )]
    pub(super) fn where_question(&self, cond: &Expr) -> Predicate {
        let name = self.where_name(cond);
        let asked = pure_of(&name, vec![Argument::Row]);
        proof_decl! { let ghost question = asked; }
        let asked = Term::boxed(asked);
        proof_decl! { let ghost bare = asked; }
        let asked = asked.at(self.s.place(cond.at), self.s.via());
        proof_decl! { let ghost placed = asked; }
        let r = Predicate::truth(asked);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies is_row_box(p, name@) by {
                let x = p->Truth_0;
                assert(says_term(placed.formal(), x));
                lemma_dressed_term(placed.formal(), bare.formal(), x);
                assert(says_term(bare.formal(), x));
                assert(box_says(question, x->Opaque_0));
                assert(question.args@[0] is Row);
            }
            assert(asks_row(r, name@));
        }
        r
    }
}

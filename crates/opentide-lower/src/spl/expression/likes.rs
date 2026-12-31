//! `x LIKE "a%"`: whether a value, or one of several, is like a pattern of SQL's wildcards. A
//! backslash escapes nothing in Splunk.
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
#[cfg(verus_keep_ghost)]
use super::{Meant, as_tested, told_val};
use super::{Val, is};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::{
    backslashed, lemma_asked, lemma_both, lemma_exists_one, lemma_one_text,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{like_holds, like_pieces, one_holds};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{gone, items, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::holds;
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::{Case, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{glob, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// A pattern as a module writes it: a backslash before each backslash.
#[verus_spec(r => ensures r@ == backslashed(of@))]
fn doubled(of: &str) -> String {
    let mut out = String::new();
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ + backslashed(of@.skip(iter.index() as int)) =~= backslashed(of@),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost (before, rest) = (out@, of@.skip(iter.index() as int)); }
        if c == '\\' {
            out.push('\\');
        }
        out.push(c);
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= of@.skip(iter.index() as int + 1));
            assert(out@ + backslashed(rest.skip(1)) =~= before + backslashed(rest));
        }
    }
    proof! { assert(out@ + backslashed(of@.skip(of@.len() as int)) =~= out@); }
    out
}

verus! {

/// What the module reads of its pattern is what `like` reads of the one that is written.
proof fn lemma_pieces(p: Text)
    ensures
        pieces(backslashed(p), Wildcards::Sql, Case::Exact) =~= like_pieces(p),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_pieces(p.skip(1));
        assert(like_pieces(p).skip(1) =~= like_pieces(p.skip(1)));
        let (all, rest) = (backslashed(p), backslashed(p.skip(1)));
        let c = p[0];
        if c == '\\' {
            assert(all.skip(2) =~= rest);
            assert(all[0] == '\\' && all[1] == '\\');
        } else {
            assert(all.skip(1) =~= rest);
            assert(all[0] == c);
        }
    }
}

/// Whether the text of a value is like the pattern.
spec fn is_like(x: Value, p: Text) -> bool {
    as_text(x) matches Some(s) && glob(s, like_pieces(p))
}

/// How the module's test asks for it.
spec fn like_test() -> means::Test {
    asking(means::Op::Glob(means::Choice::Set(Wildcards::Sql)), Case::Exact, Some(As::Str))
}

/// One comparison says so.
#[verifier::spinoff_prover]
proof fn lemma_compare_like(e: Env, own: Map<Text, Text>, x: Value, p: Text)
    ensures
        (compare(e, own, like_test(), x, Value::Str(backslashed(p))) is True) == is_like(x, p),
{
    reveal(opentide_semantics::test::on_texts);
    lemma_one_text(x);
    lemma_pieces(p);
}

/// The options of such a test.
proof fn lemma_like_op(op: Op)
    requires
        op matches Op::Glob(c, w) && c.formal() == Case::Exact.formal() && w == Wildcards::Sql,
    ensures
        forall|o: means::Op| #[trigger]
            crate::made::op_says(op, o) ==> o == means::Op::Glob(
                means::Choice::Set(Wildcards::Sql),
            ),
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(Case::Exact),
{
    Case::Exact.lemma_reads();
    Wildcards::Sql.lemma_reads();
}

/// One of the values is like the pattern where the meaning says so.
#[verifier::spinoff_prover]
proof fn lemma_like_holds(of: Val, w: World, at: Scope, a: Meant, p: Text)
    requires
        told_val(of, w, at, a),
    ensures
        holds(like_holds(a, p)) == exists|i: int|
            0 <= i < listed(one(side(a))).len() && is_like(#[trigger] listed(one(side(a)))[i], p),
{
    hide(glob);
    hide(like_pieces);
    lemma_side(of, w, at, a);
    let all = listed(one(side(a)));
    let like = |s: Text| glob(s, like_pieces(p));
    if !(a.v is Missing) {
        assert forall|i: int| 0 <= i < all.len() implies is_like(#[trigger] all[i], p) == like(
            text_in(items(a)[i]),
        ) && i < items(a).len() by {
            super::sides::lemma_typed_text(of, w, at, a, i);
        }
        assert(items(a).len() == all.len());
    }
    if one_holds(a, like) && !gone(a) {
        let i = choose|i: int| 0 <= i < items(a).len() && #[trigger] like(text_in(items(a)[i]));
        assert(is_like(all[i], p));
    }
    if exists|i: int| 0 <= i < all.len() && is_like(#[trigger] all[i], p) {
        let i = choose|i: int| 0 <= i < all.len() && is_like(#[trigger] all[i], p);
        assert(like(text_in(items(a)[i])));
    }
}

} // verus!

#[verus_verify]
impl Val {
    /// Whether it is like a pattern that is written.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*self, w, at, a)
                ==> true_when(w, r, at, holds(like_holds(a, pattern@))),
    )]
    pub(super) fn like(&self, pattern: &str) -> Predicate {
        let written = Term::text(&doubled(pattern));
        proof_decl! { let ghost given = written; }
        let of = self.plain();
        proof_decl! { let ghost own = of; }
        let case = Choice::of(Case::Exact);
        let op = Op::Glob(case, Wildcards::Sql);
        let r = is(of, op, written);
        proof! {
            lemma_like_op(op);
            lemma_asked(r.formal(), own.formal(), op, given.formal());
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*self, w, at, a)
                implies true_when(w, r, at, holds(like_holds(a, pattern@))) by {
                let (e, names) = (w.env, w.module.tokenizers);
                let (u, b) = (side(a), Value::Str(backslashed(pattern@)));
                lemma_side(*self, w, at, a);
                lemma_text_worth(w, given, at, backslashed(pattern@));
                assert(worth(w, own, at, as_tested(self.kind, a.v)));
                lemma_both(w, at, r.formal(), own, given, op, means::Op::Glob(means::Choice::Set(Wildcards::Sql)),
                    Case::Exact, Some(As::Str), u, b);
                let taken = |x: Value| is_like(x, pattern@);
                assert forall|x: Value| ((#[trigger] compare(e, names, like_test(), x, b)) is True) == taken(x) by {
                    lemma_compare_like(e, names, x, pattern@);
                }
                lemma_exists_one(e, names, like_test(), b, u, taken);
                lemma_like_holds(*self, w, at, a, pattern@);
                lemma_same_taken(u, pattern@, taken);
            }
        }
        r
    }
}

verus! {

/// The same question with another name.
proof fn lemma_same_taken(u: Value, p: Text, taken: spec_fn(Value) -> bool)
    requires
        forall|x: Value| #[trigger] taken(x) == is_like(x, p),
    ensures
        (exists|i: int| 0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i])) == (
        exists|i: int| 0 <= i < listed(one(u)).len() && is_like(#[trigger] listed(one(u))[i], p)),
{
    let all = listed(one(u));
    if exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]) {
        let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
        assert(is_like(all[i], p));
    }
    if exists|i: int| 0 <= i < all.len() && is_like(#[trigger] all[i], p) {
        let i = choose|i: int| 0 <= i < all.len() && is_like(#[trigger] all[i], p);
        assert(taken(all[i]));
    }
}

} // verus!

//! The test of one key of `match()`: exact, in the letter case that is written.
//!
//! What is proved: for a row of the table and the value passed in, both one
//! string, the test is true exactly when the value meets the row's cell as the
//! meaning of `match()` says ([`meets_cell`]): both are there and hold one
//! text, "exact string matching" (functions-match).

use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;

use super::Lowerer;
use super::compared::text_test;
#[cfg(verus_keep_ghost)]
use super::compared::{as_texts, lemma_one_passes, lemma_read_as};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::{Mode, meets_cell};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_param_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::Truth;

verus! {

/// What a row of a table holds in a column.
pub open spec fn cell_of(row: opentide_semantics::value::Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Two strings compared as texts are equal exactly when the value meets the
/// cell.
proof fn lemma_exact_compare(e: Env, own: Map<Text, Text>, cell: Value, v: Value)
    requires
        one_string(cell),
        one_string(v),
    ensures
        (compare(e, own, asking(means::Op::Eq, Folding::Exact, Some(As::Str)), cell, v) is True)
            == meets_cell(Mode::Exact, Folding::Exact, v, cell),
{
    hide(opentide_semantics::text::read_number);
    lemma_one_is_settled(cell);
    lemma_one_is_settled(v);
    reveal(compare);
}

/// A test that is made so tells whether the value meets the cell.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_key_tells(
    w: World,
    p: means::Predicate,
    s: Scope,
    of: Term,
    value: Term,
    all: Seq<Term>,
    param: Text,
    name: Text,
    v: Value,
)
    requires
        made_so(p, of, Op::Eq(None), all, as_texts(false, Truth::False)),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means::Term::Param(param),
        s.params.contains_pair(param, v),
        one_string(v),
        one_string(cell_of(s.row, name)),
    ensures
        tells(w, p, s, meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name))),
{
    let cell = cell_of(s.row, name);
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        cell,
    ) by {
        lemma_plain_gives(w, x, s, cell);
    }
    assert(worth(w, of, s, cell));
    assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
        w,
        x,
        s,
        v,
    ) by {
        lemma_param_gives(w, param, s, v);
    }
    assert(worth(w, value, s, v));
    let list = seq![v];
    assert forall|i: int| 0 <= i < all.len() implies worth(w, #[trigger] all[i], s, list[i]) by {}
    let t = p->Test_0;
    lemma_read_as(Op::Eq(None), t);
    lemma_made_so_tells(w, p, of, Op::Eq(None), all, as_texts(false, Truth::False), s, cell, list);
    lemma_one_passes(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        Folding::Exact,
        as_texts(false, Truth::False),
        cell,
        v,
    );
    lemma_exact_compare(w.env, w.module.tokenizers, cell, v);
}

/// Whether the test stands where `v` is passed in as `param`.
pub open spec fn passed_to(w: World, s: Scope, param: Text, v: Value) -> bool {
    s.params.contains_pair(param, v)
}

/// Whether a predicate is true of a row exactly when the value passed in as
/// `param` meets the row's cell in the column `name`, both one string.
#[verifier::opaque]
pub open spec fn keys_alike(r: Predicate, param: Text, name: Text) -> bool {
    forall|w: World, s: Scope, v: Value|
        #![trigger passed_to(w, s, param, v)]
        passed_to(w, s, param, v) && one_string(v) && one_string(cell_of(s.row, name))
            ==> true_when(w, r, s, meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name)))
}

/// The same of every scope, for the predicate that holds the test.
proof fn lemma_key_tested(
    r: Predicate,
    test: Predicate,
    of: Term,
    value: Term,
    all: Seq<Term>,
    param: Text,
    name: Text,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(test.formal(), p) ==> made_so(
                p,
                of,
                Op::Eq(None),
                all,
                as_texts(false, Truth::False),
            ),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(test.formal(), p),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means::Term::Param(param),
    ensures
        keys_alike(r, param, name),
{
    hide(meets_cell);
    hide(made_so);
    reveal(keys_alike);
    assert forall|w: World, s: Scope, v: Value|
        #![trigger passed_to(w, s, param, v)]
        passed_to(w, s, param, v) && one_string(v) && one_string(
            cell_of(s.row, name),
        ) implies true_when(
        w,
        r,
        s,
        meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name)),
    ) by {
        let holds = meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            holds,
        ) by {
            assert(says(test.formal(), p));
            lemma_key_tells(w, p, s, of, value, all, param, name, v);
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// Whether the column of a row holds the value passed in.
    #[verus_spec(r =>
        ensures
            keys_alike(r, param@, name@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn exact_key(&self, param: &str, name: &str, at: ByteSpan) -> Predicate {
        let made = Term::param(param);
        proof_decl! { let ghost param_made = made; }
        let given = placed::term(&self.s, made, at);
        let made = Term::field(name, None);
        proof_decl! { let ghost field_made = made; }
        let held = placed::term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, value) = (held, given); }
        let values = vec![given];
        proof_decl! { let ghost all = values@; }
        let test = text_test(held, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost tested_so = test; }
        let r = placed::put(&self.s, test, at);
        proof! {
            assert(all =~= seq![value]);
            assert forall|x: means::Term| #[trigger] says_term(tested_term.formal(), x) implies x == means::Term::Field(name@, None) by {
                assert(says_term(field_made.formal(), x));
            }
            assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies x == means::Term::Param(param@) by {
                assert(says_term(param_made.formal(), x));
            }
            lemma_key_tested(r, tested_so, tested_term, value, all, param@, name@);
        }
        r
    }
}

} // verus!

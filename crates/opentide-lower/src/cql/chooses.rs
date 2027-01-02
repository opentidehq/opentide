//! The columns that `match()` writes on an event: the row's, where the key has no more rows
//! than are taken, and what LogScale answers where it has more.
//!
//! What is proved: the test of `more_rows` holds exactly where the count on the row is above
//! the most that is taken ([`Lowerer::more_rows`]), and the term of one included column is the
//! answer of the box where the test holds, else the row's value where there is one, else the
//! event's own ([`Lowerer::chosen_column`], [`filled`]).

use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::Lowerer;
use super::texts::chosen_if;
use crate::form::{Op, Predicate, Term};
use crate::placed::{plain_term, put, term};

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_plain_gives, lemma_present_tells, lemma_tests_tell, one_meets, plain, there,
    true_when, worth,
};

verus! {

/// What a column of the row holds.
pub open spec fn holding(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// The value of an included column where the key is not crowded: the row's, where it has
/// one, and else the event's own.
pub open spec fn filled(row: Record, found: Text, own: Text) -> Value {
    if there(holding(row, found)) {
        holding(row, found)
    } else {
        holding(row, own)
    }
}

/// Whether the count in a column of the row is above the most that is taken.
pub open spec fn above(row: Record, name: Text, most: u32) -> bool {
    holding(row, name) matches Value::Int(n) && n > most
}

/// A power of two is positive.
proof fn lemma_positive_power(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_positive_power((n - 1) as nat);
    }
}

/// One whole number is above another as the numbers stand.
pub(in crate::cql) proof fn lemma_above(e: Env, own: Map<Text, Text>, a: int, b: int)
    ensures
        one_meets(e, own, means::Op::Gt, Case::Exact, Value::Int(a), seq![Value::Int(b)]) == (a
            > b),
{
    let same = plain(means::Op::Gt, Case::Exact);
    lemma_positive_power(1074);
    let unit = two_to(1074) as int;
    assert((a * unit > b * unit) == (a > b)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(opentide_semantics::test::compare(e, own, same, Value::Int(a), Value::Int(b)) is True
        == (a > b));
    let all = opentide_semantics::value::listed(one(Value::Int(a)));
    let values = seq![Value::Int(b)];
    assert(all =~= seq![Value::Int(a)]);
    if a > b {
        assert(opentide_semantics::test::compare(e, own, same, all[0], values[0]) is True);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lowerer<'_> {
    /// Whether the event's key has more rows than `most`, by the count in `count`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            forall|w: World, s: Scope|
                holding(s.row, count@) is Int ==> #[trigger] true_when(
                    w,
                    r,
                    s,
                    above(s.row, count@, most),
                ),
            forall|w: World, s: Scope|
                holding(s.row, count@) is Missing ==> #[trigger] true_when(w, r, s, false),
    ))]
    pub(super) fn more_rows(&self, count: &str, most: u32, at: ByteSpan) -> Predicate {
        let counted = plain_term(&self.s, Term::field(count, None), at);
        let limit = self.whole(i64::from(most), at);
        proof_decl! { let ghost (x, bound) = (counted, limit); }
        let r = self.holds(counted, Op::Gt, limit, at);
        proof! {
            assert forall|w: World, s: Scope| holding(s.row, count@) is Int implies #[trigger] true_when(
                w,
                r,
                s,
                above(s.row, count@, most),
            ) by {
                let n = holding(s.row, count@)->Int_0;
                lemma_plain_gives(w, means::Term::Field(count@, None), s, Value::Int(n));
                assert(worth(w, x, s, Value::Int(n)));
                assert(worth(w, bound, s, Value::Int(most as int)));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies crate::told::tells(
                    w, p, s, n > most) by {
                    let values = seq![Value::Int(most as int)];
                    lemma_tests_tell(w, p, x, Op::Gt, seq![bound], s, Value::Int(n), values);
                    lemma_above(w.env, w.module.tokenizers, n, most as int);
                }
            }
            assert forall|w: World, s: Scope| holding(s.row, count@) is Missing implies #[trigger] true_when(
                w,
                r,
                s,
                false,
            ) by {
                lemma_plain_gives(w, means::Term::Field(count@, None), s, Value::Missing);
                assert(worth(w, x, s, Value::Missing));
                assert(worth(w, bound, s, Value::Int(most as int)));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies crate::told::tells(
                    w, p, s, false) by {
                    let values = seq![Value::Int(most as int)];
                    lemma_tests_tell(w, p, x, Op::Gt, seq![bound], s, Value::Missing, values);
                }
            }
        }
        r
    }

    /// The value of one included column: `asked` where `more` holds, else the row's
    /// `found` column where there is a value, else the event's `own`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            forall|w: World, s: Scope, b: bool, y: Value|
                #![trigger true_when(w, more, s, b), worth(w, asked, s, y)]
                true_when(w, more, s, b) && worth(w, asked, s, y) ==> worth(
                    w,
                    r,
                    s,
                    if b { y } else { filled(s.row, found@, own@) },
                ),
    ))]
    pub(super) fn chosen_column(
        &self,
        more: Predicate,
        asked: Term,
        found: &str,
        own: &str,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (crowd, answered) = (more, asked); }
        let value = plain_term(&self.s, Term::field(found, None), at);
        proof_decl! { let ghost first = value; }
        let there_is = put(&self.s, Predicate::present(value), at);
        let value = plain_term(&self.s, Term::field(found, None), at);
        let old = plain_term(&self.s, Term::field(own, None), at);
        proof_decl! { let ghost (test, then, otherwise) = (there_is, value, old); }
        let value = term(&self.s, chosen_if(there_is, value, old), at);
        proof_decl! { let ghost inner = value; }
        let r = term(&self.s, chosen_if(more, asked, value), at);
        proof! {
            assert forall|w: World, s: Scope, b: bool, y: Value|
                #![trigger true_when(w, crowd, s, b), worth(w, answered, s, y)]
                true_when(w, crowd, s, b) && worth(w, answered, s, y) implies worth(
                    w,
                    r,
                    s,
                    if b { y } else { filled(s.row, found@, own@) },
                ) by {
                let (m, o) = (holding(s.row, found@), holding(s.row, own@));
                let x = means::Term::Field(found@, None);
                lemma_plain_gives(w, x, s, m);
                lemma_plain_gives(w, means::Term::Field(own@, None), s, o);
                assert(worth(w, then, s, m));
                assert(worth(w, otherwise, s, o));
                assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies crate::told::tells(
                    w, p, s, there(m)) by {
                    let of = p->Present_0;
                    assert(says_term(first.formal(), of));
                    lemma_present_tells(w, x, s, m);
                }
                assert(true_when(w, test, s, there(m)));
                assert(worth(w, inner, s, filled(s.row, found@, own@)));
            }
        }
        r
    }
}

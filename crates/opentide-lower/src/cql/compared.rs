//! A value against a text that the query writes: a pattern, a part, or a bound of
//! an order.
//!
//! What is proved, of a value that is one string: a pattern with a star holds
//! where `meaning`'s `equals` says so, a test of a whole text and one of the same
//! number hold where the text or the number is the same, `like` where the text
//! matches anywhere, and an order where `ordered` says so. Each negation takes a
//! value that is not there. A number is written as the constant that `meaning`
//! reads it as.

use opentide_core::ByteSpan;
use opentide_cql::reading::Sign;
use opentide_mir::Value as Read;
use opentide_mir::spelled::{characters, writes_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, lemma_compared_ones, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    contains, ends, glob as matched, is_exponent, is_number, leading, pieces, read_number, starts,
    unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order as Turn, Text, Value, key, keys, lemma_one_is_settled, listed, one, two_to,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, each as each_json, lemma_plain_options, op_says, plainly, says,
};
use crate::placed::{plain_term, put};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{
    against, asking, beside, decided, lemma_made_open, lemma_made_so_tells, lemma_open_tells,
    made_so, passes,
};
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_constant_worth, lemma_plain_gives, lemma_present_tells, tells, true_when,
    worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Elements;
use crate::words::{As, Case, Truth, Wildcards};

use super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::meaning::numbers::no_bool;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, counted, equals, ordered, other, same_number, text_matches, written_number,
};
#[cfg(verus_keep_ghost)]
use super::numbers::format_numbers::lemma_positive;
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
use super::text::{self, Pattern};
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_pred;

/// Whether a boolean, read as 1 or 0, may stand so beside a written number.
#[verus_spec(r => ensures r == meant_bool_stands(sign, of@))]
fn bool_stands(sign: Sign, of: &str) -> bool {
    match opentide_mir::read_number(of) {
        Some(Read::Int(n)) => match sign {
            Sign::Lt => n > 0,
            Sign::Le => n >= 0,
            Sign::Gt => n < 1,
            Sign::Ge => n <= 1,
            _ => n == 0 || n == 1,
        },
        Some(_) => true,
        None => false,
    }
}

/// A test of texts. A field of LogScale holds a text, also where the event was
/// sent with a number, so a value of another type is read as its text.
#[verus_spec(r =>
    ensures
            get(r.formal(), "from"@) is None,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> made_so(p, of, op, values@, as_texts(false, missing)),
)]
pub(super) fn text_test(of: Term, op: Op, values: Vec<Term>, missing: Truth) -> Predicate {
    let how = How {
        all: false,
        every: None,
        converted: Some(As::Str),
        negated: false,
        missing,
    };
    tested(of, op, values, how)
}

/// A number as a constant, or the text where it is none.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope| #[trigger] worth(w, r, s, written_number(of@)),
        plainly(r.formal()),
)]
pub(super) fn number(of: &str) -> Term {
    match opentide_mir::read_number(of) {
        Some(Read::Int(n)) => {
            let made = Term::constant(Constant::Int(n));
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, written_number(of@)) by {
                    lemma_constant_worth(w, Constant::Int(n), made, s);
                }
            }
            made
        }
        Some(Read::Real(bits)) => {
            let nearest = double(bits);
            let made = Term::constant(Constant::Real(nearest));
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, written_number(of@)) by {
                    lemma_constant_worth(w, Constant::Real(nearest), made, s);
                }
            }
            made
        }
        _ => {
            let made = Term::text(of);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, made, s, written_number(of@)) by {
                    crate::told::lemma_text_worth(w, made, s, of@);
                }
            }
            made
        }
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A test of one value against one written value, both converted first. A
    /// negated one takes a value that is not there.
    #[verus_spec(r =>
        requires
            usual(op),
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value, u: Value|
                #![trigger worth(w, read, s, v), worth(w, value, s, u)]
                worth(w, read, s, v) && worth(w, value, s, u) && one_string(v) && one_string(u) ==>
                    true_when(w, r, s, (compare(w.env, w.module.tokenizers, asking(meant(op), Case::Exact, Some(to)), v, u) is True) != negated),
    )]
    pub(super) fn one_test(
        &self,
        read: Term,
        op: Op,
        value: Term,
        to: As,
        negated: bool,
    ) -> Predicate {
        let how = How {
            all: false,
            every: None,
            converted: Some(to),
            negated,
            missing: if negated { Truth::True } else { Truth::False },
        };
        proof_decl! { let ghost (tested_term, given) = (read, value); }
        let values = vec![value];
        proof_decl! { let ghost all = values@; }
        let r = tested(read, op, values, how);
        proof! {
            assert(all =~= seq![given]);
            assert forall|w: World, s: Scope, v: Value, u: Value|
                #![trigger worth(w, tested_term, s, v), worth(w, given, s, u)]
                worth(w, tested_term, s, v) && worth(w, given, s, u) && one_string(v) && one_string(u) implies
                    true_when(w, r, s, (compare(w.env, w.module.tokenizers, asking(meant(op), Case::Exact, Some(to)), v, u) is True) != negated) by {
                let holds = (compare(w.env, w.module.tokenizers, asking(meant(op), Case::Exact, Some(to)), v, u) is True) != negated;
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, holds) by {
                    let t = p->Test_0;
                    lemma_read_as(op, t);
                    let values = seq![u];
                    assert forall|i: int| 0 <= i < all.len() implies worth(w, #[trigger] all[i], s, values[i]) by {}
                    lemma_made_so_tells(w, p, tested_term, op, all, how, s, v, values);
                    lemma_one_passes(w.env, w.module.tokenizers, meant(op), Case::Exact, how, v, u);
                }
            }
        }
        r
    }

    /// A test of one value's text against a written one.
    #[verus_spec(r =>
        requires
            of_texts(op),
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, text_is(v, meant(op), written@) != negated),
    )]
    pub(super) fn against_text(
        &self,
        read: Term,
        op: Op,
        written: &str,
        negated: bool,
        at: ByteSpan,
    ) -> Predicate {
        let made = Term::text(written);
        proof_decl! { let ghost first = made; }
        let value = plain_term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, given) = (read, value); }
        let r = self.one_test(read, op, value, As::Str, negated);
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, text_is(v, meant(op), written@) != negated) by {
                crate::told::lemma_text_worth(w, first, s, written@);
                let u = Value::Str(written@);
                assert(worth(w, given, s, u));
                lemma_text_compare(w.env, w.module.tokenizers, op, v, written@);
            }
        }
        r
    }

    /// Whether there is a value, or, negated, that there is none.
    #[verus_spec(r =>
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) ==> true_when(w, r, s, there(v) != negated),
    )]
    pub(super) fn there_or_not(&self, read: Term, negated: bool, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested_term = read; }
        let made = Predicate::present(read);
        proof_decl! { let ghost asked = made; }
        let there_is = put(&self.s, made, at);
        proof_decl! { let ghost inner = there_is; }
        let r = if negated {
            Predicate::not(there_is)
        } else {
            there_is
        };
        proof! {
            reveal_strlit("from");
            reveal_strlit("present");
            reveal_strlit("not");
            assert("from"@.len() == 4 && "present"@.len() == 7 && "not"@.len() == 3);
            reveal_with_fuel(member, 2);
            assert(get(r.formal(), "from"@) is None);
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) implies true_when(w, r, s, there(v) != negated) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, there(v) != negated) by {
                    let q = if negated {
                        *p->Not_0
                    } else {
                        p
                    };
                    assert(says(inner.formal(), q));
                    assert(says(asked.formal(), q));
                    let x = q->Present_0;
                    assert(gives(w, x, s, v));
                    lemma_present_tells(w, x, s, v);
                    if negated {
                        lemma_absent_tells(w, x, s, v);
                    }
                }
            }
        }
        r
    }

    /// A value against a pattern that has a star: a start, an end, a text in it,
    /// a glob, or only that there is a value. The negation of it takes a value
    /// that is not there.
    #[verus_spec(r =>
        requires
            exists|i: int| 0 <= i < value@.len() && #[trigger] value@[i] == '*',
        ensures
            get(r.formal(), "from"@) is None,
            forall|q: Asked, numeric: bool, w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v), equals(q, v, value@, numeric)]
                worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, equals(q, v, value@, numeric) != negated),
    )]
    pub(super) fn starred(
        &self,
        read: Term,
        value: &str,
        negated: bool,
        at: ByteSpan,
        value_at: ByteSpan,
    ) -> Predicate {
        let pattern = text::pattern(value);
        proof! {
            lemma_no_number_has_a_star(value@);
            Case::Exact.lemma_reads();
            Wildcards::Star.lemma_reads();
        }
        proof_decl! { let ghost (tested_term, shape) = (read, pattern); }
        let (op, part) = match &pattern {
            Pattern::Prefix(part) => (Op::Prefix(Choice::of(Case::Exact)), part),
            Pattern::Suffix(part) => (Op::Suffix(Choice::of(Case::Exact)), part),
            Pattern::Contains(part) => (Op::Contains(Choice::of(Case::Exact)), part),
            // A pattern with a star is never the whole text.
            Pattern::Glob(part) | Pattern::Exact(part) => {
                (Op::Glob(Choice::of(Case::Exact), Wildcards::Star), part)
            }
            Pattern::Any => {
                let r = self.there_or_not(read, negated, at);
                proof! {
                    assert forall|q: Asked, numeric: bool, w: World, s: Scope, v: Value|
                        #![trigger worth(w, tested_term, s, v), equals(q, v, value@, numeric)]
                        worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, equals(q, v, value@, numeric) != negated) by {
                        assert(equals(q, v, value@, numeric) == there(v));
                    }
                }
                return r;
            }
        };
        let r = self.against_text(read, op, part, negated, value_at);
        proof! {
            assert forall|q: Asked, numeric: bool, w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v), equals(q, v, value@, numeric)]
                worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, equals(q, v, value@, numeric) != negated) by {
                lemma_as_it_is(v);
                assert(text_is(v, meant(op), part@) == text_matches(v, value@, Case::Exact));
                assert(equals(q, v, value@, numeric) == text_matches(v, value@, Case::Exact));
            }
        }
        r
    }

    /// A value whose text is a written one with no star, the whole of it.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < exact@.len() ==> #[trigger] exact@[i] != '*',
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, text_matches(v, exact@, Case::Exact) != negated),
    )]
    pub(super) fn exact_text(
        &self,
        read: Term,
        exact: &str,
        negated: bool,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost tested_term = read; }
        let r = self.against_text(read, Op::Eq(None), exact, negated, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, text_matches(v, exact@, Case::Exact) != negated) by {
                text::lemma_asks_whole(exact@);
                lemma_as_it_is(v);
                assert(text_matches(v, exact@, Case::Exact) == text_is(v, means::Op::Eq, exact@));
            }
        }
        r
    }

    /// A value that is the same number as a written one, a boolean being 1 or 0.
    #[verus_spec(r =>
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, same_number(one_or_nought(v), Value::Str(exact@)) != negated),
    )]
    pub(super) fn exact_number(
        &self,
        read: Term,
        exact: &str,
        negated: bool,
        at: ByteSpan,
    ) -> Predicate {
        let made = number(exact);
        proof_decl! { let ghost first = made; }
        let value = crate::placed::term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, given) = (read, value); }
        let r = self.one_test(read, Op::Eq(None), value, As::Number, negated);
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, same_number(one_or_nought(v), Value::Str(exact@)) != negated) by {
                let u = written_number(exact@);
                assert(worth(w, first, s, u));
                assert(worth(w, given, s, u));
                lemma_written(exact@);
                lemma_number_compare(w.env, w.module.tokenizers, means::Op::Eq, v, u);
            }
        }
        r
    }

    /// `like`: the text stands somewhere in the value, and `*` in it is any run.
    #[verus_spec(r =>
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, text_matches(v, meaning::anywhere(value@), Case::Exact)),
    )]
    pub(super) fn like(&self, read: Term, value: &str, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested_term = read; }
        proof! { Case::Exact.lemma_reads(); }
        let shape = text::pattern(value);
        if matches!(shape, Pattern::Exact(_)) {
            let op = Op::Contains(Choice::of(Case::Exact));
            let r = self.against_text(read, op, value, false, at);
            proof! {
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, tested_term, s, v)]
                    worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, text_matches(v, meaning::anywhere(value@), Case::Exact)) by {
                    lemma_anywhere(v, value@);
                }
            }
            r
        } else {
            let mut around = "*".to_owned();
            around.push_str(value);
            around.push('*');
            proof! {
                reveal_strlit("*");
                assert(around@ =~= meaning::anywhere(value@));
            }
            let written = text::glob(&around);
            let op = Op::Glob(Choice::of(Case::Exact), Wildcards::Star);
            proof! { Wildcards::Star.lemma_reads(); }
            let r = self.against_text(read, op, &written, false, at);
            proof! {
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, tested_term, s, v)]
                    worth(w, tested_term, s, v) && one_string(v) implies true_when(w, r, s, text_matches(v, meaning::anywhere(value@), Case::Exact)) by {
                    lemma_as_it_is(v);
                    assert(pieces(written@, Wildcards::Star, Case::Exact) == meaning::pieces(around@, Case::Exact));
                    assert(text_is(v, meant(op), written@) == text_matches(v, meaning::anywhere(value@), Case::Exact));
                }
            }
            r
        }
    }

    /// A value before or after a bound, both read as numbers, a boolean as 1 or 0.
    #[verus_spec(r =>
        requires
            sign is Lt || sign is Le || sign is Gt || sign is Ge,
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value, u: Value|
                #![trigger worth(w, read, s, v), worth(w, bound, s, u)]
                worth(w, read, s, v) && worth(w, bound, s, u) && one_string(v) && one_string(u) ==>
                    true_when(w, r, s, ordered(sign, one_or_nought(v), one_or_nought(u)) == Value::Bool(true)),
    )]
    pub(super) fn order(&self, read: Term, sign: Sign, bound: Term) -> Predicate {
        let op = match sign {
            Sign::Lt => Op::Lt,
            Sign::Le => Op::Le,
            Sign::Gt => Op::Gt,
            _ => Op::Ge,
        };
        proof_decl! { let ghost (tested_term, given) = (read, bound); }
        let r = self.one_test(read, op, bound, As::Number, false);
        proof! {
            assert forall|w: World, s: Scope, v: Value, u: Value|
                #![trigger worth(w, tested_term, s, v), worth(w, given, s, u)]
                worth(w, tested_term, s, v) && worth(w, given, s, u) && one_string(v) && one_string(u) implies
                    true_when(w, r, s, ordered(sign, one_or_nought(v), one_or_nought(u)) == Value::Bool(true)) by {
                lemma_number_compare(w.env, w.module.tokenizers, meant(op), v, u);
            }
        }
        r
    }

    /// A value before or after a written one. A boolean is left out first where it would
    /// stand so as 1 or 0.
    #[verus_spec(r =>
        requires
            sign is Lt || sign is Le || sign is Gt || sign is Ge,
        ensures
            get(r.formal(), "from"@) is None,
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) && (numeric ==> !(v is Bool))
                    ==> true_when(w, r, s, ordered(sign, v, Value::Str(value@)) == Value::Bool(true)),
    )]
    pub(super) fn order_written(
        &self,
        read: Term,
        numeric: bool,
        sign: Sign,
        value: &str,
        at: ByteSpan,
    ) -> Predicate {
        let made = number(value);
        proof_decl! { let ghost first = made; }
        let bound = crate::placed::term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, given) = (read, bound); }
        let read = if numeric || !bool_stands(sign, value) {
            read
        } else {
            self.no_bool(read, at)
        };
        proof_decl! { let ghost cleared = read; }
        let r = self.order(read, sign, bound);
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) && one_string(v) && (numeric ==> !(v is Bool))
                    implies true_when(w, r, s, ordered(sign, v, Value::Str(value@)) == Value::Bool(true)) by {
                let u = written_number(value@);
                let x = if numeric || !meant_bool_stands(sign, value@) { v } else { no_bool(v) };
                assert(worth(w, cleared, s, x));
                assert(worth(w, first, s, u));
                assert(worth(w, given, s, u));
                lemma_written(value@);
                lemma_order_written(sign, v, x, value@);
            }
        }
        r
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A value that is the same number as a written one, or has the same text:
    /// nobody says which. A boolean is left out first where it would be that number as
    /// 1 or 0.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < exact@.len() ==> #[trigger] exact@[i] != '*',
            is_number(exact@),
        ensures
            get(r.formal(), "from"@) is None,
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) ==> true_when(w, r, s, (if other(q, "number_equality"@) {
                    same_number(v, Value::Str(exact@))
                } else {
                    text_matches(v, exact@, Case::Exact)
                }) != negated),
    )]
    fn number_or_text(&self, read: Term, exact: &str, negated: bool, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given_term = read; }
        let read = if bool_stands(Sign::Eq, exact) {
            self.no_bool(read, at)
        } else {
            read
        };
        let made = Term::text(exact);
        proof_decl! { let ghost first = made; }
        let value = plain_term(&self.s, made, at);
        let missing = if negated { Truth::True } else { Truth::False };
        let why = self.unknown("number_equality");
        proof_decl! { let ghost (tested_term, given, named) = (read, value, why); }
        let values = vec![value];
        proof_decl! { let ghost all = values@; }
        let test = Predicate::test(read, Op::Eq(None), values, missing);
        proof_decl! { let ghost bare = test.formal(); }
        let test = test.converted(Choice::open(&why, As::Str, As::Number));
        proof_decl! { let ghost opened = test.formal(); }
        let r = if negated { test.negated() } else { test };
        proof! {
            assert(all =~= seq![given]);
            let how = How { all: false, every: None, converted: None, negated, missing };
            As::Str.lemma_reads();
            As::Number.lemma_reads();
            reveal_strlit("from");
            reveal_strlit("as");
            reveal_strlit("negated");
            lemma_plain_options(bare, tested_term.formal(), Op::Eq(None), each_json(all), missing.formal());
            assert(get(opened, "from"@) == get(bare, "from"@));
            assert(get(r.formal(), "from"@) == get(opened, "from"@));
            assert forall|q: Asked, w: World, s: Scope, x: Value|
                #![trigger q.env, worth(w, given_term, s, x)]
                q.env == w.env && worth(w, given_term, s, x) && one_string(x) implies true_when(w, r, s, (if other(q, "number_equality"@) {
                    same_number(x, Value::Str(exact@))
                } else {
                    text_matches(x, exact@, Case::Exact)
                }) != negated) by {
                let v = if meant_bool_stands(Sign::Eq, exact@) { no_bool(x) } else { x };
                super::expr::lemma_no_bool(x);
                lemma_bool_no_number(x, exact@);
                assert(worth(w, tested_term, s, v));
                assert(same_number(one_or_nought(v), Value::Str(exact@)) == same_number(x, Value::Str(exact@)));
                let to = if other(q, "number_equality"@) { As::Number } else { As::Str };
                let holds = (if other(q, "number_equality"@) {
                    same_number(v, Value::Str(exact@))
                } else {
                    text_matches(v, exact@, Case::Exact)
                }) != negated;
                let u = Value::Str(exact@);
                crate::told::lemma_text_worth(w, first, s, exact@);
                assert(worth(w, given, s, u));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, holds) by {
                    lemma_made_open(seq![bare, opened, r.formal()], tested_term, Op::Eq(None), all, how, named, As::Str, As::Number, p);
                    let t = p->Test_0;
                    lemma_read_as(Op::Eq(None), t);
                    assert(taken_if(w.env, t.convert) == Some(to));
                    let done = How { converted: Some(to), ..how };
                    lemma_open_tells(w, t, done, to, s, v, u);
                    lemma_one_passes(w.env, w.module.tokenizers, t.op, Case::Exact, done, v, u);
                    if other(q, "number_equality"@) {
                        lemma_number_compare(w.env, w.module.tokenizers, means::Op::Eq, v, u);
                    } else {
                        lemma_text_compare(w.env, w.module.tokenizers, Op::Eq(None), v, exact@);
                        text::lemma_asks_whole(exact@);
                        lemma_as_it_is(v);
                        assert(text_matches(v, exact@, Case::Exact) == text_is(v, means::Op::Eq, exact@));
                    }
                }
            }
        }
        r
    }

    /// A value equal to a written one with no star. Whether two writings of one
    /// number are equal is not settled, so a number against a field of unknown
    /// type is a comparison as text or as numbers.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < exact@.len() ==> #[trigger] exact@[i] != '*',
            !(exact@.len() > 0 && meaning::all_stars(exact@)),
        ensures
            get(r.formal(), "from"@) is None,
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) && (numeric ==> !(v is Bool))
                    ==> true_when(w, r, s, equals(q, v, exact@, numeric) != negated),
    )]
    pub(super) fn exact(
        &self,
        read: Term,
        numeric: bool,
        exact: &str,
        negated: bool,
        at: ByteSpan,
    ) -> Predicate {
        let letters = characters(exact);
        match (writes_number(letters.as_slice()), numeric) {
            (true, true) => self.exact_number(read, exact, negated, at),
            (true, false) => self.number_or_text(read, exact, negated, at),
            (false, _) => self.exact_text(read, exact, negated, at),
        }
    }
}

verus! {

/// How a test that reads both sides as texts is put together.
pub(super) open spec fn as_texts(negated: bool, missing: Truth) -> How {
    How { all: false, every: None, converted: Some(As::Str), negated, missing }
}

/// Whether an operator is one of these, in the letter case that is written.
pub(super) open spec fn usual(op: Op) -> bool {
    match op {
        Op::Eq(None) | Op::Lt | Op::Le | Op::Gt | Op::Ge => true,
        Op::Prefix(c) | Op::Suffix(c) | Op::Contains(c) => c.formal() == Case::Exact.formal(),
        Op::Glob(c, wildcards) => c.formal() == Case::Exact.formal() && wildcards is Star,
        _ => false,
    }
}

/// Whether it is one of texts.
pub(super) open spec fn of_texts(op: Op) -> bool {
    usual(op) && !(op is Lt || op is Le || op is Gt || op is Ge)
}

/// What the definition reads such an operator as.
pub(super) open spec fn meant(op: Op) -> means::Op {
    match op {
        Op::Eq(_) => means::Op::Eq,
        Op::Lt => means::Op::Lt,
        Op::Le => means::Op::Le,
        Op::Gt => means::Op::Gt,
        Op::Ge => means::Op::Ge,
        Op::Prefix(_) => means::Op::Prefix,
        Op::Suffix(_) => means::Op::Suffix,
        Op::Contains(_) => means::Op::Contains,
        _ => means::Op::Glob(means::Choice::Set(Wildcards::Star)),
    }
}

/// The definition reads such an operator as it is meant, in that letter case.
pub(super) proof fn lemma_read_as(op: Op, t: means::Test)
    requires
        usual(op),
        op_says(op, t.op),
        case_says(op, t.case),
    ensures
        t.op == meant(op),
        t.case == means::Choice::Set(Case::Exact),
{
    Case::Exact.lemma_reads();
    Wildcards::Star.lemma_reads();
}

/// `not present` holds when there is no value.
proof fn lemma_absent_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(
            w,
            means::Predicate::Not(
                Box::new(means::Predicate::Present(x, means::Choice::Set(false))),
            ),
            at,
            !there(v),
        ),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    let whole = means::Predicate::Not(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, whole, here) matches Ok(
        t,
    ) && (t is True <==> !there(v))) by {
        lemma_pred(w, whole, here);
        lemma_pred(w, p, here);
    }
}

/// The characters that a number is written with leave no place for a star.
proof fn lemma_no_number_has_a_star(of: Text)
    ensures
        is_number(of) ==> forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] != '*',
{
    if is_number(of) {
        let body = unsigned(of);
        let whole = leading(body);
        let rest = body.skip(whole as int);
        lemma_digits_first(body);
        if rest.len() > 0 && rest[0] == '.' {
            let after = rest.skip(1);
            let more = leading(after);
            lemma_digits_first(after);
            lemma_exponent(after.skip(more as int));
            assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] != '*' by {
                if i >= more {
                    assert(after.skip(more as int)[i - more] == after[i]);
                }
            }
            assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] != '*' by {
                if i > 0 {
                    assert(after[i - 1] == rest[i]);
                }
            }
        } else {
            lemma_exponent(rest);
        }
        assert forall|i: int| 0 <= i < body.len() implies #[trigger] body[i] != '*' by {
            if i >= whole {
                assert(rest[i - whole] == body[i]);
            }
        }
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] != '*' by {
            if body != of && i > 0 {
                assert(body[i - 1] == of[i]);
            }
        }
    }
}

/// What `leading` counts are digits.
proof fn lemma_digits_first(of: Text)
    ensures
        leading(of) <= of.len(),
        forall|i: int| 0 <= i < leading(of) ==> '0' <= #[trigger] of[i] <= '9',
    decreases of.len(),
{
    if of.len() > 0 && '0' <= of[0] && of[0] <= '9' {
        let rest = of.skip(1);
        lemma_digits_first(rest);
        assert forall|i: int| 0 <= i < leading(of) implies '0' <= #[trigger] of[i] <= '9' by {
            if i > 0 {
                assert(rest[i - 1] == of[i]);
            }
        }
    }
}

/// An exponent has no star.
proof fn lemma_exponent(of: Text)
    requires
        is_exponent(of),
    ensures
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] != '*',
{
    if of.len() > 0 {
        let after = of.skip(1);
        let digits = unsigned(after);
        lemma_digits_first(digits);
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] != '*' by {
            if i > 0 {
                assert(after[i - 1] == of[i]);
                if digits != after && i > 1 {
                    assert(digits[i - 2] == of[i]);
                }
            }
        }
    }
}

/// A value that is one string, or a text, is itself as the one.
pub(super) proof fn lemma_as_it_is(v: Value)
    requires
        one_string(v),
    ensures
        one(v) == v,
        listed(one(v)) == seq![v],
{
}

/// One value beside one other: the test passes when they are decided to meet, and
/// a negated one when they are not.
pub(super) proof fn lemma_one_passes(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    how: How,
    v: Value,
    u: Value,
)
    requires
        one_string(v),
        one_string(u),
        !how.all,
        how.every is None,
        how.missing == if how.negated {
            Truth::True
        } else {
            Truth::False
        },
    ensures
        passes(e, own, op, case, how, v, seq![u]) == ((compare(
            e,
            own,
            asking(op, case, how.converted),
            v,
            u,
        ) is True) != how.negated),
{
    let values = seq![u];
    lemma_as_it_is(v);
    lemma_as_it_is(u);
    lemma_compared_ones(values, Elements::Any);
    assert(against(values) =~= values);
    assert(values[0] == u);
    assert(listed(one(v))[0] == v);
    let p = asking(op, case, how.converted);
    if v is Missing || u is Missing {
        assert(!(compare(e, own, p, v, u) is True));
        assert(!(compare(e, own, p, v, u) is False));
    }
}

/// Texts are compared as the definition's operators on texts say.
pub(super) proof fn lemma_text_compare(e: Env, own: Map<Text, Text>, op: Op, v: Value, x: Text)
    requires
        of_texts(op),
    ensures
        (compare(e, own, asking(meant(op), Case::Exact, Some(As::Str)), v, Value::Str(x)) is True)
            == text_is(v, meant(op), x),
{
    hide(compare);
    if op is Eq {
        lemma_text_equal(e, own, v, x);
    } else {
        lemma_text_found(e, own, meant(op), v, x);
    }
}

/// The same of equality.
proof fn lemma_text_equal(e: Env, own: Map<Text, Text>, v: Value, x: Text)
    ensures
        (compare(
            e,
            own,
            asking(means::Op::Eq, Case::Exact, Some(As::Str)),
            v,
            Value::Str(x),
        ) is True) == text_is(v, means::Op::Eq, x),
{
    hide(opentide_semantics::text::read_number);
    lemma_one_is_settled(v);
    reveal(compare);
    assert(as_text(Value::Str(x)) == Some(x));
}

/// The same of the operators that look for one text in another.
proof fn lemma_text_found(e: Env, own: Map<Text, Text>, op: means::Op, v: Value, x: Text)
    requires
        op is Prefix || op is Suffix || op is Contains || op == means::Op::Glob(
            means::Choice::Set(Wildcards::Star),
        ),
    ensures
        (compare(e, own, asking(op, Case::Exact, Some(As::Str)), v, Value::Str(x)) is True)
            == text_is(v, op, x),
{
    hide(compare);
    hide(on_texts);
    lemma_texts_compared(e, own, op, v, x);
    if let Some(s) = as_text(v) {
        lemma_texts_found(e, own, op, s, x);
    }
}

/// Such an operator compares the text of the value, when it has one.
proof fn lemma_texts_compared(e: Env, own: Map<Text, Text>, op: means::Op, v: Value, x: Text)
    requires
        op is Prefix || op is Suffix || op is Contains || op is Glob,
    ensures
        (compare(e, own, asking(op, Case::Exact, Some(As::Str)), v, Value::Str(x)) is True) == (
        as_text(v) matches Some(s) && on_texts(e, own, op, Case::Exact, s, x) is True),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(on_texts);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::test::in_network);
    lemma_one_is_settled(v);
    reveal(compare);
    assert(as_text(Value::Str(x)) == Some(x));
}

/// What it says of two texts.
proof fn lemma_texts_found(e: Env, own: Map<Text, Text>, op: means::Op, s: Text, x: Text)
    requires
        op is Prefix || op is Suffix || op is Contains || op == means::Op::Glob(
            means::Choice::Set(Wildcards::Star),
        ),
    ensures
        (on_texts(e, own, op, Case::Exact, s, x) is True) == text_is(Value::Str(s), op, x),
{
    reveal(on_texts);
}

/// A test of texts, not negated, passes when the text of one element of the value
/// does.
pub(super) proof fn lemma_any_passes(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    v: Value,
    x: Text,
)
    ensures
        passes(e, own, op, case, as_texts(false, Truth::False), v, seq![Value::Str(x)]) == (exists|
            i: int,
        |
            0 <= i < listed(one(v)).len() && compare(
                e,
                own,
                asking(op, case, Some(As::Str)),
                #[trigger] listed(one(v))[i],
                Value::Str(x),
            ) is True),
{
    hide(compare);
    let u = Value::Str(x);
    let values = seq![u];
    lemma_compared_ones(values, Elements::Any);
    assert(against(values) =~= values);
    assert(values[0] == u);
    let of = listed(one(v));
    let p = asking(op, case, Some(As::Str));
    assert forall|i: int| 0 <= i < of.len() implies (beside(
        e,
        own,
        op,
        case,
        Some(As::Str),
        #[trigger] of[i],
        values,
        true,
        false,
    ) == (compare(e, own, p, of[i], u) is True)) by {
        if compare(e, own, p, of[i], u) is True {
            assert(decided(e, own, op, case, Some(As::Str), of[i], values[0], true));
        }
    }
}

/// A value as the definition's conversion to a number reads it: a boolean is 1 or 0. It
/// is a text to LogScale, so a boolean that would change an answer is left out first.
pub(super) open spec fn one_or_nought(v: Value) -> Value {
    match v {
        Value::Bool(b) => Value::Int(
            if b {
                1
            } else {
                0
            },
        ),
        _ => v,
    }
}

/// Whether 1 or 0 may stand so beside a written number, which the value of a boolean
/// then would: of every number that is not whole, without a look at it.
spec fn meant_bool_stands(sign: Sign, of: Text) -> bool {
    match read_number(of) {
        Some(Value::Int(n)) => match sign {
            Sign::Lt => n > 0,
            Sign::Le => n >= 0,
            Sign::Gt => n < 1,
            Sign::Ge => n <= 1,
            _ => n == 0 || n == 1,
        },
        Some(_) => true,
        None => false,
    }
}

/// Whole numbers stand in their own order.
proof fn lemma_whole_keys(a: int, b: int)
    ensures
        keys(key(Value::Int(a)), key(Value::Int(b))) == (if a < b {
            Turn::Before
        } else if a > b {
            Turn::After
        } else {
            Turn::Tied
        }),
        key(Value::Int(a)) == key(Value::Int(b)) <==> a == b,
{
    let unit = two_to(1074) as int;
    lemma_positive(1074);
    assert(a < b ==> a * unit < b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(a > b ==> a * unit > b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
}

/// Where neither 1 nor 0 stands so beside a written number, a boolean does not.
proof fn lemma_bool_stands_not(sign: Sign, v: Value, of: Text)
    requires
        v is Bool,
        !meant_bool_stands(sign, of),
    ensures
        sign is Eq ==> !same_number(one_or_nought(v), Value::Str(of)),
        sign is Lt || sign is Le || sign is Gt || sign is Ge ==> ordered(
            sign,
            one_or_nought(v),
            Value::Str(of),
        ) != Value::Bool(true),
{
    hide(read_number);
    hide(keys);
    hide(key);
    reveal(counted);
    if let Some(Value::Int(n)) = read_number(of) {
        lemma_whole_keys(one_or_nought(v)->Int_0, n);
    }
}

/// A value stands so beside a written number as what was left of it does.
proof fn lemma_order_written(sign: Sign, v: Value, x: Value, of: Text)
    requires
        sign is Lt || sign is Le || sign is Gt || sign is Ge,
        x == no_bool(v) || (x == v && (v is Bool ==> !meant_bool_stands(sign, of))),
    ensures
        (ordered(sign, one_or_nought(x), one_or_nought(written_number(of))) == Value::Bool(true))
            == (ordered(sign, v, Value::Str(of)) == Value::Bool(true)),
{
    hide(read_number);
    hide(keys);
    hide(key);
    let u = written_number(of);
    lemma_written(of);
    super::expressed::lemma_reads_a_number(Value::Str(of));
    assert(one_or_nought(u) == u);
    if v is Bool {
        assert(counted(v) is None && counted(Value::Missing) is None) by {
            reveal(counted);
        }
        if x == v {
            lemma_bool_stands_not(sign, v, of);
        }
    } else {
        assert(one_or_nought(x) == v);
    }
}

/// A boolean is no number, and its text is that of none.
proof fn lemma_bool_no_number(v: Value, of: Text)
    requires
        one_string(v),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] != '*',
    ensures
        v is Bool ==> !same_number(v, Value::Str(of)),
        v is Bool && !meant_bool_stands(Sign::Eq, of) ==> !same_number(
            one_or_nought(v),
            Value::Str(of),
        ),
        v is Bool && is_number(of) ==> !text_matches(v, of, Case::Exact) && !text_matches(
            Value::Missing,
            of,
            Case::Exact,
        ),
{
    reveal(counted);
    if v is Bool && !meant_bool_stands(Sign::Eq, of) {
        lemma_bool_stands_not(Sign::Eq, v, of);
    }
    if v is Bool && is_number(of) {
        reveal_strlit("true");
        reveal_strlit("false");
        assert(!is_number("true"@)) by {
            assert(leading("true"@) == 0);
        }
        assert(!is_number("false"@)) by {
            assert(leading("false"@) == 0);
        }
        text::lemma_asks_whole(of);
        lemma_as_it_is(v);
        lemma_as_it_is(Value::Missing);
    }
}

/// A value, a boolean as 1 or 0, is counted as the definition's conversion to a number
/// reads it, and what is read so is a whole number or a double.
proof fn lemma_counted(v: Value)
    requires
        one_string(v),
    ensures
        counted(one_or_nought(v)) == opentide_semantics::test::as_number(v),
        counted(one_or_nought(v)) matches Some(x) ==> (x is Int || x is Real),
{
    reveal(counted);
    reveal(opentide_semantics::text::read_number);
}

/// Numbers are compared as `meaning` compares them.
pub(super) proof fn lemma_number_compare(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    v: Value,
    u: Value,
)
    requires
        op is Eq || op is Lt || op is Le || op is Gt || op is Ge,
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(op, Case::Exact, Some(As::Number)), v, u) is True) == match op {
            means::Op::Eq => same_number(one_or_nought(v), one_or_nought(u)),
            means::Op::Lt => ordered(Sign::Lt, one_or_nought(v), one_or_nought(u)) == Value::Bool(
                true,
            ),
            means::Op::Le => ordered(Sign::Le, one_or_nought(v), one_or_nought(u)) == Value::Bool(
                true,
            ),
            means::Op::Gt => ordered(Sign::Gt, one_or_nought(v), one_or_nought(u)) == Value::Bool(
                true,
            ),
            _ => ordered(Sign::Ge, one_or_nought(v), one_or_nought(u)) == Value::Bool(true),
        },
{
    hide(compare);
    if op is Eq {
        lemma_number_equal(e, own, v, u);
    } else {
        lemma_number_ordered(e, own, op, v, u);
    }
}

/// The same of equality.
proof fn lemma_number_equal(e: Env, own: Map<Text, Text>, v: Value, u: Value)
    requires
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(means::Op::Eq, Case::Exact, Some(As::Number)), v, u) is True)
            == same_number(one_or_nought(v), one_or_nought(u)),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    lemma_as_it_is(v);
    lemma_as_it_is(u);
    lemma_counted(v);
    lemma_counted(u);
    reveal(compare);
    let p = asking(means::Op::Eq, Case::Exact, Some(As::Number));
    if v is Missing || u is Missing {
        assert(!(compare(e, own, p, v, u) is True));
    } else {
        assert(opentide_semantics::test::conversion(means::Op::Eq, Some(As::Number)) == Some(
            As::Number,
        ));
        match (counted(one_or_nought(v)), counted(one_or_nought(u))) {
            (Some(x), Some(y)) => {
                assert(opentide_semantics::test::folded(Case::Exact, x) == x);
                assert(opentide_semantics::test::folded(Case::Exact, y) == y);
            },
            _ => {},
        }
    }
}

/// The same of an order.
proof fn lemma_number_ordered(e: Env, own: Map<Text, Text>, op: means::Op, v: Value, u: Value)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(op, Case::Exact, Some(As::Number)), v, u) is True) == match op {
            means::Op::Lt => ordered(Sign::Lt, one_or_nought(v), one_or_nought(u)) == Value::Bool(
                true,
            ),
            means::Op::Le => ordered(Sign::Le, one_or_nought(v), one_or_nought(u)) == Value::Bool(
                true,
            ),
            means::Op::Gt => ordered(Sign::Gt, one_or_nought(v), one_or_nought(u)) == Value::Bool(
                true,
            ),
            _ => ordered(Sign::Ge, one_or_nought(v), one_or_nought(u)) == Value::Bool(true),
        },
{
    hide(compare);
    hide(opentide_semantics::value::keys);
    lemma_counted(v);
    lemma_counted(u);
    let p = asking(op, Case::Exact, Some(As::Number));
    if v is Missing || u is Missing {
        reveal(counted);
        reveal(opentide_semantics::text::read_number);
        reveal(compare);
        assert(!(compare(e, own, p, v, u) is True));
    } else if counted(one_or_nought(v)) is Some && counted(one_or_nought(u)) is Some {
        let (x, y) = (counted(one_or_nought(v))->0, counted(one_or_nought(u))->0);
        lemma_numbers_ordered(e, own, op, v, u, x, y);
    } else {
        lemma_no_order(e, own, op, v, u);
    }
}

/// Two values that are counted are compared by their numbers.
proof fn lemma_numbers_ordered(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    v: Value,
    u: Value,
    x: Value,
    y: Value,
)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
        one_string(v),
        one_string(u),
        !(v is Missing),
        !(u is Missing),
        opentide_semantics::test::as_number(v) == Some(x),
        opentide_semantics::test::as_number(u) == Some(y),
        x is Int || x is Real,
        y is Int || y is Real,
    ensures
        (compare(e, own, asking(op, Case::Exact, Some(As::Number)), v, u) is True) == {
            let stands = keys(key(x), key(y));
            match op {
                means::Op::Lt => stands is Before,
                means::Op::Le => !(stands is After),
                means::Op::Gt => stands is After,
                _ => !(stands is Before),
            }
        },
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::test::as_number);
    lemma_as_it_is(v);
    lemma_as_it_is(u);
    reveal(compare);
    assert(opentide_semantics::test::conversion(op, Some(As::Number)) == Some(As::Number));
    assert(opentide_semantics::test::folded(Case::Exact, x) == x);
    assert(opentide_semantics::test::folded(Case::Exact, y) == y);
}

/// A value that is not counted stands in no order.
proof fn lemma_no_order(e: Env, own: Map<Text, Text>, op: means::Op, v: Value, u: Value)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
        one_string(v),
        one_string(u),
        !(v is Missing),
        !(u is Missing),
        opentide_semantics::test::as_number(v) is None || opentide_semantics::test::as_number(
            u,
        ) is None,
    ensures
        !(compare(e, own, asking(op, Case::Exact, Some(As::Number)), v, u) is True),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::test::as_number);
    lemma_as_it_is(v);
    lemma_as_it_is(u);
    reveal(compare);
    assert(opentide_semantics::test::conversion(op, Some(As::Number)) == Some(As::Number));
}

/// The constant of a written number is read as the number that the text writes.
pub(super) proof fn lemma_written(of: Text)
    ensures
        one_string(written_number(of)),
        counted(written_number(of)) == counted(Value::Str(of)),
{
    reveal(counted);
}

/// A text stands anywhere in another exactly where the pattern of it between stars
/// matches, when it has no star.
proof fn lemma_anywhere(v: Value, x: Text)
    requires
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != '*',
    ensures
        text_matches(v, meaning::anywhere(x), Case::Exact) == text_is(v, means::Op::Contains, x),
{
    assert(meaning::anywhere(x) =~= text::stars(1) + x + text::stars(1));
    text::lemma_asks_part(1, x, 1);
}

/// Whether the text of a value is so beside a written one.
pub(super) open spec fn text_is(v: Value, op: means::Op, x: Text) -> bool {
    as_text(v) matches Some(s) && match op {
        means::Op::Eq => s == x,
        means::Op::Prefix => starts(s, x),
        means::Op::Suffix => ends(s, x),
        means::Op::Contains => contains(s, x),
        _ => matched(s, pieces(x, Wildcards::Star, Case::Exact)),
    }
}

} // verus!

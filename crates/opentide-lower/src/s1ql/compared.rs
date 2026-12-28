//! Comparisons of a value with literals and with another value, and the searches of
//! `message`.
//!
//! What is proved: each is true of an event exactly when `meaning` says so.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Against, Form, Literal, Part, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any as some_true;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Elements, Fraction, Kind as Type, OnFail, Word};
use vstd::prelude::*;

use super::kind::{Kind, kind_of, number, too_long, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, calls, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls,
    lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, each, lemma_plain_options, lemma_test, lemma_usual, op_says, says,
    says_term,
};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{any, both, literal, not, present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, lemma_tests_tell, meets, tells, tests, there, true_when, value_in, worth,
};
use crate::words::{Dialect, Span, Truth};

/// What a comparison is of.
#[verus_verify]
pub struct Subject {
    /// Its value, a time being one.
    pub term: Term,
    /// What it is known to be.
    pub kind: Option<Kind>,
    /// Whether it is a field of the event, which a quoted number is converted for.
    pub own: bool,
    /// Whether it may be `NaN`.
    pub nan: bool,
}

verus! {

impl Subject {
    /// The subject it is, with this value.
    pub open spec fn of(self, v: Value) -> meaning::Subject {
        meaning::Subject { v, kind: self.kind, own: self.own, nan: self.nan }
    }
}

} // verus!
#[verus_verify]
impl Lower<'_, '_> {
    /// The operator of the definition that an operator is.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, o: means::Op, c: means::Choice<Case>|
                #![trigger self.fits(q, w, here), op_says(r, o), case_says(r, c)]
                self.fits(q, w, here) && op_says(r, o) && case_says(r, c)
                    ==> o == meaning::op_of(sign) && taken(w.env, c) == meaning::sign_case(q, sign),
    )]
    fn op(&self, sign: Sign) -> Op {
        proof! {
            Dialect::Java.lemma_reads();
            Span::Part.lemma_reads();
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
        }
        match sign {
            Sign::Lt => Op::Lt,
            Sign::Le => Op::Le,
            Sign::Gt => Op::Gt,
            Sign::Ge => Op::Ge,
            Sign::In(false) => Op::Eq(Some(self.folding(false))),
            Sign::Contains(exact) => Op::Contains(self.folding(exact)),
            Sign::Prefix(exact) => Op::Prefix(self.folding(exact)),
            Sign::Suffix(exact) => Op::Suffix(self.folding(exact)),
            Sign::Matches(exact) => Op::Regex(self.folding(exact), Dialect::Java, "", Span::Part),
            _ => Op::Eq(None),
        }
    }

    /// The time that a number of nanoseconds is.
    #[verus_spec(r =>
        ensures
            value_in(of) matches Some(v) ==> self.gives(r, |q: Asked| meaning::moment(q.env, v)),
    )]
    fn moment(&self, of: Constant, at: ByteSpan) -> Term {
        let number = self.constant(of, at);
        proof_decl! { let ghost counted = number; }
        let args = vec![number];
        proof_decl! { let ghost given = args@; }
        let cast = Term::call("cast", args);
        proof_decl! { let ghost first = cast.formal(); }
        let as_time = cast.with("to", "time");
        proof_decl! { let ghost second = as_time.formal(); }
        let time = as_time.with("unit", "1ns");
        proof_decl! { let ghost third = time.formal(); }
        let r = term(self.s, time, at);
        proof! {
            reveal_strlit("cast");
            reveal_strlit("to");
            reveal_strlit("unit");
            reveal_strlit("on_fail");
            reveal_strlit("fraction");
            reveal_strlit("call");
            reveal_strlit("args");
            reveal_strlit("lists");
            reveal_strlit("field");
            reveal_strlit("const");
            let list = each(given);
            lemma_calls("cast"@, list);
            lemma_option(first, "cast"@, list, "to"@, formal::Json::Str("time"@), second);
            lemma_option(second, "cast"@, list, "unit"@, formal::Json::Str("1ns"@), third);
            if value_in(of) is Some {
                let v = value_in(of)->0;
                let gives = |q: Asked| meaning::moment(q.env, v);
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, gives(q)) by {
                    let same = |q: Asked| v;
                    assert(worth(w, counted, here, same(q)));
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(w, x, here, meaning::moment(w.env, v)) by {
                        assert(says_term(third, x));
                        lemma_cast_time(third, list, x);
                        let f = x->Call_0;
                        let xs = x->Call_1;
                        lemma_arguments_give(w, given, xs, here, seq![v]);
                        assert forall|there: Scope| #[trigger] alike(there, here) implies call(
                            w.env,
                            f,
                            seq![v],
                            false,
                            opentide_semantics::spelled::inner_of(w, f, there),
                        ) == Ok::<Value, opentide_semantics::env::Stop>(meaning::moment(w.env, v)) by {
                            lemma_moment_call(w.env, v, opentide_semantics::spelled::inner_of(w, f, there));
                        }
                        lemma_call_gives(w, f, xs, here, seq![v], meaning::moment(w.env, v));
                    }
                }
            }
        }
        r
    }

    /// Whether no page says if a literal equals a text of its digits.
    #[verus_spec(r =>
        ensures
            forall|v: Value| r == meaning::asks_digits(#[trigger] of.of(v), sign, *literal),
    )]
    fn asks_digits(of: &Subject, sign: Sign, literal: &Literal) -> bool {
        matches!(literal, Literal::Number(_))
            && of.own
            && !matches!(sign, Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge)
            && !matches!(of.kind, Some(Kind::Number | Kind::Time))
    }

    /// Adds what a literal may be against a subject.
    #[verus_spec(
        ensures
            forall|q: Asked, w: World, here: Scope|
                #[trigger] self.fits(q, w, here) ==> added(
                    w, old(values)@, final(values)@, here,
                    meaning::stands_for(q.env, of.of(Value::Missing), sign, *literal, digits),
                ),
    )]
    fn stands_for(
        &self,
        of: &Subject,
        sign: Sign,
        literal: &Literal,
        digits: bool,
        values: &mut Vec<Term>,
        at: ByteSpan,
    ) {
        proof! {
            assert(forall|v: Value| #[trigger] of.of(v).kind == of.kind && of.of(v).own == of.own);
        }
        match literal {
            Literal::Text(text) => match (number(text), of.kind) {
                (Some(n), Some(Kind::Time)) if of.own => values.push(self.moment(n, at)),
                (Some(n), Some(Kind::Number)) if of.own => values.push(self.constant(n, at)),
                (Some(n), None) if of.own => {
                    values.push(self.text(text, at));
                    values.push(self.constant(n, at));
                }
                _ => values.push(self.text(text, at)),
            },
            Literal::Number(text) => {
                proof! {
                    assert(meaning::written(*literal) == meaning::written_number(text@));
                }
                let Some(n) = number(text) else { return };
                if matches!(of.kind, Some(Kind::Time)) {
                    values.push(self.moment(n, at));
                    return;
                }
                values.push(self.constant(n, at));
                proof! {
                    assert(of.of(Value::Missing).kind == of.kind);
                }
                if digits && Self::asks_digits(of, sign, literal) {
                    values.push(self.text(text, at));
                }
            }
            Literal::Bool(is) => values.push(self.constant(Constant::Bool(*is), at)),
            Literal::Null => {}
        }
    }

    /// The test of a subject against what some literals stand for.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) ==> true_when(
                    w, r, here,
                    meaning::meets_one(
                        q, meaning::op_of(sign), meaning::sign_case(q, sign), v,
                        meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits),
                    ) != (sign is Ne),
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn equals(
        &self,
        of: &Subject,
        sign: Sign,
        literals: &[(Literal, ByteSpan)],
        digits: bool,
        at: ByteSpan,
    ) -> Predicate {
        let mut values = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= literals@.len(),
                forall|q: Asked, w: World, here: Scope|
                    #[trigger] self.fits(q, w, here) ==> all_worth(
                        w, values@, here,
                        meaning::stand_for(q.env, of.of(Value::Missing), sign, literals_of(literals@).take(i as int), digits),
                    ),
            decreases literals@.len() - i,
        ))]
        while i < literals.len() {
            let (literal, below) = &literals[i];
            proof_decl! { let ghost before = values@; }
            self.stands_for(of, sign, literal, digits, &mut values, *below);
            proof! {
                let of_them = literals_of(literals@);
                let next = of_them.take(i + 1);
                assert(next.drop_last() =~= of_them.take(i as int));
                assert(next.last() == literals@[i as int].0);
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies all_worth(
                    w, values@, here,
                    meaning::stand_for(q.env, of.of(Value::Missing), sign, next, digits),
                ) by {
                    let s = of.of(Value::Missing);
                    lemma_added(
                        w, before, values@, here,
                        meaning::stand_for(q.env, s, sign, of_them.take(i as int), digits),
                        meaning::stands_for(q.env, s, sign, *literal, digits),
                    );
                }
            }
            i += 1;
        }
        proof! {
            assert(literals_of(literals@).take(i as int) =~= literals_of(literals@));
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) implies all_worth(
                    w, values@, here,
                    meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits),
                ) && flat(meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits)) by {
                lemma_stand_for_alike(q.env, of.of(v), of.of(Value::Missing), sign, literals_of(literals@), digits);
                lemma_stand_for_flat(q.env, of.of(v), sign, literals_of(literals@), digits);
            }
        }
        let negated = matches!(sign, Sign::Ne);
        if values.is_empty() {
            let r = literal(self.s, negated, at);
            proof! {
                assert forall|q: Asked, w: World, here: Scope, v: Value|
                    #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                    self.fits(q, w, here) && worth(w, of.term, here, v) implies true_when(
                        w, r, here,
                        meaning::meets_one(
                            q, meaning::op_of(sign), meaning::sign_case(q, sign), v,
                            meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits),
                        ) != (sign is Ne),
                    ) by {
                    let against = meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits);
                    assert(all_worth(w, values@, here, against));
                    assert(against.len() == 0);
                    assert(!meaning::meets_one(q, meaning::op_of(sign), meaning::sign_case(q, sign), v, against));
                }
            }
            return r;
        }
        let missing = if negated { Truth::True } else { Truth::False };
        proof_decl! { let ghost given = values@; }
        let left = of.term.again();
        let op = self.op(sign);
        proof_decl! { let ghost asked = op; }
        let test = Predicate::test(left, op, values, missing);
        proof_decl! { let ghost first = test.formal(); }
        let made = if negated { test.negated() } else { test };
        proof_decl! { let ghost last = made.formal(); }
        let r = put(self.s, made, at);
        proof! {
            Truth::True.lemma_reads();
            Truth::False.lemma_reads();
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) implies true_when(
                    w, r, here,
                    meaning::meets_one(
                        q, meaning::op_of(sign), meaning::sign_case(q, sign), v,
                        meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits),
                    ) != (sign is Ne),
                ) by {
                let against = meaning::stand_for(q.env, of.of(v), sign, literals_of(literals@), digits);
                let found = meaning::meets_one(q, meaning::op_of(sign), meaning::sign_case(q, sign), v, against);
                assert(all_worth(w, given, here, against));
                assert(flat(against));
                assert(worth(w, left, here, v));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, found != (sign is Ne)) by {
                    assert(says(last, p));
                    if sign is Ne {
                        lemma_negated(first, last, left, asked, given, p);
                        let t = p->Test_0;
                        let plain = means::Predicate::Test(positive(t));
                        lemma_tests_tell(w, plain, left, asked, given, here, v, against);
                        assert(taken(w.env, t.case) == meaning::sign_case(q, sign));
                        lemma_negated_tells(w, positive(t), t, here, found);
                    } else {
                        lemma_usual_tests(last, left, asked, given, p);
                        let t = p->Test_0;
                        lemma_tests_tell(w, p, left, asked, given, here, v, against);
                        assert(taken(w.env, t.case) == meaning::sign_case(q, sign));
                    }
                }
            }
        }
        r
    }

    /// `contains`, `matches`, `starts_with`, `ends_with`: of texts.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) ==> true_when(
                    w, r, here,
                    meaning::text_meets(q, of.of(v), sign, literals@.map_values(|x: (Literal, ByteSpan)| x.0), at),
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn text_test(
        &self,
        of: &Subject,
        sign: Sign,
        literals: &[(Literal, ByteSpan)],
        at: ByteSpan,
    ) -> Predicate {
        if matches!(of.kind, Some(Kind::Time))
            || of.own && matches!(of.kind, Some(Kind::Number | Kind::Bool))
        {
            // "A number is not matched."
            return literal(self.s, false, at);
        }
        let mut texts = Vec::new();
        let mut long = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= literals@.len(),
                of.kind != Some(Kind::Time),
                !(of.own && (of.kind == Some(Kind::Number) || of.kind == Some(Kind::Bool))),
                texts@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] literals@[j]).0 is Text,
                long == (sign is Matches && exists|j: int|
                    0 <= j < i && meaning::too_long(meaning::text_in((#[trigger] literals@[j]).0))),
                forall|q: Asked, w: World, here: Scope, j: int|
                    #![trigger self.fits(q, w, here), texts@[j]]
                    self.fits(q, w, here) && 0 <= j < i ==> worth(w, texts@[j], here, Value::Str(meaning::text_in(literals@[j].0))),
            decreases literals@.len() - i,
        ))]
        while i < literals.len() {
            let (value, below) = &literals[i];
            let Literal::Text(text) = value else {
                let r = self.boxed_so("contains", Why::Unsupported, at);
                proof! {
                    let of_them = literals_of(literals@);
                    assert(of_them[i as int] == literals@[i as int].0);
                    assert(!(of_them[i as int] is Text));
                    assert forall|q: Asked, w: World, here: Scope, v: Value|
                        #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                        self.fits(q, w, here) implies true_when(w, r, here, meaning::text_meets(q, of.of(v), sign, of_them, at)) by {
                        assert(!(of_them[i as int] is Text));
                        assert(meaning::text_meets(q, of.of(v), sign, of_them, at) == meaning::unsaid_so(q, "contains"@, at));
                    }
                }
                return r;
            };
            proof! {
                assert(meaning::text_in(literals@[i as int].0) == text@);
            }
            long = long || matches!(sign, Sign::Matches(_)) && too_long(text);
            proof_decl! { let ghost before = texts@; }
            texts.push(self.text(text, *below));
            proof! {
                assert forall|q: Asked, w: World, here: Scope, j: int|
                    #![trigger self.fits(q, w, here), texts@[j]]
                    self.fits(q, w, here) && 0 <= j < i + 1 implies worth(w, texts@[j], here, Value::Str(meaning::text_in(literals@[j].0))) by {
                    if j < i {
                        assert(texts@[j] == before[j]);
                    }
                }
            }
            i += 1;
        }
        proof! {
            let of_them = literals_of(literals@);
            assert forall|j: int| 0 <= j < of_them.len() implies #[trigger] of_them[j] == literals@[j].0 && of_them[j] is Text by {
                assert(literals@[j].0 is Text);
            }
            if long {
                let j = choose|j: int| 0 <= j < i && meaning::too_long(meaning::text_in((#[trigger] literals@[j]).0));
                assert(of_them[j] == literals@[j].0);
            }
            if sign is Matches && exists|j: int| 0 <= j < of_them.len() && meaning::too_long(meaning::text_in(#[trigger] of_them[j])) {
                let j = choose|j: int| 0 <= j < of_them.len() && meaning::too_long(meaning::text_in(#[trigger] of_them[j]));
                assert(of_them[j] == literals@[j].0);
                assert(long);
            }
        }
        if long {
            let r = self.boxed_so("matches", Why::Closed, at);
            proof! {
                let of_them = literals_of(literals@);
                assert forall|q: Asked, w: World, here: Scope, v: Value|
                    #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                    self.fits(q, w, here) implies true_when(w, r, here, meaning::text_meets(q, of.of(v), sign, of_them, at)) by {
                    assert(meaning::text_meets(q, of.of(v), sign, of_them, at) == meaning::unsaid_so(q, "matches"@, at));
                }
            }
            return r;
        }
        proof_decl! { let ghost given = texts@; }
        let left = of.term.again();
        let op = self.op(sign);
        proof_decl! { let ghost asked = op; }
        let test = Predicate::test(left, op, texts, Truth::False);
        proof_decl! { let ghost made = test.formal(); }
        let r = put(self.s, test, at);
        proof! {
            let of_them = literals_of(literals@);
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) implies true_when(
                    w, r, here, meaning::text_meets(q, of.of(v), sign, of_them, at),
                ) by {
                let against = Seq::new(of_them.len(), |j: int| Value::Str(meaning::text_in(of_them[j])));
                let found = meaning::meets_one(q, meaning::op_of(sign), meaning::sign_case(q, sign), v, against);
                assert(meaning::text_meets(q, of.of(v), sign, of_them, at) == found);
                assert(worth(w, left, here, v));
                assert forall|j: int| 0 <= j < given.len() implies worth(w, #[trigger] given[j], here, against[j]) && !(against[j] is List) by {
                    assert(of_them[j] == literals@[j].0);
                }
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, found) by {
                    assert(says(made, p));
                    lemma_usual_tests(made, left, asked, given, p);
                    let t = p->Test_0;
                    lemma_tests_tell(w, p, left, asked, given, here, v, against);
                    assert(taken(w.env, t.case) == meaning::sign_case(q, sign));
                }
            }
        }
        r
    }

    /// A comparison with literals.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) ==> true_when(
                    w, r, here,
                    meaning::literal_meets(q, of.of(v), sign, literals@.map_values(|x: (Literal, ByteSpan)| x.0), at),
                ),
    )]
    fn with_literals(
        &self,
        of: &Subject,
        sign: Sign,
        literals: &[(Literal, ByteSpan)],
        at: ByteSpan,
    ) -> Predicate {
        let mut asks = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= literals@.len(),
                forall|j: int| 0 <= j < i ==> meaning::written((#[trigger] literals@[j]).0) is Some,
                asks == exists|j: int|
                    0 <= j < i && meaning::asks_digits(of.of(Value::Missing), sign, (#[trigger] literals@[j]).0),
            decreases literals@.len() - i,
        ))]
        while i < literals.len() {
            let (literal, _) = &literals[i];
            if written(literal).is_none() {
                let r = self.boxed_so("number", Why::Unsupported, at);
                proof! {
                    let of_them = literals_of(literals@);
                    assert(of_them[i as int] == literals@[i as int].0);
                    assert(meaning::written(of_them[i as int]) is None);
                    assert forall|q: Asked, w: World, here: Scope, v: Value|
                        #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                        self.fits(q, w, here) implies true_when(w, r, here, meaning::literal_meets(q, of.of(v), sign, of_them, at)) by {
                        assert(meaning::literal_meets(q, of.of(v), sign, of_them, at) == meaning::unsaid_so(q, "number"@, at));
                    }
                }
                return r;
            }
            asks = asks || Self::asks_digits(of, sign, literal);
            i += 1;
        }
        proof! {
            let of_them = literals_of(literals@);
            assert forall|j: int| 0 <= j < of_them.len() implies meaning::written(#[trigger] of_them[j]) is Some by {
                assert(of_them[j] == literals@[j].0);
                assert(meaning::written(literals@[j].0) is Some);
            }
        }
        if matches!(
            sign,
            Sign::Contains(_) | Sign::Matches(_) | Sign::Prefix(_) | Sign::Suffix(_)
        ) {
            return self.text_test(of, sign, literals, at);
        }
        let strict = self.equals(of, sign, literals, false, at);
        if !asks {
            proof! {
                let of_them = literals_of(literals@);
                assert forall|q: Asked, w: World, here: Scope, v: Value|
                    #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                    self.fits(q, w, here) && worth(w, of.term, here, v) implies true_when(
                        w, strict, here, meaning::literal_meets(q, of.of(v), sign, of_them, at),
                    ) by {
                    assert forall|j: int| 0 <= j < of_them.len() implies !meaning::asks_digits(of.of(v), sign, #[trigger] of_them[j]) by {
                        assert(of_them[j] == literals@[j].0);
                        assert(!meaning::asks_digits(of.of(Value::Missing), sign, literals@[j].0));
                    }
                    lemma_no_digits(q.env, of.of(v), sign, of_them);
                }
            }
            return strict;
        }
        let lenient = self.equals(of, sign, literals, true, at);
        proof_decl! { let ghost (a, b) = (strict, lenient); }
        let r = self.either("number-against-text", strict, lenient, at);
        proof! {
            let of_them = literals_of(literals@);
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) implies true_when(
                    w, r, here, meaning::literal_meets(q, of.of(v), sign, of_them, at),
                ) by {
                let found = |digits: bool| meaning::meets_one(
                    q, meaning::op_of(sign), meaning::sign_case(q, sign), v,
                    meaning::stand_for(q.env, of.of(v), sign, of_them, digits),
                ) != (sign is Ne);
                assert(true_when(w, a, here, found(false)));
                assert(true_when(w, b, here, found(true)));
            }
        }
        r
    }

    /// A comparison with an expression, which has this value.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, value, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, value, here, u) ==> true_when(
                    w, r, here,
                    meaning::value_meets(q, of.of(v), sign, kind, u, at),
                ),
    )]
    fn with_value(
        &self,
        of: &Subject,
        sign: Sign,
        kind: Option<Kind>,
        value: Term,
        at: ByteSpan,
    ) -> Predicate {
        if matches!(sign, Sign::Matches(_)) {
            // The pattern of a field.
            return self.boxed_so("matches", Why::Unsupported, at);
        }
        let left = of.term.again();
        proof_decl! { let ghost (tested, other_side) = (left, value); }
        // Two times are compared as they are.
        let both_times = matches!(of.kind, Some(Kind::Time)) && matches!(kind, Some(Kind::Time));
        let (left, value) = if both_times {
            (left, value)
        } else {
            (
                self.computed(of.kind, left, at),
                self.computed(kind, value, at),
            )
        };
        proof_decl! { let ghost (a_term, b_term) = (left, value); }
        let first = left.again();
        let values = vec![value.again()];
        proof_decl! { let ghost given = values@; }
        let op = self.op(sign);
        proof_decl! { let ghost asked = op; }
        let test = Predicate::test(first, op, values, Truth::False);
        proof_decl! { let ghost made = test.formal(); }
        let test = put(self.s, test, at);
        proof_decl! { let ghost met = test; }
        proof! {
            Truth::False.lemma_reads();
            assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, other_side, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, other_side, here, u) implies {
                    let (a, b) = sides(w.env, of.kind, v, kind, u);
                    &&& worth(w, a_term, here, a)
                    &&& worth(w, b_term, here, b)
                    &&& true_when(
                        w, met, here,
                        meaning::meets_one(q, meaning::op_of(sign), meaning::sign_case(q, sign), a, listed(one(b))),
                    )
                } by {
                let (a, b) = sides(w.env, of.kind, v, kind, u);
                assert(worth(w, tested, here, v));
                assert(worth(w, a_term, here, a));
                assert(worth(w, b_term, here, b));
                assert(worth(w, first, here, a));
                assert(worth(w, given[0], here, b));
                let found = meaning::meets_one(q, meaning::op_of(sign), meaning::sign_case(q, sign), a, listed(one(b)));
                assert forall|p: means::Predicate| #[trigger] says(met.formal(), p) implies tells(w, p, here, found) by {
                    assert(says(made, p));
                    lemma_usual_tests(made, first, asked, given, p);
                    let t = p->Test_0;
                    lemma_one_value_tells(w, p, first, asked, given, here, a, b);
                    assert(taken(w.env, t.case) == meaning::sign_case(q, sign));
                }
            }
        }
        // `NaN` is equal to nothing, and neither before nor after it.
        let test = self.but_nan(of.nan, &left, test, at);
        proof_decl! { let ghost surely = test; }
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, other_side, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, other_side, here, u) implies true_when(
                    w, surely, here, met_by(q, of.nan, sign, sides(w.env, of.kind, v, kind, u)),
                ) by {
                let (a, b) = sides(w.env, of.kind, v, kind, u);
                assert(worth(w, a_term, here, a));
                assert(true_when(w, met, here, meaning::meets_one(q, meaning::op_of(sign), meaning::sign_case(q, sign), a, listed(one(b)))));
            }
        }
        if !matches!(sign, Sign::Eq | Sign::Ne | Sign::Le | Sign::Ge) {
            return test;
        }
        // "If both inputs are null, then they are treated as equal."
        let equal = self.or_both_null(test, left, value, at);
        proof_decl! { let ghost same = equal; }
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, other_side, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, other_side, here, u) implies true_when(
                    w, same, here, equals(q, of.nan, sign, sides(w.env, of.kind, v, kind, u)),
                ) by {
                let (a, b) = sides(w.env, of.kind, v, kind, u);
                assert(worth(w, a_term, here, a));
                assert(worth(w, b_term, here, b));
                assert(true_when(w, surely, here, met_by(q, of.nan, sign, (a, b))));
            }
        }
        if matches!(sign, Sign::Ne) {
            let r = not(self.s, equal, at);
            proof! {
                assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                    #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, other_side, here, u)]
                    self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, other_side, here, u) implies true_when(
                        w, r, here, !equals(q, of.nan, sign, sides(w.env, of.kind, v, kind, u)),
                    ) by {
                    assert(true_when(w, same, here, equals(q, of.nan, sign, sides(w.env, of.kind, v, kind, u))));
                }
            }
            return r;
        }
        equal
    }

    /// A comparison of a value that may be `NaN`, for which it does not hold.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, so: bool|
                #![trigger worth(w, *of, here, v), true_when(w, test, here, so)]
                worth(w, *of, here, v) && true_when(w, test, here, so)
                    ==> true_when(w, r, here, so && meaning::compares(nan, v)),
    )]
    fn but_nan(&self, nan: bool, of: &Term, test: Predicate, at: ByteSpan) -> Predicate {
        if !nan {
            return test;
        }
        proof_decl! { let ghost met = test; }
        let again = of.again();
        proof_decl! { let ghost read = again; }
        let sure = self.is_no_nan(again, at);
        proof_decl! { let ghost is_sure = sure; }
        let r = both(self.s, test, sure, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value, so: bool|
                #![trigger worth(w, *of, here, v), true_when(w, met, here, so)]
                worth(w, *of, here, v) && true_when(w, met, here, so) implies true_when(w, r, here, so && meaning::compares(nan, v)) by {
                assert(worth(w, read, here, v));
                assert(true_when(w, is_sure, here, meaning::compares(true, v)));
            }
        }
        r
    }

    /// A comparison that holds for two absent values too.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, x: Value, y: Value, so: bool|
                #![trigger worth(w, a, here, x), worth(w, b, here, y), true_when(w, test, here, so)]
                worth(w, a, here, x) && worth(w, b, here, y) && true_when(w, test, here, so)
                    ==> true_when(w, r, here, so || !there(x) && !there(y)),
    )]
    fn or_both_null(&self, test: Predicate, a: Term, b: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (met, left, right) = (test, a, b); }
        let a_absent = self.absent(a, at);
        let b_absent = self.absent(b, at);
        proof_decl! { let ghost (no_a, no_b) = (a_absent, b_absent); }
        let absent = both(self.s, a_absent, b_absent, at);
        proof_decl! { let ghost none = absent; }
        let parts = vec![test, absent];
        proof_decl! { let ghost ways = parts@; }
        let r = any(self.s, parts, at);
        proof! {
            assert forall|w: World, here: Scope, x: Value, y: Value, so: bool|
                #![trigger worth(w, left, here, x), worth(w, right, here, y), true_when(w, met, here, so)]
                worth(w, left, here, x) && worth(w, right, here, y) && true_when(w, met, here, so)
                implies true_when(w, r, here, so || !there(x) && !there(y)) by {
                let hold = seq![so, !there(x) && !there(y)];
                assert(true_when(w, no_a, here, !there(x)));
                assert(true_when(w, no_b, here, !there(y)));
                assert(true_when(w, none, here, !there(x) && !there(y)));
                assert(each_when(w, ways, here, hold));
                assert(hold[0] == so && hold[1] == (!there(x) && !there(y)));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (so || !there(x) && !there(y)));
            }
        }
        r
    }

    /// Whether a value is absent.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, !there(v)),
    )]
    fn absent(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested = of; }
        let is = present(self.s, of, at);
        proof_decl! { let ghost found = is; }
        let r = not(self.s, is, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, tested, here, v) implies true_when(w, r, here, !there(v)) by {
                assert(true_when(w, found, here, there(v)));
            }
        }
        r
    }

    /// A comparison of a subject. `value` is what an expression has that it is with.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) ==> true_when(
                    w, r, here,
                    meaning::meets(q, of.of(v), sign, *with, u, at),
                ),
    )]
    pub fn meets(
        &self,
        of: &Subject,
        sign: Sign,
        with: &Against,
        value: &Term,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost whole = *with; }
        let with = match with {
            Against::List(literals) => {
                let r = self.with_literals(of, sign, literals, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                        #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                        self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) implies true_when(
                            w, r, here, meaning::meets(q, of.of(v), sign, whole, u, at),
                        ) by {
                        assert(meaning::meets(q, of.of(v), sign, whole, u, at) == meaning::literal_meets(q, of.of(v), sign, literals_of(literals@), at));
                    }
                }
                return r;
            }
            Against::Part(with) => with,
        };
        match &with.says {
            Says::Star => match sign {
                Sign::Eq => {
                    let left = of.term.again();
                    proof_decl! { let ghost tested = left; }
                    let r = present(self.s, left, at);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                            #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                            self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) implies true_when(
                                w, r, here, meaning::meets(q, of.of(v), sign, whole, u, at),
                            ) by {
                            assert(worth(w, tested, here, v));
                        }
                    }
                    r
                }
                Sign::Ne => self.boxed_so("!= *", Why::Closed, at),
                _ => self.boxed_so("*", Why::Unsupported, at),
            },
            Says::Literal(Literal::Null) => match sign {
                Sign::Ne => {
                    let left = of.term.again();
                    proof_decl! { let ghost tested = left; }
                    let r = present(self.s, left, at);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                            #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                            self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) implies true_when(
                                w, r, here, meaning::meets(q, of.of(v), sign, whole, u, at),
                            ) by {
                            assert(worth(w, tested, here, v));
                        }
                    }
                    r
                }
                Sign::Eq => self.boxed_so("== null", Why::Closed, at),
                _ => self.boxed_so("null", Why::Unsupported, at),
            },
            Says::Literal(one) => {
                let alone = [(copied(one), with.at)];
                let r = self.with_literals(of, sign, &alone, at);
                proof! {
                    assert(literals_of(alone@) =~= seq![*one]);
                    assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                        #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                        self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) implies true_when(
                            w, r, here, meaning::meets(q, of.of(v), sign, whole, u, at),
                        ) by {
                        assert(meaning::meets(q, of.of(v), sign, whole, u, at) == meaning::literal_meets(q, of.of(v), sign, literals_of(alone@), at));
                    }
                }
                r
            }
            Says::Other(Form::Subquery) => self.boxed_so("subquery", Why::Unsupported, at),
            // Only `in` compares with what a subquery found.
            Says::Found(_) if !matches!(sign, Sign::In(_)) => {
                self.boxed_so("subquery", Why::Unsupported, at)
            }
            _ => {
                let kind = kind_of(with);
                let other_side = value.again();
                proof_decl! { let ghost compared = other_side; }
                let r = self.with_value(of, sign, kind, other_side, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                        #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                        self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) implies true_when(
                            w, r, here, meaning::meets(q, of.of(v), sign, whole, u, at),
                        ) by {
                        assert(worth(w, compared, here, u));
                        assert(meaning::meets(q, of.of(v), sign, whole, u, at) == meaning::value_meets(q, of.of(v), sign, meaning::kind_of(**with), u, at));
                    }
                }
                r
            }
        }
    }

    /// What SentinelOne finds with an operator that it does not read. `None` for one that
    /// it reads.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> match (r, meaning::refused(q, sign, at)) {
                (Some(is), Some(so)) => true_when(w, is, here, so),
                (None, None) => true,
                _ => false,
            },
    )]
    pub fn refused(&self, sign: Sign, at: ByteSpan) -> Option<Predicate> {
        Some(match sign {
            Sign::Legacy | Sign::NotIn => literal(self.s, false, at),
            Sign::EqAnycase => self.boxed_so("=:anycase", Why::Closed, at),
            Sign::Not => self.boxed_so("not", Why::Closed, at),
            Sign::Modified => self.boxed_so("modifier", Why::Unsupported, at),
            _ => return None,
        })
    }

    /// A search that names no field: `message` contains the text.
    #[verus_spec(r => ensures self.finds(r, |q: Asked| meaning::searched(q, word@)))]
    fn searched(&self, word: &str, at: ByteSpan) -> Predicate {
        let message = self.read("message", at);
        let op = Op::Contains(self.folding(false));
        let values = vec![self.text(word, at)];
        proof_decl! { let ghost (tested, asked, given) = (message, op, values@); }
        let test = Predicate::test(message, op, values, Truth::False);
        proof_decl! { let ghost made = test.formal(); }
        let r = put(self.s, test, at);
        proof! {
            Truth::False.lemma_reads();
            let so = |q: Asked| meaning::searched(q, word@);
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, so(q)) by {
                let read = |q: Asked| meaning::read(q, "message"@);
                let text = |q: Asked| Value::Str(word@);
                let (v, against) = (read(q), seq![text(q)]);
                assert(worth(w, tested, here, v));
                assert(worth(w, given[0], here, text(q)));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, so(q)) by {
                    assert(says(made, p));
                    lemma_usual_tests(made, tested, asked, given, p);
                    let t = p->Test_0;
                    lemma_tests_tell(w, p, tested, asked, given, here, v, against);
                    assert(taken(w.env, t.case) == meaning::case_of(q, false));
                }
            }
        }
        r
    }

    /// `$"…"`: `message` matches the text as written.
    #[verus_spec(r => ensures self.finds(r, |q: Asked| meaning::pattern_found(q, pattern@, at)))]
    pub fn pattern(&self, pattern: &str, at: ByteSpan) -> Predicate {
        if too_long(pattern) {
            return self.boxed_so("matches", Why::Closed, at);
        }
        let message = self.read("message", at);
        let op = self.op(Sign::Matches(false));
        let values = vec![self.text(pattern, at)];
        proof_decl! { let ghost (tested, asked, given) = (message, op, values@); }
        let test = Predicate::test(message, op, values, Truth::False);
        proof_decl! { let ghost made = test.formal(); }
        let r = put(self.s, test, at);
        proof! {
            Truth::False.lemma_reads();
            let so = |q: Asked| meaning::pattern_found(q, pattern@, at);
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, so(q)) by {
                let read = |q: Asked| meaning::read(q, "message"@);
                let text = |q: Asked| Value::Str(pattern@);
                let (v, against) = (read(q), seq![text(q)]);
                assert(worth(w, tested, here, v));
                assert(worth(w, given[0], here, text(q)));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, so(q)) by {
                    assert(says(made, p));
                    lemma_usual_tests(made, tested, asked, given, p);
                    let t = p->Test_0;
                    lemma_tests_tell(w, p, tested, asked, given, here, v, against);
                    assert(taken(w.env, t.case) == meaning::case_of(q, false));
                }
            }
        }
        r
    }

    /// A field, a column or a literal that stands alone in a filter.
    #[verus_spec(r => ensures self.finds(r, |q: Asked| meaning::word_found(q, *of)))]
    pub fn word(&self, of: &Part) -> Predicate {
        let written = super::place::source(self.query, of.at);
        match &of.says {
            Says::Field(word) | Says::Column(word, _) | Says::Literal(Literal::Text(word)) => {
                self.searched(word, of.at)
            }
            Says::Literal(Literal::Number(_)) => self.searched(written, of.at),
            _ => self.boxed_so(written, Why::Closed, of.at),
        }
    }
}

/// The same literal.
#[verus_spec(r => ensures r == *of)]
fn copied(of: &Literal) -> Literal {
    match of {
        Literal::Text(text) => Literal::Text(text.clone()),
        Literal::Number(digits) => Literal::Number(digits.clone()),
        Literal::Bool(is) => Literal::Bool(*is),
        Literal::Null => Literal::Null,
    }
}

verus! {

// ---- Times
/// The function that makes a time of a number of nanoseconds.
spec fn cast_time() -> means::Function {
    means::Function::Cast {
        to: Type::Time,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: Some(1),
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// `1ns` is one nanosecond.
proof fn lemma_one_ns()
    ensures
        opentide_semantics::text::read_duration("1ns"@) == Some(1int),
{
    lemma_length(1);
    reveal_strlit("1ns");
    reveal_strlit("d");
    reveal_strlit("h");
    reveal_strlit("m");
    reveal_strlit("s");
    reveal_strlit("ms");
    reveal_strlit("us");
    reveal_strlit("ns");
    let units = opentide_semantics::text::units();
    let parts = |i: nat| opentide_semantics::text::in_units(1, i);
    assert(opentide_semantics::text::int_text(1) =~= "1"@) by {
        reveal_strlit("1");
        reveal_with_fuel(opentide_semantics::text::decimal, 2);
    }
    assert(parts(6) =~= "1ns"@) by {
        reveal_strlit("1");
        assert(units[6] == ("ns"@, 1int));
        assert(1int / 1 == 1 && 1int % 1 == 0);
        assert(opentide_semantics::text::in_units(0, 7) =~= Seq::empty());
    }
    assert(parts(5) == parts(6)) by {
        assert(units[5] == ("us"@, 1_000int));
        assert(1int / 1_000 == 0 && 1int % 1_000 == 1);
    }
    assert(parts(4) == parts(5)) by {
        assert(units[4] == ("ms"@, 1_000_000int));
        assert(1int / 1_000_000 == 0 && 1int % 1_000_000 == 1);
    }
    assert(parts(3) == parts(4)) by {
        assert(units[3] == ("s"@, 1_000_000_000int));
        assert(1int / 1_000_000_000 == 0 && 1int % 1_000_000_000 == 1);
    }
    assert(parts(2) == parts(3)) by {
        assert(units[2] == ("m"@, 60_000_000_000int));
        assert(1int / 60_000_000_000 == 0 && 1int % 60_000_000_000 == 1);
    }
    assert(parts(1) == parts(2)) by {
        assert(units[1] == ("h"@, 3_600_000_000_000int));
        assert(1int / 3_600_000_000_000 == 0 && 1int % 3_600_000_000_000 == 1);
    }
    assert(parts(0) == parts(1)) by {
        assert(units[0] == ("d"@, 86_400_000_000_000int));
        assert(1int / 86_400_000_000_000 == 0 && 1int % 86_400_000_000_000 == 1);
    }
    assert(opentide_semantics::text::duration_text(1) == parts(0));
}

/// A call of `cast` to `time` in units of `1ns` is read as that function.
proof fn lemma_cast_time(j: formal::Json, args: formal::Json, x: means::Term)
    requires
        calls(j, "cast"@, args),
        opentide_semantics::canonical::get(j, "to"@) == Some(formal::Json::Str("time"@)),
        opentide_semantics::canonical::get(j, "unit"@) == Some(formal::Json::Str("1ns"@)),
        opentide_semantics::canonical::get(j, "on_fail"@) is None,
        opentide_semantics::canonical::get(j, "fraction"@) is None,
        says_term(j, x),
    ensures
        x matches means::Term::Call(f, xs, false) && f == cast_time() && crate::made::terms_say(
            args,
            xs,
        ),
{
    let deep = lemma_called(j, "cast"@, args, x);
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    reveal(form::function_form);
    reveal(form::cast_form);
    reveal(form::a_duration);
    lemma_one_ns();
    let to = formal::Json::Str("time"@);
    assert(Type::Time.word() == opentide_semantics::json::value_of(to));
    assert forall|k: Type| #[trigger] k.word() == opentide_semantics::json::value_of(to) implies k
        == Type::Time by {}
    assert(form::word_of::<Type>(to) == Some(Type::Time));
}

/// The call gives the time, whatever a function over a list would give.
proof fn lemma_moment_call(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, cast_time(), seq![v], false, inner) == Ok::<Value, opentide_semantics::env::Stop>(
            meaning::moment(e, v),
        ),
        !(meaning::moment(e, v) is List),
{
    reveal(call);
    reveal(function);
    let none = |i: int, v: Value| Fate::<Value>::Ok(Value::Missing);
    let args = seq![v].map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert(call(e, cast_time(), seq![v], false, inner) == call(
        e,
        cast_time(),
        seq![v],
        false,
        none,
    ));
}

// ---- What literals stand for
/// The literals of a list, without where they are.
spec fn literals_of(of: Seq<(Literal, ByteSpan)>) -> Seq<Literal> {
    of.map_values(|x: (Literal, ByteSpan)| x.0)
}

/// Whether no value is a list.
spec fn flat(of: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> !(#[trigger] of[i] is List)
}

/// Whether some terms are others with these values after them.
spec fn added(
    w: World,
    before: Seq<Term>,
    after: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
) -> bool {
    &&& after.len() == before.len() + values.len()
    &&& forall|i: int| 0 <= i < before.len() ==> #[trigger] after[i] == before[i]
    &&& forall|i: int|
        before.len() <= i < after.len() ==> worth(
            w,
            #[trigger] after[i],
            at,
            values[i - before.len()],
        )
}

/// Terms added to terms that have values have them all.
proof fn lemma_added(
    w: World,
    before: Seq<Term>,
    after: Seq<Term>,
    at: Scope,
    had: Seq<Value>,
    more: Seq<Value>,
)
    requires
        all_worth(w, before, at, had),
        added(w, before, after, at, more),
    ensures
        all_worth(w, after, at, had + more),
{
    assert forall|i: int| 0 <= i < after.len() implies worth(
        w,
        #[trigger] after[i],
        at,
        (had + more)[i],
    ) by {
        if i < before.len() {
            assert(after[i] == before[i]);
            assert(worth(w, before[i], at, had[i]));
        }
    }
}

/// What literals stand for does not hang on the value of the subject.
proof fn lemma_stand_for_alike(
    e: Env,
    s: meaning::Subject,
    t: meaning::Subject,
    sign: Sign,
    of: Seq<Literal>,
    digits: bool,
)
    requires
        s.kind == t.kind,
        s.own == t.own,
    ensures
        meaning::stand_for(e, s, sign, of, digits) == meaning::stand_for(e, t, sign, of, digits),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_stand_for_alike(e, s, t, sign, of.drop_last(), digits);
    }
}

/// No literal stands for a list.
proof fn lemma_stand_for_flat(
    e: Env,
    s: meaning::Subject,
    sign: Sign,
    of: Seq<Literal>,
    digits: bool,
)
    ensures
        flat(meaning::stand_for(e, s, sign, of, digits)),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_stand_for_flat(e, s, sign, of.drop_last(), digits);
        let one = of.last();
        let these = meaning::stands_for(e, s, sign, one, digits);
        assert(flat(these)) by {
            match one {
                Literal::Text(text) => {
                    if let Some(n) = meaning::written_number(text@) {
                        lemma_moment_call(
                            e,
                            n,
                            |i: int, v: Value| Fate::<Value>::Ok(Value::Missing),
                        );
                        lemma_number(text@);
                    }
                },
                Literal::Number(digits) => {
                    if let Some(n) = meaning::written_number(digits@) {
                        lemma_moment_call(
                            e,
                            n,
                            |i: int, v: Value| Fate::<Value>::Ok(Value::Missing),
                        );
                        lemma_number(digits@);
                    }
                },
                _ => {},
            }
        }
    }
}

/// What digits write is no list.
proof fn lemma_number(digits: Text)
    ensures
        meaning::written_number(digits) matches Some(n) ==> !(n is List),
{
}

/// Where no literal asks whether it equals its digits, both answers are one.
proof fn lemma_no_digits(e: Env, s: meaning::Subject, sign: Sign, of: Seq<Literal>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !meaning::asks_digits(s, sign, #[trigger] of[i]),
    ensures
        meaning::stand_for(e, s, sign, of, true) == meaning::stand_for(e, s, sign, of, false),
    decreases of.len(),
{
    if of.len() > 0 {
        assert forall|i: int| 0 <= i < of.drop_last().len() implies !meaning::asks_digits(
            s,
            sign,
            #[trigger] of.drop_last()[i],
        ) by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_no_digits(e, s, sign, of.drop_last());
        assert(!meaning::asks_digits(s, sign, of[of.len() - 1]));
    }
}

// ---- Tests
/// A test as it is written with `missing` false and nothing more, read as the usual one.
proof fn lemma_usual_tests(
    j: formal::Json,
    of: Term,
    op: Op,
    values: Seq<Term>,
    p: means::Predicate,
)
    requires
        crate::made::compares(j, of.formal(), op, each(values), Truth::False.formal()),
        says(j, p),
    ensures
        tests(p, of, op, values),
        p matches means::Predicate::Test(t) && op_says(op, t.op) && case_says(op, t.case),
{
    Truth::False.lemma_reads();
    lemma_usual(j, of.formal(), op, each(values), Truth::False.formal(), p);
    let t = p->Test_0;
    assert forall|i: int| 0 <= i < values.len() implies says_term(
        (#[trigger] values[i]).formal(),
        t.values[i],
    ) by {
        assert(each(values)->List_0[i] == values[i].formal());
    }
}

/// The test that a negated one negates.
spec fn positive(t: means::Test) -> means::Test {
    means::Test {
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
        ..t
    }
}

/// A test written negated, with `missing` true, is the usual one negated.
proof fn lemma_negated(
    first: formal::Json,
    j: formal::Json,
    of: Term,
    op: Op,
    values: Seq<Term>,
    p: means::Predicate,
)
    requires
        crate::made::compares(first, of.formal(), op, each(values), Truth::True.formal()),
        crate::made::put_in(first, "negated"@, formal::Json::Bool(true), j),
        says(j, p),
    ensures
        p matches means::Predicate::Test(t) && op_says(op, t.op) && case_says(op, t.case)
            && t.negated == means::Choice::Set(true) && t.missing == means::Choice::Set(Truth::True)
            && t.both_missing == means::Choice::Set(Truth::True) && tests(
            means::Predicate::Test(positive(t)),
            of,
            op,
            values,
        ),
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    Truth::True.lemma_reads();
    let missing = Truth::True.formal();
    lemma_plain_options(first, of.formal(), op, each(values), missing);
    assert forall|k: Seq<char>|
        !crate::made::put_later(k) implies #[trigger] opentide_semantics::canonical::get(j, k)
        == opentide_semantics::canonical::get(first, k) by {}
    lemma_test(first, j, of.formal(), op, each(values), missing, p);
    let yes = formal::Json::Bool(true);
    assert(true.word() == opentide_semantics::json::value_of(yes));
    assert forall|b: bool| #[trigger]
        b.word() == opentide_semantics::json::value_of(yes) implies b by {}
    assert(form::word_of::<bool>(yes) == Some(true));
    assert(form::option::<bool>(yes) == Some(means::Choice::Set(true)));
    let t = p->Test_0;
    assert forall|i: int| 0 <= i < values.len() implies says_term(
        (#[trigger] values[i]).formal(),
        t.values[i],
    ) by {
        assert(each(values)->List_0[i] == values[i].formal());
    }
}

/// The negated test is true just where the usual one is not.
proof fn lemma_negated_tells(w: World, p: means::Test, n: means::Test, at: Scope, holds: bool)
    requires
        p == positive(n),
        n.negated == means::Choice::Set(true),
        n.missing == means::Choice::Set(Truth::True),
        n.both_missing == means::Choice::Set(Truth::True),
        tells(w, means::Predicate::Test(p), at, holds),
    ensures
        tells(w, means::Predicate::Test(n), at, !holds),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::pred(w, means::Predicate::Test(n), here) matches Ok(t) && (
    t is True <==> !holds)) by {
        opentide_semantics::spelled::lemma_pred(w, means::Predicate::Test(p), here);
        opentide_semantics::spelled::lemma_pred(w, means::Predicate::Test(n), here);
        assert forall|tested: Value, values: Seq<Value>|
            (#[trigger] test(w.env, w.module.tokenizers, n, tested, values) is True) == !(test(
                w.env,
                w.module.tokenizers,
                p,
                tested,
                values,
            ) is True) by {
            lemma_negation(w.env, w.module.tokenizers, p, n, tested, values);
        }
    }
}

/// The same of the test's own value.
proof fn lemma_negation(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    n: means::Test,
    tested: Value,
    values: Seq<Value>,
)
    requires
        p == positive(n),
        n.negated == means::Choice::Set(true),
        n.missing == means::Choice::Set(Truth::True),
        n.both_missing == means::Choice::Set(Truth::True),
    ensures
        (test(e, own, n, tested, values) is True) == !(test(e, own, p, tested, values) is True),
{
    reveal(test);
    let against = opentide_semantics::test::compared_with(values, taken(e, p.elements));
    let of = |t: means::Test|
        |a: Value|
            {
                let each = against.map_values(|v: Value| compare(e, own, t, a, v));
                if taken(e, t.matches) is Any {
                    some_true(each)
                } else {
                    opentide_semantics::truth::all(each)
                }
            };
    assert forall|a: Value| #[trigger] of(n)(a) == of(p)(a) by {
        assert(against.map_values(|v: Value| compare(e, own, n, a, v)) =~= against.map_values(
            |v: Value| compare(e, own, p, a, v),
        ));
    }
    assert(of(n) =~= of(p));
}

// ---- A value that may have several
/// The two sides of a comparison with an expression: two times as they are.
spec fn sides(e: Env, of: Option<Kind>, v: Value, kind: Option<Kind>, u: Value) -> (Value, Value) {
    if of == Some(Kind::Time) && kind == Some(Kind::Time) {
        (v, u)
    } else {
        (meaning::computed(e, of, v), meaning::computed(e, kind, u))
    }
}

/// Whether one of the values of the second side is met by the first, which is not `NaN`.
spec fn met_by(q: Asked, nan: bool, sign: Sign, of: (Value, Value)) -> bool {
    meaning::meets_one(
        q,
        meaning::op_of(sign),
        meaning::sign_case(q, sign),
        of.0,
        listed(one(of.1)),
    ) && meaning::compares(nan, of.0)
}

/// Whether two sides are equal: one of the values is met, or both are absent.
spec fn equals(q: Asked, nan: bool, sign: Sign, of: (Value, Value)) -> bool {
    met_by(q, nan, sign, of) || !there(of.0) && !there(of.1)
}

/// What one value says beside the values of another.
spec fn beside(e: Env, own: Map<Text, Text>, p: means::Test, a: Value, of: Seq<Value>) -> Truth {
    some_true(of.map_values(|v: Value| compare(e, own, p, a, v)))
}

/// It is true when the value meets one of them.
proof fn lemma_beside(w: World, p: means::Test, a: Value, of: Seq<Value>)
    ensures
        beside(w.env, w.module.tokenizers, p, a, of) is True == exists|j: int|
            0 <= j < of.len() && #[trigger] meets(w, p, a, of[j]),
{
    let each = of.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, a, v));
    reveal(some_true);
    if each.contains(Truth::True) {
        let j = choose|j: int| 0 <= j < each.len() && each[j] == Truth::True;
        assert(meets(w, p, a, of[j]));
    }
    if exists|j: int| 0 <= j < of.len() && #[trigger] meets(w, p, a, of[j]) {
        let j = choose|j: int| 0 <= j < of.len() && #[trigger] meets(w, p, a, of[j]);
        assert(each[j] == Truth::True);
        assert(each.contains(each[j]));
    }
}

/// A list of one compares as its value, and an empty list meets nothing.
proof fn lemma_compared_as_one(e: Env, own: Map<Text, Text>, p: means::Test, a: Value, b: Value)
    ensures
        compare(e, own, p, a, one(b)) == compare(e, own, p, a, b),
        one(b) matches Value::List(items) && items.len() == 0 ==> !(compare(
            e,
            own,
            p,
            a,
            one(b),
        ) is True),
{
    opentide_semantics::value::lemma_one_is_settled(b);
    reveal(compare);
    if let Value::List(items) = one(b) {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
        }
    }
}

/// What a value stands for in a test is met just where one of its elements is.
pub(super) proof fn lemma_meets_elements(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    a: Value,
    b: Value,
)
    ensures
        (exists|j: int|
            0 <= j < compared_with(seq![b], Elements::Any).len() && #[trigger] compare(
                e,
                own,
                p,
                a,
                compared_with(seq![b], Elements::Any)[j],
            ) is True) == (exists|j: int|
            0 <= j < listed(one(b)).len() && #[trigger] compare(
                e,
                own,
                p,
                a,
                listed(one(b))[j],
            ) is True),
{
    hide(compare);
    let against = compared_with(seq![b], Elements::Any);
    let of = listed(one(b));
    lemma_compared_alone(b);
    if of.len() == 0 {
        assert(against =~= seq![one(b)]);
        lemma_compared_as_one(e, own, p, a, b);
    } else {
        assert(against.len() == of.len());
        assert forall|j: int| 0 <= j < of.len() implies compare(e, own, p, a, #[trigger] against[j])
            == compare(e, own, p, a, of[j]) by {
            lemma_compared_as_one(e, own, p, a, of[j]);
        }
        if exists|j: int| 0 <= j < of.len() && #[trigger] compare(e, own, p, a, of[j]) is True {
            let j = choose|j: int|
                0 <= j < of.len() && #[trigger] compare(e, own, p, a, of[j]) is True;
            assert(compare(e, own, p, a, against[j]) is True);
        }
    }
}

/// The usual test against one value, which may be a list, is true when one value of the
/// one side meets one of the other.
proof fn lemma_one_value(w: World, p: means::Test, a: Value, b: Value)
    requires
        crate::told::usual(p),
    ensures
        (test(w.env, w.module.tokenizers, p, a, seq![b]) is True) == (exists|i: int, j: int|
            0 <= i < listed(one(a)).len() && 0 <= j < listed(one(b)).len() && #[trigger] meets(
                w,
                p,
                listed(one(a))[i],
                listed(one(b))[j],
            )),
{
    hide(compare);
    reveal(test);
    reveal(some_true);
    let (e, own) = (w.env, w.module.tokenizers);
    let t = one(a);
    let values = seq![b];
    let against = compared_with(values, Elements::Any);
    let of = listed(one(b));
    let said = |x: Value| beside(e, own, p, x, against);
    let holds = |x: Value| exists|j: int| 0 <= j < of.len() && #[trigger] meets(w, p, x, of[j]);
    assert forall|x: Value| (#[trigger] said(x)) is True == holds(x) by {
        lemma_beside(w, p, x, against);
        lemma_meets_elements(e, own, p, x, b);
        if said(x) is True {
            let j = choose|j: int| 0 <= j < against.len() && #[trigger] meets(w, p, x, against[j]);
            assert(compare(e, own, p, x, against[j]) is True);
            let k = choose|k: int|
                0 <= k < of.len() && #[trigger] compare(e, own, p, x, of[k]) is True;
            assert(meets(w, p, x, of[k]));
        }
        if holds(x) {
            let j = choose|j: int| 0 <= j < of.len() && #[trigger] meets(w, p, x, of[j]);
            assert(compare(e, own, p, x, of[j]) is True);
            let k = choose|k: int|
                0 <= k < against.len() && #[trigger] compare(e, own, p, x, against[k]) is True;
            assert(meets(w, p, x, against[k]));
        }
    }
    assert(!holds(Value::Missing)) by {
        reveal(compare);
    }
    let matching = |x: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, p, x, v));
            if taken(e, p.matches) is Any {
                some_true(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert(matching =~= said);
    let found = exists|i: int, j: int|
        0 <= i < listed(t).len() && 0 <= j < of.len() && #[trigger] meets(
            w,
            p,
            listed(t)[i],
            of[j],
        );
    assert(found == exists|i: int| 0 <= i < listed(t).len() && holds(#[trigger] listed(t)[i])) by {
        if found {
            let (i, j) = choose|i: int, j: int|
                0 <= i < listed(t).len() && 0 <= j < of.len() && #[trigger] meets(
                    w,
                    p,
                    listed(t)[i],
                    of[j],
                );
            assert(holds(listed(t)[i]));
        }
        if exists|i: int| 0 <= i < listed(t).len() && holds(#[trigger] listed(t)[i]) {
            let i = choose|i: int| 0 <= i < listed(t).len() && holds(#[trigger] listed(t)[i]);
            let j = choose|j: int| 0 <= j < of.len() && #[trigger] meets(w, p, listed(t)[i], of[j]);
            assert(meets(w, p, listed(t)[i], of[j]));
        }
    }
    if let Value::List(items) = t {
        let out = items.map_values(said);
        if items.len() > 0 {
            if out.contains(Truth::True) {
                let i = choose|i: int| 0 <= i < out.len() && out[i] == Truth::True;
                assert(said(items[i]) is True);
                assert(holds(listed(t)[i]));
            }
            if exists|i: int| 0 <= i < listed(t).len() && holds(#[trigger] listed(t)[i]) {
                let i = choose|i: int| 0 <= i < listed(t).len() && holds(#[trigger] listed(t)[i]);
                assert(said(items[i]) is True);
                assert(out[i] == Truth::True);
                assert(out.contains(out[i]));
            }
        }
    } else {
        assert(listed(t) =~= seq![t]);
        assert(said(t) is True == holds(t));
        assert(holds(t) == exists|i: int|
            0 <= i < listed(t).len() && holds(#[trigger] listed(t)[i])) by {
            assert(listed(t)[0] == t);
        }
    }
}

/// A test compares two values as the plain one of its operator and case does.
proof fn lemma_plainly_compared(w: World, t: means::Test, x: Value, y: Value)
    requires
        t.convert is None,
    ensures
        compare(w.env, w.module.tokenizers, crate::told::plain(t.op, taken(w.env, t.case)), x, y)
            == compare(w.env, w.module.tokenizers, t, x, y),
{
}

/// Such a test of one value against another, which may be a list.
proof fn lemma_one_value_tells(
    w: World,
    p: means::Predicate,
    of: Term,
    op: Op,
    given: Seq<Term>,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        tests(p, of, op, given),
        given.len() == 1,
        worth(w, of, at, a),
        worth(w, given[0], at, b),
    ensures
        p matches means::Predicate::Test(t) && tells(
            w,
            p,
            at,
            crate::told::one_meets(
                w.env,
                w.module.tokenizers,
                t.op,
                taken(w.env, t.case),
                a,
                listed(one(b)),
            ),
        ),
{
    hide(compare);
    reveal(tells);
    reveal(crate::told::gives);
    let t = p->Test_0;
    assert(crate::told::gives(w, t.test, at, a));
    assert(crate::told::gives(w, t.values[0], at, b));
    let same = crate::told::plain(t.op, taken(w.env, t.case));
    let of_b = listed(one(b));
    let all = listed(one(a));
    let found = crate::told::one_meets(
        w.env,
        w.module.tokenizers,
        t.op,
        taken(w.env, t.case),
        a,
        of_b,
    );
    assert forall|x: Value, y: Value| #[trigger]
        compare(w.env, w.module.tokenizers, same, x, y) == compare(
            w.env,
            w.module.tokenizers,
            t,
            x,
            y,
        ) by {
        lemma_plainly_compared(w, t, x, y);
    }
    assert((test(w.env, w.module.tokenizers, t, a, seq![b]) is True) == found) by {
        lemma_one_value(w, t, a, b);
        if exists|i: int, j: int|
            0 <= i < all.len() && 0 <= j < of_b.len() && #[trigger] meets(w, t, all[i], of_b[j]) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < of_b.len() && #[trigger] meets(
                    w,
                    t,
                    all[i],
                    of_b[j],
                );
            assert(compare(w.env, w.module.tokenizers, same, all[i], of_b[j]) is True);
        }
        if found {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < of_b.len() && #[trigger] compare(
                    w.env,
                    w.module.tokenizers,
                    same,
                    all[i],
                    of_b[j],
                ) is True;
            assert(meets(w, t, all[i], of_b[j]));
        }
    }
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::pred(w, p, here) matches Ok(u) && (u is True <==> found)) by {
        opentide_semantics::spelled::lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = opentide_semantics::spelled::nth_term(w, t.values, here.part(1));
        crate::told::lemma_each(1, f);
        assert(alike(here.part(1).part(0), at));
        assert(f(0) is Ok);
        if let Ok(values) = opentide_semantics::env::each(1, f) {
            assert(f(0) == Ok::<Value, opentide_semantics::env::Stop>(values[0]));
            assert(values =~= seq![b]);
        }
    }
}

} // verus!

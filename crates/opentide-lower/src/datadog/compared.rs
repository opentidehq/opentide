//! A test of texts, as every search and every value of a field asks it.
//!
//! What is proved: such a test is true exactly when one of the values it reads
//! is a text that one of its patterns takes, in the letter case that holds.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, glob, has_word, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word as _;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, matches, open_name, other, some_text};
use super::place::{Lower, unknown};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, open_json, says, says_term};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, beside, comes_to, decided, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_compared, lemma_text_worth, tells, true_when, worth};
use crate::words::{As, Case, Dialect, Span, Truth, Wildcards, WordPart};

/// How the letter case of a test is.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Letters {
    /// This.
    Known(Case),
    /// One of two, under the name of what is open.
    Either(&'static str, Case, Case),
}

/// What a test asks of a text.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Asking {
    /// To be the same.
    Same,
    /// To match a pattern of `*` and `?`.
    Glob,
    /// To match a regular expression: whole, or somewhere.
    Regex(bool),
    /// To hold its words.
    Words(WordPart),
}

verus! {

impl Letters {
    /// The case it is.
    pub open spec fn case(self, q: Asked) -> Case {
        match self {
            Self::Known(case) => case,
            Self::Either(name, one, two) => if other(q, name@) {
                two
            } else {
                one
            },
        }
    }

    /// Whether an option is read as that case.
    spec fn read_from(self, j: formal::Json) -> bool {
        form::option::<Case>(j) matches Some(c) ==> forall|q: Asked| #[trigger]
            taken(q.env, c) == self.case(q)
    }
}

impl Asking {
    /// Whether a text has what it asks for.
    pub open spec fn takes(self, q: Asked, case: Case, s: Text, v: Text) -> bool {
        match self {
            Self::Same => fold(case, s) == fold(case, v),
            Self::Glob => glob(fold(case, s), pieces(v, Wildcards::StarMark, case)),
            Self::Regex(whole) => matches(v, case, whole, s),
            Self::Words(part) => has_word(q.own, "uax29"@, part, fold(case, s), fold(case, v)),
        }
    }
}

/// Whether a text has what one of some patterns asks for.
pub open spec fn one_takes(
    q: Asked,
    asks: Asking,
    case: Case,
    values: Seq<String>,
    s: Text,
) -> bool {
    exists|j: int| 0 <= j < values.len() && asks.takes(q, case, s, (#[trigger] values[j])@)
}

/// An option that is one of two is read as that.
proof fn lemma_either_case(why: crate::form::Unknown, a: Case, b: Case, c: means::Choice<Case>)
    requires
        form::option::<Case>(open_json(why, formal::Json::List(seq![a.formal(), b.formal()])))
            == Some(c),
    ensures
        forall|e: Env| #[trigger]
            taken(e, c) == if (e.opened)(why.name()).nth == 1 {
                b
            } else {
                a
            },
{
    reveal_strlit("open");
    reveal_strlit("id");
    reveal_strlit("reason");
    a.lemma_reads();
    b.lemma_reads();
    let j = open_json(why, formal::Json::List(seq![a.formal(), b.formal()]));
    let all = j->Object_0;
    crate::made::lemma_absent(all);
    crate::made::lemma_there(all, 0);
    crate::made::lemma_there(all, 1);
    assert(has_key(j, "open"@));
    assert(form::word_of::<Case>(a.formal()) == Some(a));
    assert(form::word_of::<Case>(b.formal()) == Some(b));
}

/// A comparison of a text with one is what is asked.
proof fn lemma_decided(q: Asked, asks: Asking, op: means::Op, case: Case, a: Value, v: Text)
    requires
        read_as(asks, op),
    ensures
        decided(q.env, q.own, op, case, Some(As::Str), a, Value::Str(v), true) == (as_text(
            a,
        ) matches Some(s) && asks.takes(q, case, s, v)),
{
    hide(opentide_semantics::test::in_network);
    hide(opentide_semantics::test::as_number);
    hide(opentide_semantics::number::number);
    hide(opentide_semantics::number::cast);
    hide(opentide_semantics::value::keys);
    hide(as_text);
    hide(fold);
    reveal(opentide_semantics::test::on_texts);
    let p = asking(op, case, Some(As::Str));
    lemma_one_text(a);
    lemma_text_of(v);
    assert(taken(q.env, p.case) == case);
    let b = Value::Str(v);
    match as_text(a) {
        None => {
            assert(compare(q.env, q.own, p, a, b) is Unknown);
        },
        Some(s) => {
            let to = opentide_semantics::test::conversion(op, Some(As::Str));
            assert(opentide_semantics::test::converted(to, one(a), one(b)) == Some(
                (Value::Str(s), b),
            ));
            assert(asks is Same ==> compare(q.env, q.own, p, a, b)
                == opentide_semantics::test::said(fold(case, s) == fold(case, v)));
        },
    }
}

/// A text is its own.
proof fn lemma_text_of(v: Text)
    ensures
        as_text(Value::Str(v)) == Some(v),
{
}

/// What has a text is a value, and is no list.
proof fn lemma_one_text(a: Value)
    ensures
        as_text(one(a)) == as_text(a),
        as_text(a) is Some ==> !(one(a) is Missing) && !(one(a) is List),
{
    opentide_semantics::value::lemma_one_is_settled(a);
}

/// Whether an operator is read so.
spec fn read_as(asks: Asking, op: means::Op) -> bool {
    match asks {
        Asking::Same => op is Eq,
        Asking::Glob => op == means::Op::Glob(means::Choice::Set(Wildcards::StarMark)),
        Asking::Regex(whole) => op == means::Op::Regex(
            means::Choice::Set(Dialect::Re2),
            "s"@,
            means::Choice::Set(
                if whole {
                    Span::Whole
                } else {
                    Span::Part
                },
            ),
        ),
        Asking::Words(part) => op == means::Op::Word(
            means::Choice::Set("uax29"@),
            means::Choice::Set(part),
        ),
    }
}

/// How such a test is put together.
spec fn usual() -> How {
    How { all: false, every: None, converted: Some(As::Str), negated: false, missing: Truth::False }
}

/// Whether it passes is what is asked of one of the texts.
proof fn lemma_passes_texts(
    q: Asked,
    asks: Asking,
    op: means::Op,
    case: Case,
    v: Value,
    values: Seq<String>,
    given: Seq<Value>,
)
    requires
        read_as(asks, op),
        given == values.map_values(|one: String| Value::Str(one@)),
    ensures
        passes(q.env, q.own, op, case, usual(), v, given) == some_text(
            v,
            |s: Text| one_takes(q, asks, case, values, s),
        ),
{
    lemma_compared(given);
    let of = listed(one(v));
    let is = |s: Text| one_takes(q, asks, case, values, s);
    assert forall|i: int| 0 <= i < of.len() implies beside(
        q.env,
        q.own,
        op,
        case,
        Some(As::Str),
        #[trigger] of[i],
        given,
        true,
        false,
    ) == (as_text(of[i]) matches Some(s) && is(s)) by {
        assert forall|j: int| 0 <= j < values.len() implies #[trigger] decided(
            q.env,
            q.own,
            op,
            case,
            Some(As::Str),
            of[i],
            given[j],
            true,
        ) == (as_text(of[i]) matches Some(s) && asks.takes(q, case, s, values[j]@)) by {
            lemma_decided(q, asks, op, case, of[i], values[j]@);
        }
        if as_text(of[i]) is Some && is(as_text(of[i])->0) {
            let s = as_text(of[i])->0;
            let j = choose|j: int|
                0 <= j < values.len() && asks.takes(q, case, s, (#[trigger] values[j])@);
            assert(decided(q.env, q.own, op, case, Some(As::Str), of[i], given[j], true));
        }
    }
    if one(v) is Missing {
        assert(of[0] is Missing);
        assert(as_text(of[0]) is None);
    }
    if some_text(v, is) {
        let i = choose|i: int|
            0 <= i < of.len() && (as_text(#[trigger] of[i]) matches Some(s) && is(s));
        assert(beside(q.env, q.own, op, case, Some(As::Str), of[i], given, true, false));
    }
}

} // verus!
#[verus_verify]
impl Letters {
    /// It as an option of a test.
    #[verus_spec(r =>
        ensures
            self.read_from(r.formal()),
    )]
    fn option(self) -> Choice<Case> {
        match self {
            Self::Known(case) => {
                let r = Choice::of(case);
                proof! {
                    case.lemma_reads();
                    assert(form::option::<Case>(r.formal()) == Some(means::Choice::Set(case)));
                }
                r
            }
            Self::Either(name, one, two) => {
                let why = unknown(name);
                let r = Choice::open(&why, one, two);
                proof! {
                    if let Some(c) = form::option::<Case>(r.formal()) {
                        lemma_either_case(why, one, two, c);
                    }
                }
                r
            }
        }
    }
}

#[verus_verify]
impl Asking {
    /// The operator that asks it.
    #[verus_spec(r =>
        ensures
            forall|o: means::Op| #[trigger] op_says(r, o) ==> read_as(self, o),
            forall|c: means::Choice<Case>| #[trigger] case_says(r, c) ==> forall|q: Asked| #[trigger] taken(q.env, c) == case.case(q),
    )]
    fn op(self, case: Letters) -> Op {
        let case = case.option();
        proof! {
            Wildcards::StarMark.lemma_reads();
            Dialect::Re2.lemma_reads();
            Span::Whole.lemma_reads();
            Span::Part.lemma_reads();
            if let Asking::Words(part) = self {
                part.lemma_reads();
            }
        }
        match self {
            Self::Same => Op::Eq(Some(case)),
            Self::Glob => Op::Glob(case, Wildcards::StarMark),
            Self::Regex(whole) => Op::Regex(
                case,
                Dialect::Re2,
                "s",
                if whole { Span::Whole } else { Span::Part },
            ),
            Self::Words(part) => Op::Word(case, Choice::of("uax29"), part),
        }
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Some texts as terms, each at its place of `places`, or `at` without one.
    #[verus_spec(r =>
        ensures
            r.len() == values.len(),
            forall|w: World, s: Scope, i: int| #![trigger worth(w, r[i], s, Value::Str(values[i]@))]
                0 <= i < values.len() ==> worth(w, r[i], s, Value::Str(values[i]@)),
    )]
    pub fn texts(&self, values: &[String], places: &[ByteSpan], at: ByteSpan) -> Vec<Term> {
        let mut out: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values.len(),
                out.len() == i,
                forall|w: World, s: Scope, k: int| #![trigger worth(w, out[k], s, Value::Str(values[k]@))]
                    0 <= k < i ==> worth(w, out[k], s, Value::Str(values[k]@)),
            decreases values.len() - i
        ))]
        while i < values.len() {
            let place = if i < places.len() { places[i] } else { at };
            let one = self.term_at(Term::text(&values[i]), place);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, one, s, Value::Str(values[i as int]@)) by {
                    lemma_text_worth(w, one, s, values[i as int]@);
                }
            }
            proof_decl! { let ghost (before, new) = (out@, one); }
            out.push(one);
            proof! {
                assert forall|w: World, s: Scope, k: int| #![trigger worth(w, out[k], s, Value::Str(values[k]@))]
                    0 <= k < i + 1 implies worth(w, out[k], s, Value::Str(values[k]@)) by {
                    if k < i {
                        assert(out@[k] == before[k]);
                        assert(worth(w, before[k], s, Value::Str(values[k]@)));
                    } else {
                        assert(out@[k] == new);
                    }
                }
            }
            i += 1;
        }
        out
    }

    /// Whether what a term reads has what one of some patterns asks for.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v)]
                self.fits(q, w, s) && worth(w, of, s, v) ==> true_when(w, r, s, some_text(v, |t: Text| one_takes(q, asks, case.case(q), values@, t))),
    )]
    pub fn takes(
        &self,
        of: Term,
        asks: Asking,
        case: Letters,
        values: &[String],
        at: ByteSpan,
    ) -> Predicate {
        let terms = self.texts(values, &[], at);
        let op = asks.op(case);
        let how = How {
            all: false,
            every: None,
            converted: Some(As::Str),
            negated: false,
            missing: Truth::False,
        };
        proof_decl! { let ghost (given, asked) = (terms@, op); }
        let made = tested(of, op, terms, how);
        let r = self.at(made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value| #![trigger self.fits(q, w, s), worth(w, of, s, v)]
                self.fits(q, w, s) && worth(w, of, s, v) implies true_when(w, r, s, some_text(v, |t: Text| one_takes(q, asks, case.case(q), values@, t))) by {
                let so = some_text(v, |t: Text| one_takes(q, asks, case.case(q), values@, t));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, so) by {
                    assert(says(made.formal(), p));
                    assert(made_so(p, of, asked, given, how));
                    let vs = values@.map_values(|one: String| Value::Str(one@));
                    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, vs[i]) by {
                        assert(worth(w, given[i], s, Value::Str(values@[i]@)));
                    }
                    lemma_made_so_tells(w, p, of, asked, given, how, s, v, vs);
                    let t = p->Test_0;
                    assert(taken(q.env, t.case) == case.case(q));
                    lemma_passes_texts(q, asks, t.op, case.case(q), v, values@, vs);
                }
            }
        }
        r
    }
}

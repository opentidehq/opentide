//! What is claimed of the tests and the terms that [`mixed`](super::mixed) tells the kind of a
//! text by.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::compared::{
    lemma_asked, lemma_passes_one, one_holds, plainly as plainly_how, tested_as,
};
#[cfg(verus_keep_ghost)]
use super::expression::finds::one_found;
#[cfg(verus_keep_ghost)]
use super::expression::{asks, base_test, one_value};
#[cfg(verus_keep_ghost)]
use super::mixed::LEAST_LONG;
#[cfg(verus_keep_ghost)]
use super::mixed::{
    ADDRESS, ALONE, DIGITS, HUGE, LONG_HEX, MISSPELLED, PADDED, PLAIN, SIGNED, UNREAD,
};
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{lemma_number_part, lemma_real_keeps};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{lemma_address_found, lemma_one_text_found};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{lemma_cased_test, part_value};
#[cfg(verus_keep_ghost)]
use super::patterned::{Pat, ascii_digit};
#[cfg(verus_keep_ghost)]
use super::patterned_finds::lemma_finds;
#[cfg(verus_keep_ghost)]
use super::stages::NUMBER;
#[cfg(verus_keep_ghost)]
use super::text_kinds::{kind_of, spelled};
#[cfg(verus_keep_ghost)]
use super::text_patterns::{
    lemma_alone_leads, lemma_alone_written, lemma_digits_leads, lemma_digits_written,
    lemma_padded_leads, lemma_padded_written, lemma_plain_leads, lemma_plain_written,
    lemma_signed_leads, lemma_signed_written,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, compares, each_says, lemma_plain_options, lemma_test_cased, lemma_usual, put_in,
    says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::tested::{
    against, asking, beside, comes_to, decided, lemma_made_so_tells, made_so, passes,
};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_compared;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_present_tells, tells, there, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Kind;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Text, Value, key, listed, one, texts, two_to};
use vstd::prelude::*;

verus! {

// ---- What the patterns find
/// A pattern from the start of a text is found in it exactly where it leads anywhere.
proof fn lemma_found_leads(p: Pat, written: Text, t: Text)
    requires
        super::patterned::written(p) == written,
        super::patterned::is_read(p, 2),
        super::patterned::from_start(p),
    ensures
        one_found(Value::Str(t), written) <==> super::patterned::leads(p, t, 0),
{
    lemma_finds(p, t, Asks::Part);
    lemma_one_text_found(t, written);
}

/// What each of the patterns of a text's kind finds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_kind_patterns(t: Text)
    ensures
        one_found(Value::Str(t), PLAIN@) == plain(t),
        one_found(Value::Str(t), DIGITS@) == all_digits(t),
        one_found(Value::Str(t), UNREAD@) == found_by(UNREAD@, t),
        one_found(Value::Str(t), MISSPELLED@) == found_by(MISSPELLED@, t),
        one_found(Value::Str(t), ADDRESS@) == (super::meaning::stages::rows::octets(t) is Some),
        one_found(Value::Str(t), PADDED@) == (t.len() > 1 && t[0] == '0' && ascii_digit(t[1])),
        one_found(Value::Str(t), SIGNED@) == marked(t),
        one_found(Value::Str(t), ALONE@) == alone(t),
        one_found(Value::Str(t), HUGE@) == huge(t),
        one_found(Value::Str(t), LONG_HEX@) == found_by(LONG_HEX@, t),
{
    lemma_plain_written();
    lemma_found_leads(plain_pat(), PLAIN@, t);
    lemma_plain_leads(t);
    lemma_digits_written();
    lemma_found_leads(digits_pat(), DIGITS@, t);
    lemma_digits_leads(t);
    lemma_padded_written();
    lemma_found_leads(padded_pat(), PADDED@, t);
    lemma_padded_leads(t);
    lemma_signed_written();
    lemma_found_leads(signed_pat(), SIGNED@, t);
    lemma_signed_leads(t);
    lemma_alone_written();
    lemma_found_leads(alone_pat(), ALONE@, t);
    lemma_alone_leads(t);
    lemma_address_found(t);
    lemma_one_text_found(t, ADDRESS@);
    lemma_one_text_found(t, UNREAD@);
    lemma_one_text_found(t, MISSPELLED@);
    lemma_one_text_found(t, HUGE@);
    lemma_one_text_found(t, LONG_HEX@);
}

// ---- The connectives
/// `all` of predicates holds where each does.
pub(in crate::spl) proof fn lemma_all_of(
    w: World,
    at: Scope,
    r: Predicate,
    of: Seq<Predicate>,
    hold: Seq<bool>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    let holds = forall|i: int| 0 <= i < hold.len() ==> hold[i];
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
        let ps = p->All_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(says(of[i].formal(), ps[i]));
        }
        lemma_all_tells(w, ps, at, hold);
    }
}

/// `any` of predicates holds where one does.
pub(in crate::spl) proof fn lemma_any_of(
    w: World,
    at: Scope,
    r: Predicate,
    of: Seq<Predicate>,
    hold: Seq<bool>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(of, ps)),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    let holds = exists|i: int| 0 <= i < hold.len() && hold[i];
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(says(of[i].formal(), ps[i]));
        }
        lemma_any_tells(w, ps, at, hold);
    }
}

/// `present` holds where the term has a value.
pub(in crate::spl) proof fn lemma_present_of(
    w: World,
    at: Scope,
    r: Predicate,
    of: Term,
    v: Value,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, there(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        there(v),
    ) by {
        let x = p->Present_0;
        assert(gives(w, x, at, v));
        lemma_present_tells(w, x, at, v);
    }
}

// ---- A test of a value and a number
/// A test of a size, `>=` or `<=`, holds of no value where none meets the number.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_size_test(
    w: World,
    at: Scope,
    r: Predicate,
    of: Term,
    op: Op,
    given: Term,
    u: Value,
    n: int,
)
    requires
        op == Op::Ge || op == Op::Le,
        asks(r.formal(), of.formal(), op, given.formal()),
        worth(w, of, at, u),
        worth(w, given, at, Value::Int(n)),
        u is Missing || (u is Int || u is Real) && (key(u) matches Key::Number(x) && {
            &&& op == Op::Ge ==> x < key(Value::Int(n))->Number_0
            &&& key(Value::Int(n)) is Number
            &&& op == Op::Le ==> x > key(Value::Int(n))->Number_0
        }),
    ensures
        true_when(w, r, at, false),
{
    let values = one_value(given.formal());
    let b = Value::Int(n);
    assert(r.formal() == base_test(of.formal(), op, given.formal()));
    assert(compares(r.formal(), of.formal(), op, values, Truth::False.formal())) by {
        assert(op.says() =~= Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty());
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        false,
    ) by {
        lemma_usual(r.formal(), of.formal(), op, values, Truth::False.formal(), p);
        Truth::False.lemma_reads();
        let t = p->Test_0;
        let how = plainly_how(None, false);
        assert(values->List_0[0] == given.formal());
        assert(t.values.len() == 1 && says_term(given.formal(), t.values[0]));
        assert(made_so(p, of, op, seq![given], how));
        lemma_made_so_tells(w, p, of, op, seq![given], how, at, u, seq![b]);
        let case = opentide_semantics::env::taken(w.env, t.case);
        lemma_passes_one(w.env, w.module.tokenizers, t.op, case, None, false, u, b);
        assert(one(u) == u);
        assert(one(b) == b);
        let all = listed(u);
        assert forall|i: int| 0 <= i < all.len() implies !(compare(
            w.env,
            w.module.tokenizers,
            asking(t.op, case, None),
            #[trigger] all[i],
            b,
        ) is True) by {
            assert(all[i] == u);
        }
    }
}

// ---- A test of a text and some words
/// A test `=` with `case` exact of a text and some words holds where it is one of them.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_words_test(
    w: World,
    at: Scope,
    before: Predicate,
    r: Predicate,
    of: Term,
    words: Seq<Term>,
    texts: Seq<Text>,
    t: Text,
)
    requires
        compares(
            before.formal(),
            of.formal(),
            Op::Eq(None),
            crate::made::each(words),
            Truth::False.formal(),
        ),
        put_in(before.formal(), "case"@, Case::Exact.formal(), r.formal()),
        worth(w, of, at, Value::Str(t)),
        words.len() == texts.len(),
        texts.len() > 0,
        forall|i: int|
            0 <= i < words.len() ==> worth(w, #[trigger] words[i], at, Value::Str(texts[i])),
    ensures
        true_when(w, r, at, exists|j: int| 0 <= j < texts.len() && t == #[trigger] texts[j]),
{
    letters!["case" "match" "as" "elements" "negated" "both_missing" "test" "op" "values" "missing"];
    let holds = exists|j: int| 0 <= j < texts.len() && t == #[trigger] texts[j];
    let first = before.formal();
    let values = crate::made::each(words);
    let bs = texts.map_values(|x: Text| Value::Str(x));
    let u = Value::Str(t);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_test_cased(
            first,
            r.formal(),
            of.formal(),
            Op::Eq(None),
            values,
            Truth::False.formal(),
            Case::Exact.formal(),
            p,
        );
        Truth::False.lemma_reads();
        Case::Exact.lemma_reads();
        // Nothing else was put in the test.
        lemma_plain_options(first, of.formal(), Op::Eq(None), values, Truth::False.formal());
        assert(get(r.formal(), "match"@) is None);
        assert(get(r.formal(), "as"@) is None);
        assert(get(r.formal(), "elements"@) is None);
        assert(get(r.formal(), "negated"@) is None);
        assert(get(r.formal(), "both_missing"@) is None);
        let test = p->Test_0;
        let how = plainly_how(None, false);
        let list = values->List_0;
        assert(list.len() == words.len());
        assert forall|i: int| 0 <= i < words.len() implies says_term(
            (#[trigger] words[i]).formal(),
            test.values[i],
        ) by {
            assert(list[i] == words[i].formal());
        }
        assert(made_so(p, of, Op::Eq(None), words, how));
        lemma_made_so_tells(w, p, of, Op::Eq(None), words, how, at, u, bs);
        lemma_passes_words(w.env, w.module.tokenizers, t, texts);
    }
}

/// What [`passes`] is of a text and some words, each alone.
proof fn lemma_passes_words(e: Env, own: Map<Text, Text>, t: Text, texts: Seq<Text>)
    requires
        texts.len() > 0,
    ensures
        passes(
            e,
            own,
            means::Op::Eq,
            Case::Exact,
            plainly_how(None, false),
            Value::Str(t),
            texts.map_values(|x: Text| Value::Str(x)),
        ) == exists|j: int| 0 <= j < texts.len() && t == #[trigger] texts[j],
{
    let bs = texts.map_values(|x: Text| Value::Str(x));
    let u = Value::Str(t);
    assert forall|i: int| 0 <= i < bs.len() implies !((#[trigger] bs[i]) is List) by {}
    lemma_compared(bs);
    assert(against(bs) =~= bs);
    assert(one(u) == u);
    let all = listed(u);
    assert(all =~= seq![u]);
    assert forall|j: int| 0 <= j < bs.len() implies #[trigger] decided(
        e,
        own,
        means::Op::Eq,
        Case::Exact,
        None,
        u,
        bs[j],
        true,
    ) == (t == texts[j]) by {
        assert(bs[j] == Value::Str(texts[j]));
        assert(one(bs[j]) == bs[j]);
    }
    let some = beside(e, own, means::Op::Eq, Case::Exact, None, u, bs, true, false);
    assert(some == exists|j: int| 0 <= j < texts.len() && t == #[trigger] texts[j]) by {
        if some {
            let j = choose|j: int|
                0 <= j < bs.len() && decided(
                    e,
                    own,
                    means::Op::Eq,
                    Case::Exact,
                    None,
                    u,
                    #[trigger] bs[j],
                    true,
                );
            assert(t == texts[j]);
        }
        if exists|j: int| 0 <= j < texts.len() && t == #[trigger] texts[j] {
            let j = choose|j: int| 0 <= j < texts.len() && t == #[trigger] texts[j];
            assert(decided(e, own, means::Op::Eq, Case::Exact, None, u, bs[j], true));
        }
    }
    assert(comes_to(
        e,
        own,
        means::Op::Eq,
        Case::Exact,
        plainly_how(None, false),
        u,
        bs,
        true,
    ) == some) by {
        if some {
            assert(all[0] == u);
        }
    }
    assert(!(u is Missing));
}

// ---- What a double holds is not long
/// The number that a text starts with is below 2^53 in size, as a `real`.
pub(in crate::spl) proof fn lemma_start_sized(v: Value)
    requires
        super::mixed_said::sortable(v),
    ensures
        ({
            let u = as_kind(part_value(NUMBER@, 1, v), Kind::Real, None);
            u is Missing || (u is Int || u is Real) && key(u) is Number && -key(
                Value::Int(LEAST_LONG as int),
            )->Number_0 < key(u)->Number_0 < key(Value::Int(LEAST_LONG as int))->Number_0
        }),
        key(Value::Int(-LEAST_LONG as int))->Number_0 == -key(
            Value::Int(LEAST_LONG as int),
        )->Number_0,
        key(Value::Int(LEAST_LONG as int)) is Number,
        key(Value::Int(-LEAST_LONG as int)) is Number,
{
    let unit = two_to(1074) as int;
    assert((-0x20_0000_0000_0000int) * unit == -(0x20_0000_0000_0000 * unit)) by (nonlinear_arith);
    let start = part_value(NUMBER@, 1, v);
    if let Value::Str(t) = v {
        lemma_number_part(t);
        if let Some(x) = decimal_start(t) {
            lemma_real_keeps(x);
            crate::called::lemma_one_again(Value::Str(x));
        }
    }
}

/// So a text that a double holds is not long.
pub(in crate::spl) proof fn lemma_not_long(t: Text)
    requires
        in_double(t),
    ensures
        !is_long(t),
{
}

// ---- The kinds
/// The kind of a number with a mark before it.
pub(in crate::spl) open spec fn signed_name(t: Text) -> Text {
    if alone(t) {
        "signed"@
    } else {
        "signed started"@
    }
}

/// The kind of a text that starts with a number, of one that a double holds.
pub(in crate::spl) open spec fn started_name(t: Text) -> Text {
    if marked(t) {
        signed_name(t)
    } else if alone(t) && huge(t) {
        "huge"@
    } else if alone(t) {
        "number"@
    } else {
        "started"@
    }
}

/// What [`mixed::kind`](super::mixed) is worth: its kind, or nothing.
pub(in crate::spl) open spec fn kind_value(t: Text) -> Value {
    match kind_of(t) {
        Some(k) => Value::Str(k),
        None => Value::Missing,
    }
}

/// No pattern is found where there is no value.
pub(in crate::spl) proof fn lemma_missing_found(pattern: Text)
    ensures
        !one_found(Value::Missing, pattern),
{
    assert(one(Value::Missing) == Value::Missing);
    assert(listed(Value::Missing) =~= seq![Value::Missing]);
    assert(opentide_semantics::json::as_text(Value::Missing) is None);
}

/// `<` with `case` exact of a text and another is that of the two.
pub(in crate::spl) proof fn lemma_before_text(
    w: World,
    at: Scope,
    before: Predicate,
    r: Predicate,
    of: Term,
    given: Term,
    s: Text,
    t: Text,
)
    requires
        asks(before.formal(), of.formal(), Op::Lt, given.formal()),
        put_in(before.formal(), "case"@, Case::Exact.formal(), r.formal()),
        worth(w, of, at, Value::Str(s)),
        worth(w, given, at, Value::Str(t)),
    ensures
        true_when(w, r, at, texts(s, t) is Before),
{
    lemma_asked(before.formal(), of.formal(), Op::Lt, given.formal());
    let (u, b) = (Value::Str(s), Value::Str(t));
    lemma_cased_test(w, at, before.formal(), r, of, Op::Lt, given, means::Op::Lt, u, b);
    assert(one(u) == u);
    assert(one(b) == b);
    let all = listed(u);
    assert(all =~= seq![u]);
    let asked = asking(means::Op::Lt, Case::Exact, None);
    let holds = compare(w.env, w.module.tokenizers, asked, u, b) is True;
    assert(holds == (texts(s, t) is Before)) by {
        assert(key(u) == Key::Str(s));
        assert(key(b) == Key::Str(t));
    }
    assert((exists|i: int|
        0 <= i < all.len() && compare(
            w.env,
            w.module.tokenizers,
            asked,
            #[trigger] all[i],
            b,
        ) is True) == holds) by {
        if holds {
            assert(compare(w.env, w.module.tokenizers, asked, all[0], b) is True);
        }
    }
}

} // verus!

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
use super::mixed::NEGATIVE;
#[cfg(verus_keep_ghost)]
use super::mixed::{
    ADDRESS, ALONE, DIGITS, HUGE, LONG_HEX, MISSPELLED, PADDED, PLAIN, SIGNED, UNREAD,
};
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{lemma_number_part, lemma_real_keeps};
#[cfg(verus_keep_ghost)]
use super::mixed_keys::known_at;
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
use super::text_kinds::{circles, kind_of, spelled};
#[cfg(verus_keep_ghost)]
use super::text_patterns::{
    lemma_alone_leads, lemma_alone_written, lemma_digits_leads, lemma_digits_written,
    lemma_negative_leads, lemma_negative_written, lemma_padded_leads, lemma_padded_written,
    lemma_plain_leads, lemma_plain_written, lemma_signed_leads, lemma_signed_written,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, made_call};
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
use crate::told::lemma_each;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_compared};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_not_present_tells, lemma_plain_gives,
    lemma_present_tells, lemma_some_tells, tells, there, true_when, worth,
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
use opentide_semantics::env::{Fate, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{over_elements, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::has_key;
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
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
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
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(says(of[i].formal(), ps[i]));
        }
        lemma_any_tells(w, ps, at, hold);
    }
}

/// `present` holds where the term has a value.
pub(in crate::spl) proof fn lemma_present_of(w: World, at: Scope, r: Predicate, of: Term, v: Value)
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
    u: Value,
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
        u is Str || u is Missing,
        worth(w, of, at, u),
        words.len() == texts.len(),
        texts.len() > 0,
        forall|i: int|
            0 <= i < words.len() ==> worth(w, #[trigger] words[i], at, Value::Str(texts[i])),
    ensures
        true_when(
            w,
            r,
            at,
            exists|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]),
        ),
{
    letters!["case" "match" "as" "elements" "negated" "both_missing" "test" "op" "values" "missing"];
    let holds = exists|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]);
    let first = before.formal();
    let values = crate::made::each(words);
    let bs = texts.map_values(|x: Text| Value::Str(x));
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
        lemma_passes_words(w.env, w.module.tokenizers, u, texts);
    }
}

/// What [`passes`] is of a text and some words, each alone.
proof fn lemma_passes_words(e: Env, own: Map<Text, Text>, u: Value, texts: Seq<Text>)
    requires
        texts.len() > 0,
        u is Str || u is Missing,
    ensures
        passes(
            e,
            own,
            means::Op::Eq,
            Case::Exact,
            plainly_how(None, false),
            u,
            texts.map_values(|x: Text| Value::Str(x)),
        ) == exists|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]),
{
    let bs = texts.map_values(|x: Text| Value::Str(x));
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
    ) == (u == Value::Str(texts[j])) by {
        assert(bs[j] == Value::Str(texts[j]));
        assert(one(bs[j]) == bs[j]);
    }
    let some = beside(e, own, means::Op::Eq, Case::Exact, None, u, bs, true, false);
    assert(some == exists|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j])) by {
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
            assert(u == Value::Str(texts[j]));
        }
        if exists|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]) {
            let j = choose|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]);
            assert(decided(e, own, means::Op::Eq, Case::Exact, None, u, bs[j], true));
        }
    }
    assert(comes_to(e, own, means::Op::Eq, Case::Exact, plainly_how(None, false), u, bs, true)
        == some) by {
        if some {
            assert(all[0] == u);
        }
    }
    if u is Missing {
        assert forall|j: int| 0 <= j < bs.len() implies !((#[trigger] bs[j]) is Missing) by {}
    }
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

/// The kinds that `set` gathers of the texts of a column: each kind of a text there, and no other.
/// `none` is what it says of a column without one.
pub(in crate::spl) proof fn lemma_kinds_gathered(texts: Seq<Option<Text>>, none: Value)
    requires
        none is Missing || none == Value::List(Seq::empty()),
    ensures
        ({
            let read = present(texts.map_values(|t: Option<Text>| kind_of_field(t)));
            let v = if read.len() == 0 {
                none
            } else {
                Value::List(different(read))
            };
            &&& are_kinds(v)
            &&& forall|kind: Text| #[trigger]
                has_word(v, kind) <==> exists|i: int|
                    0 <= i < texts.len() && (#[trigger] texts[i] matches Some(t) && kind_of(t)
                        == Some(kind))
        }),
{
    let every = texts.map_values(|t: Option<Text>| kind_of_field(t));
    let read = present(every);
    let v = if read.len() == 0 {
        none
    } else {
        Value::List(different(read))
    };
    let said = |x: Value| x is Str;
    assert forall|i: int| 0 <= i < read.len() implies #[trigger] read[i] is Str by {
        every.lemma_filter_contains_rev(|x: Value| !(x is Missing), read[i]);
        let j = choose|j: int| 0 <= j < every.len() && every[j] == read[i];
        every.lemma_filter_pred(|x: Value| !(x is Missing), i);
    }
    lemma_different_texts(read);
    assert forall|kind: Text| #[trigger]
        has_word(v, kind) <==> exists|i: int|
            0 <= i < texts.len() && (#[trigger] texts[i] matches Some(t) && kind_of(t) == Some(
                kind,
            )) by {
        let word = Value::Str(kind);
        assert(has_word(v, kind) <==> different(read).contains(word)) by {
            if read.len() > 0 {
                assert(opentide_semantics::value::listed(v) == different(read));
            } else {
                assert(different(read) =~= Seq::<Value>::empty());
                assert(!has_word(v, kind)) by {
                    assert(opentide_semantics::value::listed(Value::List(Seq::empty())).len() == 0);
                }
            }
        }
        if read.contains(word) {
            every.lemma_filter_contains_rev(|x: Value| !(x is Missing), word);
            let j = choose|j: int| 0 <= j < every.len() && every[j] == word;
            assert(texts[j] matches Some(t) && kind_of(t) == Some(kind));
        }
        if exists|i: int|
            0 <= i < texts.len() && (#[trigger] texts[i] matches Some(t) && kind_of(t) == Some(
                kind,
            )) {
            let i = choose|i: int|
                0 <= i < texts.len() && (#[trigger] texts[i] matches Some(t) && kind_of(t) == Some(
                    kind,
                ));
            assert(every[i] == word);
            every.lemma_filter_contains(|x: Value| !(x is Missing), i);
        }
    }
    assert(are_kinds(v)) by {
        if read.len() > 0 {
            assert forall|i: int| 0 <= i < different(read).len() implies #[trigger] different(
                read,
            )[i] is Str by {
                assert(different(read).contains(different(read)[i]));
                let j = choose|j: int| 0 <= j < read.len() && read[j] == different(read)[i];
                assert(read[j] is Str);
            }
        }
    }
}

/// The kind of the text of a row, missing where the row has none.
pub(in crate::spl) open spec fn kind_of_field(t: Option<Text>) -> Value {
    match t {
        Some(t) => kind_value(t),
        None => Value::Missing,
    }
}

/// Of texts, the different ones are each of them, and no other.
proof fn lemma_different_texts(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] is Str,
    ensures
        forall|x: Value| #[trigger] different(items).contains(x) <==> items.contains(x),
    decreases items.len(),
{
    if items.len() > 0 {
        let front = items.drop_last();
        let last = items.last();
        assert forall|i: int| 0 <= i < front.len() implies #[trigger] front[i] is Str by {
            assert(front[i] == items[i]);
        }
        lemma_different_texts(front);
        let before = different(front);
        assert(items =~= front.push(last));
        assert forall|x: Value| #[trigger] different(items).contains(x) <==> items.contains(x) by {
            if front.contains(x) {
                let j = choose|j: int| 0 <= j < front.len() && front[j] == x;
                assert(items[j] == x);
            }
            if items.contains(x) && x != last {
                let j = choose|j: int| 0 <= j < items.len() && items[j] == x;
                assert(front[j] == x);
            }
            assert(items[items.len() - 1] == last);
            if has_key(before, last) {
                let k = choose|k: int|
                    0 <= k < before.len() && key(#[trigger] before[k]) == key(last);
                assert(before.contains(before[k]));
                let j = choose|j: int| 0 <= j < front.len() && front[j] == before[k];
                assert(front[j] is Str);
                assert(before[k] == last);
            } else {
                let now = before.push(last);
                assert(now[before.len() as int] == last);
                if before.contains(x) {
                    let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
                    assert(now[j] == x);
                }
                if now.contains(x) && x != last {
                    let j = choose|j: int| 0 <= j < now.len() && now[j] == x;
                    assert(before[j] == x);
                }
            }
        }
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
    v: Value,
    t: Text,
)
    requires
        v is Str || v is Missing,
        asks(before.formal(), of.formal(), Op::Lt, given.formal()),
        put_in(before.formal(), "case"@, Case::Exact.formal(), r.formal()),
        worth(w, of, at, v),
        worth(w, given, at, Value::Str(t)),
    ensures
        true_when(w, r, at, v matches Value::Str(s) && texts(s, t) is Before),
{
    lemma_asked(before.formal(), of.formal(), Op::Lt, given.formal());
    let (u, b) = (v, Value::Str(t));
    lemma_cased_test(w, at, before.formal(), r, of, Op::Lt, given, means::Op::Lt, u, b);
    assert(one(u) == u);
    assert(one(b) == b);
    let all = listed(u);
    assert(all =~= seq![u]);
    let asked = asking(means::Op::Lt, Case::Exact, None);
    let holds = compare(w.env, w.module.tokenizers, asked, u, b) is True;
    assert(holds == (v matches Value::Str(s) && texts(s, t) is Before)) by {
        if let Value::Str(s) = v {
            assert(key(u) == Key::Str(s));
            assert(key(b) == Key::Str(t));
        }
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

// ---- The kinds of a column
/// Whether the kinds of a column, a list of them, have this one.
pub(in crate::spl) open spec fn has_word(v: Value, kind: Text) -> bool {
    !(v is Missing) && exists|i: int|
        0 <= i < listed(v).len() && #[trigger] listed(v)[i] == Value::Str(kind)
}

/// Whether they have one of these.
pub(in crate::spl) open spec fn some_kind(v: Value, kinds: Seq<Text>) -> bool
    decreases kinds.len(),
{
    kinds.len() > 0 && (has_word(v, kinds[0]) || some_kind(v, kinds.skip(1)))
}

/// Whether a value is a column's kinds: each of them a text.
pub(in crate::spl) open spec fn are_kinds(v: Value) -> bool {
    v is Missing || forall|i: int| 0 <= i < listed(v).len() ==> (#[trigger] listed(v)[i]) is Str
}

/// To have one of some is to have the one at a place.
pub(in crate::spl) proof fn lemma_some_kind(v: Value, kinds: Seq<Text>)
    ensures
        some_kind(v, kinds) <==> exists|j: int|
            0 <= j < kinds.len() && has_word(v, #[trigger] kinds[j]),
    decreases kinds.len(),
{
    if kinds.len() > 0 {
        let more = kinds.skip(1);
        lemma_some_kind(v, more);
        if some_kind(v, more) {
            let j = choose|j: int| 0 <= j < more.len() && has_word(v, #[trigger] more[j]);
            assert(has_word(v, kinds[j + 1]));
        }
        if exists|j: int| 0 <= j < kinds.len() && has_word(v, #[trigger] kinds[j]) {
            let j = choose|j: int| 0 <= j < kinds.len() && has_word(v, #[trigger] kinds[j]);
            if j > 0 {
                assert(has_word(v, more[j - 1]));
            }
        }
    }
}

/// `some` element of the kinds is one of some words.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_kind_among(
    w: World,
    at: Scope,
    r: Predicate,
    kinds: Term,
    element: Term,
    before: Predicate,
    is: Predicate,
    words: Seq<Term>,
    texts: Seq<Text>,
    v: Value,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Some(x, name, q) && says_term(
                kinds.formal(),
                x,
            ) && name == "kind"@ && says(is.formal(), *q)),
        forall|x: means::Term| #[trigger]
            says_term(element.formal(), x) ==> x == means::Term::Element("kind"@),
        compares(
            before.formal(),
            element.formal(),
            Op::Eq(None),
            crate::made::each(words),
            Truth::False.formal(),
        ),
        put_in(before.formal(), "case"@, Case::Exact.formal(), is.formal()),
        words.len() == texts.len(),
        texts.len() > 0,
        forall|i: int, here: Scope|
            0 <= i < words.len() ==> #[trigger] worth(w, words[i], here, Value::Str(texts[i])),
        worth(w, kinds, at, v),
        are_kinds(v),
    ensures
        true_when(w, r, at, some_kind(v, texts)),
        !(v is Missing) ==> known_at(w, r, at),
{
    let hold = |e: Value|
        exists|j: int| 0 <= j < texts.len() && e == Value::Str(#[trigger] texts[j]);
    let holds = !(v is Missing) && exists|i: int|
        0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
    lemma_some_kind(v, texts);
    assert(holds == some_kind(v, texts)) by {
        if holds {
            let i = choose|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
            let j = choose|j: int|
                0 <= j < texts.len() && listed(v)[i] == Value::Str(#[trigger] texts[j]);
            assert(has_word(v, texts[j]));
        }
        if some_kind(v, texts) {
            let j = choose|j: int| 0 <= j < texts.len() && has_word(v, #[trigger] texts[j]);
            let i = choose|i: int|
                0 <= i < listed(v).len() && #[trigger] listed(v)[i] == Value::Str(texts[j]);
            assert(hold(listed(v)[i]));
        }
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let x = p->Some_0;
        let q = *p->Some_2;
        assert(gives(w, x, at, v));
        assert forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) implies tells(
            w,
            q,
            #[trigger] here.element(i as nat, "kind"@, listed(v)[i]),
            hold(listed(v)[i]),
        ) by {
            let there = here.element(i as nat, "kind"@, listed(v)[i]);
            let u = listed(v)[i];
            if v is Missing {
                assert(listed(v) =~= seq![v]);
            }
            assert(u is Str || u is Missing);
            assert(worth(w, element, there, u)) by {
                assert forall|y: means::Term| #[trigger]
                    says_term(element.formal(), y) implies gives(w, y, there, u) by {
                    lemma_plain_gives(w, y, there, u);
                }
            }
            assert forall|k: int| 0 <= k < words.len() implies worth(
                w,
                #[trigger] words[k],
                there,
                Value::Str(texts[k]),
            ) by {}
            lemma_words_test(w, there, before, is, element, words, texts, u);
            assert(hold(u) == exists|j: int|
                0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]));
        }
        lemma_some_tells(w, x, "kind"@, q, at, v, hold);
    }
    if !(v is Missing) {
        assert forall|p: means::Predicate, here: Scope| #[trigger]
            says(r.formal(), p) && #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(
            t,
        ) && !(t is Unknown)) by {
            assert(tells(w, p, at, holds));
            let x = p->Some_0;
            let q = *p->Some_2;
            lemma_test_cased(
                before.formal(),
                is.formal(),
                element.formal(),
                Op::Eq(None),
                crate::made::each(words),
                Truth::False.formal(),
                Case::Exact.formal(),
                q,
            );
            lemma_plain_options(
                before.formal(),
                element.formal(),
                Op::Eq(None),
                crate::made::each(words),
                Truth::False.formal(),
            );
            Truth::False.lemma_reads();
            assert(get(is.formal(), "both_missing"@) is None);
            assert(gives(w, x, at, v));
            assert(term(w, x, here.part(0)) == Ok::<Value, Stop>(v)) by {
                reveal(gives);
                assert(alike(here.part(0), at));
            }
            assert(q->Test_0.missing == means::Choice::Set(Truth::False));
            assert(q->Test_0.both_missing == means::Choice::Set(Truth::False));
            assert forall|i: int| 0 <= i < listed(v).len() implies (pred(
                w,
                q,
                #[trigger] here.part(1).element(i as nat, "kind"@, listed(v)[i]),
            ) matches Ok(s) && !(s is Unknown)) by {
                let there = here.part(1).element(i as nat, "kind"@, listed(v)[i]);
                let u = listed(v)[i];
                assert(worth(w, element, there, u)) by {
                    assert forall|y: means::Term| #[trigger]
                        says_term(element.formal(), y) implies gives(w, y, there, u) by {
                        lemma_plain_gives(w, y, there, u);
                    }
                }
                assert forall|k: int| 0 <= k < words.len() implies worth(
                    w,
                    #[trigger] words[k],
                    there,
                    Value::Str(texts[k]),
                ) by {}
                lemma_words_test(w, there, before, is, element, words, texts, u);
                reveal(tells);
                assert(tells(
                    w,
                    q,
                    there,
                    exists|j: int| 0 <= j < texts.len() && u == Value::Str(#[trigger] texts[j]),
                ));
                assert(pred(w, q, there) matches Ok(s) && !(s is Unknown)) by {
                    assert(alike(there, there));
                    lemma_pred(w, q, there);
                    reveal(opentide_semantics::test::test);
                }
                assert(there == here.part(1).element(i as nat, "kind"@, listed(v)[i]));
            }
            lemma_some_known(w, x, "kind"@, q, here, v);
        }
    }
}

/// `some` element of a list meets a test that is never unknown: it is not.
proof fn lemma_some_known(
    w: World,
    x: means::Term,
    name: Text,
    q: means::Predicate,
    here: Scope,
    v: Value,
)
    requires
        term(w, x, here.part(0)) == Ok::<Value, Stop>(v),
        !(v is Missing),
        forall|i: int|
            0 <= i < listed(v).len() ==> (pred(
                w,
                q,
                #[trigger] here.part(1).element(i as nat, name, listed(v)[i]),
            ) matches Ok(s) && !(s is Unknown)),
    ensures
        pred(w, means::Predicate::Some(x, name, Box::new(q)), here) matches Ok(t) && !(
        t is Unknown),
{
    let whole = means::Predicate::Some(x, name, Box::new(q));
    lemma_pred(w, whole, here);
    reveal(over_elements);
    let says = opentide_semantics::equation::saying(w, q);
    let f = |i: int| says(here.part(1).element(i as nat, name, listed(v)[i]));
    lemma_each(listed(v).len(), f);
    assert forall|i: int| 0 <= i < listed(v).len() implies (#[trigger] f(i)) is Ok by {
        assert(pred(w, q, here.part(1).element(i as nat, name, listed(v)[i])) is Ok);
    }
    if let Ok(of) = each(listed(v).len(), f) {
        assert(over_elements(term(w, x, here.part(0)), name, says, here) == Ok::<
            Option<Seq<opentide_semantics::truth::Truth>>,
            Stop,
        >(Some(of)));
        assert forall|i: int| 0 <= i < of.len() implies !((#[trigger] of[i]) is Unknown) by {
            assert(f(i) == Ok::<opentide_semantics::truth::Truth, Stop>(of[i]));
            assert(pred(w, q, here.part(1).element(i as nat, name, listed(v)[i])) is Ok);
        }
        assert(!of.contains(opentide_semantics::truth::Truth::Unknown));
    }
}

/// What each of the tests of [`mixed::mixes`](super::mixed) says, in their order.
pub(in crate::spl) open spec fn circle_holds(v: Value) -> Seq<bool> {
    seq![
        has_word(v, "unread"@),
        has_word(v, "address"@) && some_kind(
            v,
            seq![
                "number"@,
                "huge"@,
                "started"@,
                "long started"@,
                "signed"@,
                "signed started"@,
                "signed long started"@,
            ],
        ),
        has_word(v, "padded address"@) && some_kind(
            v,
            seq![
                "number"@,
                "huge"@,
                "started"@,
                "long started"@,
                "signed"@,
                "signed started"@,
                "signed long started"@,
            ],
        ),
        has_word(v, "padded address"@) && some_kind(v, seq!["whole"@, "long"@]),
        has_word(v, "started"@) && some_kind(
            v,
            seq!["number"@, "huge"@, "signed"@, "signed started"@, "signed long started"@],
        ),
        has_word(v, "long started"@) && some_kind(
            v,
            seq!["number"@, "huge"@, "signed"@, "signed started"@, "signed long started"@],
        ),
        has_word(v, "early"@) && some_kind(
            v,
            seq!["signed"@, "signed started"@, "signed long started"@],
        ),
        has_word(v, "signed started"@) && some_kind(v, seq!["number"@, "huge"@, "signed"@]),
        has_word(v, "signed long started"@) && some_kind(v, seq!["number"@, "huge"@, "signed"@]),
        has_word(v, "long"@) && some_kind(v, seq!["long started"@, "signed long started"@]),
        has_word(v, "inf"@) && some_kind(
            v,
            seq!["INF"@, "Inf"@, "Infinity"@, "INFINITY"@, "huge"@, "signed"@],
        ),
        has_word(v, "INF"@) && some_kind(
            v,
            seq!["Inf"@, "Infinity"@, "INFINITY"@, "huge"@, "signed"@],
        ),
        has_word(v, "Inf"@) && some_kind(v, seq!["Infinity"@, "INFINITY"@, "huge"@, "signed"@]),
        has_word(v, "Infinity"@) && some_kind(v, seq!["INFINITY"@, "huge"@, "signed"@]),
        has_word(v, "INFINITY"@) && some_kind(v, seq!["huge"@, "signed"@]),
    ]
}

/// One of them holds exactly where the kinds go in a circle.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_circles(v: Value)
    ensures
        (exists|i: int| 0 <= i < circle_holds(v).len() && #[trigger] circle_holds(v)[i]) == circles(
            |k: Text| has_word(v, k),
        ),
{
    hide(has_word);
    reveal_with_fuel(some_kind, 8);
    let h = circle_holds(v);
    assert((exists|i: int| 0 <= i < h.len() && #[trigger] h[i]) == (h[0] || h[1] || h[2] || h[3]
        || h[4] || h[5] || h[6] || h[7] || h[8] || h[9] || h[10] || h[11] || h[12] || h[13]
        || h[14]));
}

// ---- What the keys ask
/// What the patterns of a text's place find.
pub(in crate::spl) proof fn lemma_place_patterns(t: Text)
    ensures
        one_found(Value::Str(t), NEGATIVE@) == negative(t),
{
    lemma_negative_written();
    lemma_found_leads(negative_pat(), NEGATIVE@, t);
    lemma_negative_leads(t);
}

/// A text that a double holds is not too large for one.
pub(in crate::spl) proof fn lemma_not_huge(t: Text)
    requires
        in_double(t),
    ensures
        !huge(t),
{
}

/// `not` of `present` holds where there is no value.
pub(in crate::spl) proof fn lemma_absent_of(
    w: World,
    at: Scope,
    r: Predicate,
    present: Predicate,
    of: Term,
    v: Value,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                present.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(of.formal(), x) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
        v is Str || v is Missing,
    ensures
        true_when(w, r, at, v is Missing),
{
    assert(there(v) == !(v is Missing));
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        v is Missing,
    ) by {
        let q = *p->Not_0;
        assert(says(present.formal(), q));
        let x = q->Present_0;
        assert(gives(w, x, at, v));
        lemma_not_present_tells(w, x, at, v);
    }
}

/// The call `add` of two doubles is their sum.
#[verifier::spinoff_prover]
proof fn lemma_plus(e: Env, a: Value, b: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        a is Real,
        b is Real,
    ensures
        call(e, means::Function::Add, seq![a, b], false, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Add, a, b),
        ),
{
    hide(arithmetic);
    reveal(call);
    let values = seq![a, b];
    let own = values.map_values(|v: Value| one(v));
    assert(own =~= values);
    crate::told::lemma_add(e, values, inner);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
}

/// `add` of two terms is worth the sum of theirs.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_added_worth(
    w: World,
    at: Scope,
    r: Term,
    given: Seq<Term>,
    a: Value,
    b: Value,
)
    requires
        made_call(r, means::Function::Add, given),
        given.len() == 2,
        worth(w, given[0], at, a),
        worth(w, given[1], at, b),
        a is Real,
        b is Real,
    ensures
        worth(w, r, at, arithmetic(Operation::Add, a, b)),
{
    let values = seq![a, b];
    assert forall|i: int| 0 <= i < 2 implies worth(w, #[trigger] given[i], at, values[i]) by {
        assert(i == 0 || i == 1);
    }
    let sum = arithmetic(Operation::Add, a, b);
    assert(comes_out(w.env, means::Function::Add, values, sum)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Add, values, false, inner) == Ok::<Value, Stop>(sum) by {
            lemma_plus(w.env, a, b, inner);
        }
    }
    lemma_call_worth(
        w,
        r,
        means::Function::Add,
        given,
        at,
        values,
        arithmetic(Operation::Add, a, b),
    );
}

} // verus!

//! A field beside one value of a query, or several that are asked for alike.
//!
//! What is proved: each test is true of a row exactly when `meaning` says that the
//! field has the value.
use opentide_core::ByteSpan;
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
use opentide_semantics::text::{contains, fold, has_word};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Text, Value, leaves, lemma_one_is_settled, lemma_one_is_the_same_key, listed, one, own,
};
use vstd::prelude::*;

use super::column::{Column, Holds};
#[cfg(verus_keep_ghost)]
use super::glyphs::{Glyph, proper, writes};
use super::glyphs::{Scalar, foreign, parted, pattern, same, wordless};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Cut, Named, open_name, other};
use super::place::{Lower, unknown};
#[cfg(verus_keep_ghost)]
use super::place::{asks_so, beside_one, cut_name, declared, each_worth, value_given};
use crate::datadog::number::Num;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, case_says, each, lemma_absent, lemma_there, op_says, plainly, put_in,
    says, says_term, terms_say,
};
use crate::placed::{literal, not, present, term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::{
    all_re2, every_re2, hits, lemma_each_re2, lemma_every_re2, lemma_held_tells, lemma_join_texts,
    lemma_leaves_have_text, lemma_one_re2, lemma_open_name, lemma_open_option, lemma_re2_texts,
    lemma_some_re2, own_re2, re2_matches, some_re2, texts_of, writes_every_re2,
};
#[cfg(verus_keep_ghost)]
use crate::told::many::{
    has_text, is_call, lemma_call_gives, lemma_flat, lemma_is_call, lemma_leaves_are_flat,
    lemma_plain_names,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_row_gives, lemma_text_worth, meets, second, tells, there,
    true_when, worth,
};
use crate::words::{As, Case, Elements, Wildcards, WordPart};

/// What a field may be asked for with one test. Several that are alike are one test
/// with as many values.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub enum Sought {
    /// Its words, in any order.
    Words(String),
    /// The whole text.
    Text(String),
    /// The text somewhere in it.
    Part(String),
    /// A number.
    Number(Num),
    /// A boolean.
    Bool(bool),
    /// An address.
    Address(String),
}

verus! {

/// Whether a field has it.
pub open spec fn found(q: Asked, of: Named, what: Sought) -> bool {
    match what {
        Sought::Words(s) => meaning::is_word_match(q, of, s@),
        Sought::Text(s) => meaning::is_text(q, of, s@),
        Sought::Part(s) => meaning::has_text(q, of, s@),
        Sought::Number(n) => meaning::is_value(q, of, As::Number, n.means()),
        Sought::Bool(b) => meaning::is_value(q, of, As::Bool, Value::Bool(b)),
        Sought::Address(s) => meaning::is_value(q, of, As::Ip, Value::Str(s@)),
    }
}

/// Whether two are asked for with one test: words also fold alike.
pub open spec fn alike(a: Sought, b: Sought) -> bool {
    match (a, b) {
        (Sought::Words(a), Sought::Words(b)) => is_foreign(a@) == is_foreign(b@),
        (Sought::Text(_), Sought::Text(_)) => true,
        (Sought::Part(_), Sought::Part(_)) => true,
        (Sought::Number(_), Sought::Number(_)) => true,
        (Sought::Bool(_), Sought::Bool(_)) => true,
        (Sought::Address(_), Sought::Address(_)) => true,
        _ => false,
    }
}

/// Whether a text has a character outside ASCII.
pub open spec fn is_foreign(of: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) as u32 > 127
}

} // verus!

verus! {

/// What parts the words of a field, or half of what parts them.
pub open spec fn cut_of(joined: bool) -> Cut {
    if joined {
        Cut::Joined
    } else {
        Cut::Split
    }
}

/// The case that a match ignores, where the environment says which.
pub open spec fn case_in(e: Env, unicode: bool) -> Case {
    if unicode && second(e, open_name("folding"@)) {
        Case::Ascii
    } else {
        Case::Simple
    }
}

/// Whether an option is the case a match ignores.
pub open spec fn folds(c: means::Choice<Case>, unicode: bool) -> bool {
    forall|e: Env| #[trigger] taken(e, c) == case_in(e, unicode)
}

/// The value that a test is given for one that is sought.
pub open spec fn sought_value(what: Sought) -> Value {
    match what {
        Sought::Words(s) | Sought::Text(s) | Sought::Part(s) | Sought::Address(s) => Value::Str(s@),
        Sought::Number(n) => n.means(),
        Sought::Bool(b) => Value::Bool(b),
    }
}

/// Whether one value of a field has it.
pub open spec fn one_has(q: Asked, what: Sought, v: Value) -> bool {
    match what {
        Sought::Words(s) => as_text(v) matches Some(x) && meaning::has_words(
            meaning::field_words(q),
            meaning::folding(q, s@),
            x,
            s@,
        ),
        Sought::Text(s) => as_text(v) matches Some(x) && x == s@,
        Sought::Part(s) => as_text(v) matches Some(x) && contains(x, s@),
        Sought::Number(n) => meaning::equal_as(As::Number, v, n.means()),
        Sought::Bool(b) => meaning::equal_as(As::Bool, v, Value::Bool(b)),
        Sought::Address(s) => meaning::equal_as(As::Ip, v, Value::Str(s@)),
    }
}

/// The words of a field as a test reads them: of each of its values, or of the
/// list as one value, which has a text where it is a list of one only.
pub open spec fn words_value(q: Asked, of: Named, by: Cut) -> Value {
    let v = meaning::value_of(q, of);
    if of.holds is List && other(q, "list_elements"@) {
        own_re2(meaning::word_of(by), v)
    } else {
        all_re2(meaning::word_of(by), v)
    }
}

/// Whether the whole text of a field is as a pattern says.
pub open spec fn whole_like(q: Asked, of: Named, case: Case, pattern: Seq<Glyph>) -> bool {
    meaning::some_text(q, of, |s: Text| meaning::like(case, s, pattern))
}

/// Whether some word of it is.
pub open spec fn worded_like(
    q: Asked,
    of: Named,
    by: Cut,
    case: Case,
    pattern: Seq<Glyph>,
) -> bool {
    meaning::some_text(q, of, |s: Text| meaning::word_like(by, case, s, pattern))
}

/// Every value of the event, as the term of the row has it.
pub open spec fn row_value(q: Asked) -> Value {
    Value::List(meaning::all_values(q))
}

// ---- Some value of a field
/// Tests of a value that say the same are so of the same values.
proof fn lemma_some_same(q: Asked, of: Named, f: spec_fn(Value) -> bool, g: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger] f(v) == g(v),
    ensures
        meaning::some_value(q, of, f) == meaning::some_value(q, of, g),
{
    assert(f =~= g);
}

/// A test of a text is one of a value that has that text.
proof fn lemma_some_text(q: Asked, of: Named, is: spec_fn(Text) -> bool, g: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger] g(v) == (as_text(v) matches Some(s) && is(s)),
    ensures
        meaning::some_text(q, of, is) == meaning::some_value(q, of, g),
{
    let v = meaning::value_of(q, of);
    if !(of.holds is List && other(q, "list_elements"@)) {
        if meaning::some_text(q, of, is) {
            let i = choose|i: int|
                0 <= i < listed(v).len() && (as_text(#[trigger] listed(v)[i]) matches Some(s) && is(
                    s,
                ));
            assert(g(listed(v)[i]));
        }
        if meaning::some_value(q, of, g) {
            let i = choose|i: int| 0 <= i < listed(v).len() && g(#[trigger] listed(v)[i]);
            assert(as_text(listed(v)[i]) matches Some(s) && is(s));
        }
    }
}

/// Two tests of a text that say the same.
proof fn lemma_text_same(q: Asked, of: Named, f: spec_fn(Text) -> bool, g: spec_fn(Text) -> bool)
    requires
        forall|s: Text| #[trigger] f(s) == g(s),
    ensures
        meaning::some_text(q, of, f) == meaning::some_text(q, of, g),
{
    assert(f =~= g);
}

/// Whether a field has a value is what [`found`] says.
proof fn lemma_found(q: Asked, of: Named, what: Sought, g: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger] g(v) == one_has(q, what, v),
    ensures
        found(q, of, what) == meaning::some_value(q, of, g),
{
    match what {
        Sought::Words(s) => {
            let is = |x: Text|
                meaning::has_words(meaning::field_words(q), meaning::folding(q, s@), x, s@);
            lemma_text_same(
                q,
                of,
                is,
                |x: Text|
                    meaning::has_words(meaning::field_words(q), meaning::folding(q, s@), x, s@),
            );
            lemma_some_text(q, of, is, g);
        },
        Sought::Text(s) => {
            lemma_some_text(q, of, |x: Text| x == s@, g);
        },
        Sought::Part(s) => {
            lemma_some_text(q, of, |x: Text| contains(x, s@), g);
        },
        Sought::Number(n) => {
            lemma_some_same(q, of, |v: Value| meaning::equal_as(As::Number, v, n.means()), g);
        },
        Sought::Bool(b) => {
            lemma_some_same(q, of, |v: Value| meaning::equal_as(As::Bool, v, Value::Bool(b)), g);
        },
        Sought::Address(s) => {
            lemma_some_same(q, of, |v: Value| meaning::equal_as(As::Ip, v, Value::Str(s@)), g);
        },
    }
}

/// A value has one of several where the field has one of them.
proof fn lemma_one_of_found(q: Asked, of: Named, all: Seq<Sought>, g: spec_fn(Value) -> bool)
    requires
        forall|v: Value| #[trigger]
            g(v) == (exists|i: int| 0 <= i < all.len() && one_has(q, #[trigger] all[i], v)),
    ensures
        meaning::some_value(q, of, g) == (exists|i: int|
            0 <= i < all.len() && found(q, of, #[trigger] all[i])),
{
    let v = meaning::value_of(q, of);
    let whole = of.holds is List && other(q, "list_elements"@);
    assert forall|i: int| 0 <= i < all.len() implies found(q, of, #[trigger] all[i]) == (if whole {
        one_has(q, all[i], v)
    } else {
        exists|k: int| 0 <= k < listed(v).len() && one_has(q, all[i], #[trigger] listed(v)[k])
    }) by {
        let f = |u: Value| one_has(q, all[i], u);
        lemma_found(q, of, all[i], f);
        if !whole {
            if meaning::some_value(q, of, f) {
                let k = choose|k: int| 0 <= k < listed(v).len() && f(#[trigger] listed(v)[k]);
                assert(one_has(q, all[i], listed(v)[k]));
            }
            if exists|k: int|
                0 <= k < listed(v).len() && one_has(q, all[i], #[trigger] listed(v)[k]) {
                let k = choose|k: int|
                    0 <= k < listed(v).len() && one_has(q, all[i], #[trigger] listed(v)[k]);
                assert(f(listed(v)[k]));
            }
        }
    }
    if whole {
        assert(meaning::some_value(q, of, g) == g(v));
    } else {
        if meaning::some_value(q, of, g) {
            let k = choose|k: int| 0 <= k < listed(v).len() && g(#[trigger] listed(v)[k]);
            let i = choose|i: int|
                0 <= i < all.len() && one_has(q, #[trigger] all[i], listed(v)[k]);
            assert(found(q, of, all[i]));
        }
        if exists|i: int| 0 <= i < all.len() && found(q, of, #[trigger] all[i]) {
            let i = choose|i: int| 0 <= i < all.len() && found(q, of, #[trigger] all[i]);
            let k = choose|k: int|
                0 <= k < listed(v).len() && one_has(q, all[i], #[trigger] listed(v)[k]);
            assert(g(listed(v)[k]));
        }
    }
}

// ---- One comparison
/// A comparison that reads both sides as text is one of their texts.
proof fn lemma_compare_texts(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    a: Value,
    b: Value,
)
    requires
        p.convert == Some(means::Choice::Set(As::Str)),
        p.op is Eq || p.op is Contains || p.op is Glob || p.op is Word,
    ensures
        compare(e, tokenizers, p, a, b) is True == (as_text(a) matches Some(s) && as_text(
            b,
        ) matches Some(x) && (if p.op is Eq {
            fold(taken(e, p.case), s) == fold(taken(e, p.case), x)
        } else {
            opentide_semantics::test::on_texts(e, tokenizers, p.op, taken(e, p.case), s, x) is True
        })),
{
    hide(fold);
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    assert(as_text(one(a)) == as_text(a));
    assert(as_text(one(b)) == as_text(b));
}

/// Equality after a conversion is what [`meaning::equal_as`] says.
proof fn lemma_compare_equal(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    a: Value,
    b: Value,
    to: As,
)
    requires
        p.op is Eq,
        taken(e, p.case) == Case::Exact,
        p.convert == Some(means::Choice::Set(to)),
    ensures
        compare(e, tokenizers, p, a, b) is True == meaning::equal_as(to, a, b),
{
    assert forall|x: Value| #[trigger]
        opentide_semantics::value::key(opentide_semantics::test::folded(Case::Exact, x))
            == opentide_semantics::value::key(x) by {
        lemma_one_is_the_same_key(x);
    }
}

/// The words of a test, cut as the module names it, are those of the meaning.
proof fn lemma_has_words(tokenizers: Map<Text, Text>, by: Cut, case: Case, s: Text, x: Text)
    requires
        declared(tokenizers),
    ensures
        has_word(tokenizers, cut_name(by), WordPart::AllWords, fold(case, s), fold(case, x))
            == meaning::has_words(by, case, s, x),
{
    hide(fold);
    let name = meaning::word_of(by);
    let alone = Map::<Text, Text>::empty().insert(name, name);
    assert(tokenizers.contains_pair(cut_name(by), name));
    assert forall|t: Text| #[trigger]
        opentide_semantics::text::words(tokenizers, cut_name(by), t)
            == opentide_semantics::text::words(alone, name, t) by {
        assert(alone.contains_key(name) && alone[name] == name);
    }
}

/// A test that a pattern is matched asks what its characters say.
proof fn lemma_compare_glob(
    e: Env,
    tokenizers: Map<Text, Text>,
    p: means::Test,
    a: Value,
    written: Text,
    pattern: Seq<Glyph>,
    case: Case,
)
    requires
        p.convert == Some(means::Choice::Set(As::Str)),
        p.op matches means::Op::Glob(wildcards) && taken(e, wildcards) == Wildcards::StarMark,
        taken(e, p.case) == case,
        writes(written, pattern),
    ensures
        compare(e, tokenizers, p, a, Value::Str(written)) is True == (as_text(a) matches Some(s)
            && meaning::like(case, s, pattern)),
{
    lemma_compare_texts(e, tokenizers, p, a, Value::Str(written));
    reveal(opentide_semantics::test::on_texts);
    assert(as_text(Value::Str(written)) == Some(written));
    assert(opentide_semantics::text::pieces(written, Wildcards::StarMark, case)
        == pattern.map_values(|g: Glyph| meaning::piece(g, case)));
}

/// Beside one value, one of them is the one there is.
proof fn lemma_beside_alone(w: World, p: means::Test, a: Value, b: Value)
    ensures
        beside_one(w, p, a, seq![b]) == (compare(w.env, w.module.tokenizers, p, a, b) is True),
{
    let of = seq![b];
    if compare(w.env, w.module.tokenizers, p, a, b) is True {
        assert(compare(w.env, w.module.tokenizers, p, a, of[0]) is True);
    }
}

// ---- A test of what is sought
/// What parts the words of a field, where the environment says which.
pub open spec fn field_cut(e: Env) -> Cut {
    cut_of(!second(e, open_name("field_words"@)))
}

/// Whether a test asks a value for what is sought.
pub open spec fn reads_as(t: means::Test, e: Env, what: Sought) -> bool {
    match what {
        Sought::Words(s) => words_test(t, e, field_cut(e), case_in(e, is_foreign(s@))),
        Sought::Text(_) => t.op is Eq && taken(e, t.case) == Case::Exact && t.convert == Some(
            means::Choice::Set(As::Str),
        ),
        Sought::Part(_) => t.op is Contains && taken(e, t.case) == Case::Exact && t.convert == Some(
            means::Choice::Set(As::Str),
        ),
        Sought::Number(_) => t.op is Eq && taken(e, t.case) == Case::Exact && t.convert == Some(
            means::Choice::Set(As::Number),
        ),
        Sought::Bool(_) => t.op is Eq && taken(e, t.case) == Case::Exact && t.convert == Some(
            means::Choice::Set(As::Bool),
        ),
        Sought::Address(_) => t.op is Eq && taken(e, t.case) == Case::Exact && t.convert == Some(
            means::Choice::Set(As::Ip),
        ),
    }
}

/// Whether a test asks for all the words of a text, cut one way.
pub open spec fn words_test(t: means::Test, e: Env, by: Cut, case: Case) -> bool {
    &&& t.op matches means::Op::Word(tokenizer, part) && taken(e, part) == WordPart::AllWords
        && taken(e, tokenizer) == cut_name(by)
    &&& taken(e, t.case) == case
    &&& t.convert == Some(means::Choice::Set(As::Str))
}

/// The operator of words asks whether one text has the words of the other.
proof fn lemma_on_words(
    e: Env,
    tokenizers: Map<Text, Text>,
    op: means::Op,
    case: Case,
    s: Text,
    x: Text,
    name: Text,
)
    requires
        op matches means::Op::Word(tokenizer, part) && taken(e, part) == WordPart::AllWords
            && taken(e, tokenizer) == name,
    ensures
        opentide_semantics::test::on_texts(e, tokenizers, op, case, s, x) is True == has_word(
            tokenizers,
            name,
            WordPart::AllWords,
            fold(case, s),
            fold(case, x),
        ),
{
    hide(fold);
    hide(has_word);
    reveal(opentide_semantics::test::on_texts);
}

/// What a test of words holds for.
proof fn lemma_words(
    e: Env,
    tokenizers: Map<Text, Text>,
    t: means::Test,
    a: Value,
    b: Value,
    by: Cut,
    case: Case,
)
    requires
        words_test(t, e, by, case),
        declared(tokenizers),
    ensures
        compare(e, tokenizers, t, a, b) is True == (as_text(a) matches Some(x) && as_text(
            b,
        ) matches Some(s) && meaning::has_words(by, case, x, s)),
{
    hide(fold);
    hide(has_word);
    hide(meaning::has_words);
    hide(opentide_semantics::test::on_texts);
    lemma_compare_texts(e, tokenizers, t, a, b);
    if let (Some(x), Some(s)) = (as_text(a), as_text(b)) {
        lemma_on_words(e, tokenizers, t.op, case, x, s, cut_name(by));
        lemma_has_words(tokenizers, by, case, x, s);
    }
}

/// A test that reads a value as what is sought holds where the value has it.
proof fn lemma_asked(w: World, q: Asked, t: means::Test, what: Sought, a: Value)
    requires
        q.env == w.env,
        declared(w.module.tokenizers),
        reads_as(t, w.env, what),
    ensures
        compare(w.env, w.module.tokenizers, t, a, sought_value(what)) is True == one_has(
            q,
            what,
            a,
        ),
{
    let (e, own) = (w.env, w.module.tokenizers);
    let b = sought_value(what);
    match what {
        Sought::Words(s) => {
            assert(field_cut(e) == meaning::field_words(q));
            assert(case_in(e, is_foreign(s@)) == meaning::folding(q, s@));
            assert(as_text(b) == Some(s@));
            lemma_words(e, own, t, a, b, meaning::field_words(q), meaning::folding(q, s@));
        },
        Sought::Text(s) => {
            assert(as_text(b) == Some(s@));
            lemma_compare_texts(e, own, t, a, b);
        },
        Sought::Part(s) => {
            assert(as_text(b) == Some(s@));
            lemma_compare_texts(e, own, t, a, b);
            reveal(opentide_semantics::test::on_texts);
        },
        Sought::Number(_) => {
            lemma_compare_equal(e, own, t, a, b, As::Number);
        },
        Sought::Bool(_) => {
            lemma_compare_equal(e, own, t, a, b, As::Bool);
        },
        Sought::Address(_) => {
            lemma_compare_equal(e, own, t, a, b, As::Ip);
        },
    }
}

// ---- Words
/// Some word of a text is as a pattern says where a match of the word pattern is.
proof fn lemma_word_like(
    by: Cut,
    case: Case,
    s: Text,
    pattern: Seq<Glyph>,
    is: spec_fn(Text) -> bool,
)
    requires
        forall|x: Text| #[trigger] is(x) == meaning::like(case, x, pattern),
    ensures
        meaning::word_like(by, case, s, pattern) == some_re2(meaning::word_of(by), s, is),
{
    let name = meaning::word_of(by);
    let found = re2_matches(name, s);
    lemma_re2_texts(name, s);
    if meaning::word_like(by, case, s, pattern) {
        let i = choose|i: int|
            0 <= i < found.len() && ((#[trigger] found[i]) matches Value::Str(word)
                && meaning::like(case, word, pattern));
        assert(is(found[i]->Str_0));
    }
    if some_re2(name, s, is) {
        let k = choose|k: int| 0 <= k < found.len() && is((#[trigger] found[k])->Str_0);
        assert(found[k] is Str);
    }
}

/// The words of a field have one that is as a pattern says where the meaning
/// has one.
proof fn lemma_worded(
    q: Asked,
    of: Named,
    by: Cut,
    case: Case,
    pattern: Seq<Glyph>,
    is: spec_fn(Text) -> bool,
)
    requires
        forall|x: Text| #[trigger] is(x) == meaning::like(case, x, pattern),
    ensures
        has_text(words_value(q, of, by), is) == worded_like(q, of, by, case, pattern),
{
    let name = meaning::word_of(by);
    let v = meaning::value_of(q, of);
    let inner = |s: Text| some_re2(name, s, is);
    let like = |s: Text| meaning::word_like(by, case, s, pattern);
    assert forall|s: Text| #[trigger] like(s) == inner(s) by {
        lemma_word_like(by, case, s, pattern, is);
    }
    lemma_text_same(q, of, |s: Text| meaning::word_like(by, case, s, pattern), inner);
    match of.unsaid {
        Some(name) => {
            lemma_one_is_settled(meaning::unsaid_value(q.env, name, q.row));
        },
        None => {
            lemma_one_is_settled(opentide_semantics::value::column(Value::Map(q.row), of.name));
            if let Some((_, name)) = of.other {
                lemma_one_is_settled(opentide_semantics::value::column(Value::Map(q.row), name));
            }
        },
    }
    assert(one(v) == v);
    lemma_some_re2(name, v, is);
    if of.holds is List && other(q, "list_elements"@) {
        if v is List {
            assert(as_text(v) is None);
            assert(listed(one(Value::Missing)) =~= seq![Value::Missing]);
        } else {
            assert(listed(v) =~= seq![v]);
            assert(all_re2(name, v) == own_re2(name, v));
            if has_text(v, inner) {
                let i = choose|i: int|
                    0 <= i < listed(one(v)).len() && (as_text(
                        #[trigger] listed(one(v))[i],
                    ) matches Some(s) && inner(s));
                assert(listed(one(v))[i] == v);
            }
            if as_text(v) matches Some(s) && inner(s) {
                assert(listed(one(v))[0] == v);
            }
        }
    }
}

/// A pattern as `meaning` reads one has no wildcard but the two.
proof fn lemma_glyphs_proper(s: Text)
    ensures
        proper(meaning::glyphs(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let (first, rest) = if s[0] == '\\' && s.len() > 1 && meaning::punctuation(s[1]) {
            (Glyph::Plain(s[1]), s.skip(2))
        } else if s[0] == '*' || s[0] == '?' {
            (Glyph::Wild(s[0]), s.skip(1))
        } else {
            (Glyph::Plain(s[0]), s.skip(1))
        };
        lemma_glyphs_proper(rest);
        let all = meaning::glyphs(s);
        assert(all == seq![first] + meaning::glyphs(rest));
        assert forall|i: int| 0 <= i < all.len() implies ((#[trigger] all[i]) matches Glyph::Wild(c)
            ==> c == '*' || c == '?') by {
            if i > 0 {
                assert(all[i] == meaning::glyphs(rest)[i - 1]);
            }
        }
    }
}

// ---- The row
/// The values of the event are listed as they are, and each has a text.
proof fn lemma_row_values(q: Asked)
    ensures
        listed(one(row_value(q))) == meaning::all_values(q),
        forall|i: int|
            0 <= i < meaning::all_values(q).len() ==> (as_text(
                #[trigger] meaning::all_values(q)[i],
            )) is Some && !(meaning::all_values(q)[i] is List),
{
    let row = Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0)));
    lemma_leaves_are_flat(row);
    lemma_leaves_have_text(row);
    lemma_flat(leaves(row));
    assert(meaning::all_values(q) == leaves(row));
}

/// Some value of the event has a text that is so.
proof fn lemma_row_has(q: Asked, is: spec_fn(Text) -> bool)
    ensures
        has_text(row_value(q), is) == meaning::anywhere_in_event(q, is),
{
    lemma_row_values(q);
    let all = meaning::all_values(q);
    if has_text(row_value(q), is) {
        let i = choose|i: int|
            0 <= i < listed(one(row_value(q))).len() && (as_text(
                #[trigger] listed(one(row_value(q)))[i],
            ) matches Some(s) && is(s));
        assert(as_text(all[i]) matches Some(s) && is(s));
    }
    if meaning::anywhere_in_event(q, is) {
        let i = choose|i: int|
            0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && is(s));
        assert(as_text(listed(one(row_value(q)))[i]) matches Some(s) && is(s));
    }
}

/// What a test of the row's values beside one tells, where the comparison is
/// one of texts.
proof fn lemma_row_beside(w: World, q: Asked, p: means::Test, b: Value, is: spec_fn(Text) -> bool)
    requires
        forall|a: Value| #[trigger]
            compare(w.env, w.module.tokenizers, p, a, b) is True == (as_text(a) matches Some(s)
                && is(s)),
    ensures
        (exists|i: int|
            0 <= i < listed(one(row_value(q))).len() && beside_one(
                w,
                p,
                #[trigger] listed(one(row_value(q)))[i],
                seq![b],
            )) == meaning::anywhere_in_event(q, is),
{
    let all = listed(one(row_value(q)));
    assert forall|a: Value| #[trigger]
        beside_one(w, p, a, seq![b]) == (as_text(a) matches Some(s) && is(s)) by {
        lemma_beside_alone(w, p, a, b);
    }
    lemma_row_has(q, is);
    if exists|i: int| 0 <= i < all.len() && beside_one(w, p, #[trigger] all[i], seq![b]) {
        let i = choose|i: int| 0 <= i < all.len() && beside_one(w, p, #[trigger] all[i], seq![b]);
        assert(as_text(listed(one(row_value(q)))[i]) matches Some(s) && is(s));
    }
    if has_text(row_value(q), is) {
        let i = choose|i: int|
            0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && is(s));
        assert(beside_one(w, p, all[i], seq![b]));
    }
}

/// What the capture writes, one option after the other, is a call that gives
/// every match.
proof fn lemma_captures(parts: Seq<formal::Json>, given: Seq<Term>, pattern: Text, lists: bool)
    requires
        parts.len() == 6,
        parts[0] == call_json("capture"@, each(given)),
        put_in(parts[0], "pattern"@, formal::Json::Str(pattern), parts[1]),
        put_in(parts[1], "dialect"@, formal::Json::Str("re2"@), parts[2]),
        put_in(parts[2], "case"@, formal::Json::Str("exact"@), parts[3]),
        put_in(parts[3], "all"@, formal::Json::Bool(true), parts[4]),
        if lists {
            put_in(parts[4], "lists"@, formal::Json::Str("each"@), parts[5])
        } else {
            parts[5] == parts[4]
        },
    ensures
        is_call(parts[5], "capture"@, given, lists),
        writes_every_re2(parts[5], pattern),
{
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("pattern");
    reveal_strlit("dialect");
    reveal_strlit("case");
    reveal_strlit("all");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("flags");
    reveal_strlit("group");
    reveal_strlit("no_match");
    reveal_strlit("max");
    let all = parts[0]->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
}

} // verus!
/// The pattern of one word of a field, of the two that the guide may mean.
#[verus_spec(r =>
    ensures
        r@ == meaning::word_of(cut_of(joined)),
)]
const fn field_word(joined: bool) -> &'static str {
    if joined {
        r"[^\x00-\x2c\x2e\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+"
    } else {
        r"[^\x00-\x2f\x3a-\x40\x5b-\x60\x7b-\x7f]+"
    }
}

/// The pattern of a word of free text where `_` is part of one.
#[verus_spec(r =>
    ensures
        r@ == meaning::word_of(Cut::Underscore),
)]
const fn underscored_word() -> &'static str {
    r"[^\x00-\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+"
}

/// The case that a match ignores, of a value with a letter outside ASCII or not.
#[verus_spec(r =>
    ensures
        forall|c: means::Choice<Case>| #![trigger folds(c, unicode)]
            form::option::<Case>(r.formal()) == Some(c) ==> folds(c, unicode),
)]
fn folding(unicode: bool) -> Choice<Case> {
    if unicode {
        let why = unknown("folding");
        let r = Choice::open(&why, Case::Simple, Case::Ascii);
        proof! {
            Case::Simple.lemma_reads();
            Case::Ascii.lemma_reads();
            assert forall|c: means::Choice<Case>| #![trigger folds(c, unicode)]
                form::option::<Case>(r.formal()) == Some(c) implies folds(c, unicode) by {
                lemma_open_option(why, Case::Simple, Case::Ascii, c);
                assert forall|e: Env| #[trigger] taken(e, c) == case_in(e, unicode) by {
                    assert(why.name() == open_name("folding"@));
                }
            }
        }
        r
    } else {
        let r = Choice::of(Case::Simple);
        proof! {
            Case::Simple.lemma_reads();
            assert forall|c: means::Choice<Case>| #![trigger folds(c, unicode)]
                form::option::<Case>(r.formal()) == Some(c) implies folds(c, unicode) by {
                assert(c == means::Choice::Set(Case::Simple));
            }
        }
        r
    }
}

/// An operator on the words of both sides: all of them, cut by one of two
/// tokenizers that the module declares.
#[verus_spec(r =>
    ensures
        forall|t: means::Test, e: Env| #![trigger op_says(r, t.op), second(e, open_name(name@))]
            asks_so(t, r, Some(As::Str)) ==> (t.op matches means::Op::Word(tokenizer, part)
                && taken(e, part) == WordPart::AllWords
                && taken(e, tokenizer) == if second(e, open_name(name@)) { other_one@ } else { one@ }),
        forall|t: means::Test| #[trigger] asks_so(t, r, Some(As::Str)) ==> form::option::<Case>(case.formal()) == Some(t.case),
)]
fn words_op(case: Choice<Case>, name: &str, one: &'static str, other_one: &'static str) -> Op {
    let why = unknown(name);
    let tokenizer = Choice::open(&why, one, other_one);
    proof_decl! { let ghost (written, cut) = (tokenizer, case); }
    let r = Op::Word(case, tokenizer, WordPart::AllWords);
    proof! {
        WordPart::AllWords.lemma_reads();
        assert forall|t: means::Test, e: Env| #![trigger op_says(r, t.op), second(e, open_name(name@))]
            asks_so(t, r, Some(As::Str)) implies (t.op matches means::Op::Word(tokenizer, part)
                && taken(e, part) == WordPart::AllWords
                && taken(e, tokenizer) == if second(e, open_name(name@)) { other_one@ } else { one@ }) by {
            let said = t.op->Word_0;
            lemma_open_name(why, one@, other_one@, said);
        }
    }
    r
}

/// The operator that a whole text is as a pattern says.
#[verus_spec(r =>
    ensures
        forall|t: means::Test, e: Env| #![trigger op_says(r, t.op), case_in(e, unicode)]
            asks_so(t, r, Some(As::Str)) ==> (t.op matches means::Op::Glob(wildcards)
                && taken(e, wildcards) == Wildcards::StarMark
                && taken(e, t.case) == case_in(e, unicode)),
)]
fn glob_op(unicode: bool) -> Op {
    let case = folding(unicode);
    proof_decl! { let ghost written = case; }
    let r = Op::Glob(case, Wildcards::StarMark);
    proof! {
        Wildcards::StarMark.lemma_reads();
        assert forall|t: means::Test, e: Env| #![trigger op_says(r, t.op), case_in(e, unicode)]
            asks_so(t, r, Some(As::Str)) implies (t.op matches means::Op::Glob(wildcards)
                && taken(e, wildcards) == Wildcards::StarMark
                && taken(e, t.case) == case_in(e, unicode)) by {
            assert(t.op is Glob);
            assert(t.op->Glob_0 == means::Choice::Set(Wildcards::StarMark));
            assert(form::option::<Case>(written.formal()) == Some(t.case));
            assert(folds(t.case, unicode));
        }
    }
    r
}

/// The operator that asks for what is sought, and what both sides are read as.
#[verus_spec(r =>
    ensures
        forall|t: means::Test, e: Env, b: Sought| #![trigger asks_so(t, r.0, r.1), reads_as(t, e, b)]
            asks_so(t, r.0, r.1) && alike(*what, b) ==> reads_as(t, e, b),
)]
fn asked(what: &Sought) -> (Op, Option<As>) {
    match what {
        Sought::Words(s) => {
            let unicode = foreign(s);
            let case = folding(unicode);
            proof_decl! { let ghost folded = case; }
            let op = words_op(case, "field_words", "exabeam_joined", "exabeam_split");
            proof! {
                assert forall|t: means::Test, e: Env, b: Sought| #![trigger asks_so(t, op, Some(As::Str)), reads_as(t, e, b)]
                    asks_so(t, op, Some(As::Str)) && alike(*what, b) implies reads_as(t, e, b) by {
                    assert(form::option::<Case>(folded.formal()) == Some(t.case));
                    assert(folds(t.case, unicode));
                    reveal_strlit("exabeam_joined");
                    reveal_strlit("exabeam_split");
                    if let Sought::Words(of) = b {
                        assert(is_foreign(of@) == unicode);
                    }
                }
            }
            (op, Some(As::Str))
        }
        Sought::Text(_) => {
            let op = Op::Eq(Some(Choice::of(Case::Exact)));
            proof! { Case::Exact.lemma_reads(); }
            (op, Some(As::Str))
        }
        Sought::Part(_) => {
            let op = Op::Contains(Choice::of(Case::Exact));
            proof! { Case::Exact.lemma_reads(); }
            (op, Some(As::Str))
        }
        Sought::Number(_) => (Op::Eq(None), Some(As::Number)),
        Sought::Bool(_) => (Op::Eq(None), Some(As::Bool)),
        Sought::Address(_) => (Op::Eq(None), Some(As::Ip)),
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A text as a term.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)),
    )]
    fn text(&self, of: &str, at: ByteSpan) -> Term {
        let written = Term::text(of);
        let r = crate::placed::plain_term(self.s, written, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(of@)) by {
                lemma_text_worth(w, r, s, of@);
            }
        }
        r
    }

    /// What a test is given for one that is sought.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, sought_value(*what)),
    )]
    fn asking(&self, what: &Sought, at: ByteSpan) -> Term {
        let constant = match what {
            Sought::Words(s) | Sought::Text(s) | Sought::Part(s) | Sought::Address(s) => {
                return self.text(s, at);
            }
            Sought::Number(n) => n.constant(),
            Sought::Bool(b) => Constant::Bool(*b),
        };
        proof_decl! { let ghost written = constant; }
        let made = Term::constant(constant);
        let r = term(self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, sought_value(*what)) by {
                lemma_constant_worth(w, written, r, s);
            }
        }
        r
    }

    /// Whether a field has one of some values that are asked for alike.
    #[verus_spec(r =>
        requires
            all@.len() > 0,
            forall|i: int| 0 <= i < all@.len() ==> alike(all@[0], #[trigger] all@[i]),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, exists|i: int| 0 <= i < all@.len() && found(q, of.means(), #[trigger] all@[i])),
    )]
    pub fn has_one(&self, of: &Column, all: &[Sought], at: ByteSpan) -> Predicate {
        let mut values: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                values@.len() == i,
                forall|w: World, s: Scope, k: int| #![trigger worth(w, values@[k], s, sought_value(all@[k]))]
                    0 <= k < i ==> worth(w, values@[k], s, sought_value(all@[k])),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let value = self.asking(&all[i], at);
            proof_decl! { let ghost (before, new) = (values@, value); }
            values.push(value);
            proof! {
                assert forall|w: World, s: Scope, k: int| #![trigger worth(w, values@[k], s, sought_value(all@[k]))]
                    0 <= k < i + 1 implies worth(w, values@[k], s, sought_value(all@[k])) by {
                    if k < i {
                        assert(values@[k] == before[k]);
                        assert(worth(w, before[k], s, sought_value(all@[k])));
                    } else {
                        assert(values@[k] == new);
                    }
                }
            }
            i += 1;
        }
        let (op, to) = asked(&all[0]);
        proof_decl! { let ghost (given, written) = (values@, op); }
        let r = self.test(of, op, to, values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, exists|i: int| 0 <= i < all@.len() && found(q, of.means(), #[trigger] all@[i])) by {
                let holds = exists|i: int| 0 <= i < all@.len() && found(q, of.means(), #[trigger] all@[i]);
                let vs = all@.map_values(|one: Sought| sought_value(one));
                assert(each_worth(w, given, s, vs)) by {
                    assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], s, vs[k]) && !(one(vs[k]) is List) by {
                        assert(worth(w, given[k], s, sought_value(all@[k])));
                    }
                }
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    assert(asks_so(t, written, to));
                    let beside = |v: Value| beside_one(w, t, v, vs);
                    assert(true_when(w, r, s, meaning::some_value(q, of.means(), |v: Value| beside_one(w, t, v, vs))));
                    lemma_some_same(q, of.means(), beside, |v: Value| beside_one(w, t, v, vs));
                    assert forall|v: Value| #[trigger] beside(v) == (exists|k: int| 0 <= k < all@.len() && one_has(q, #[trigger] all@[k], v)) by {
                        assert forall|k: int| 0 <= k < all@.len() implies (compare(w.env, w.module.tokenizers, t, v, #[trigger] vs[k]) is True) == one_has(q, all@[k], v) by {
                            assert(alike(all@[0], all@[k]));
                            assert(reads_as(t, w.env, all@[k]));
                            lemma_asked(w, q, t, all@[k], v);
                        }
                        if beside(v) {
                            let k = choose|k: int| 0 <= k < vs.len() && compare(w.env, w.module.tokenizers, t, v, #[trigger] vs[k]) is True;
                            assert(one_has(q, all@[k], v));
                        }
                        if exists|k: int| 0 <= k < all@.len() && one_has(q, #[trigger] all@[k], v) {
                            let k = choose|k: int| 0 <= k < all@.len() && one_has(q, #[trigger] all@[k], v);
                            assert(compare(w.env, w.module.tokenizers, t, v, vs[k]) is True);
                        }
                    }
                    lemma_one_of_found(q, of.means(), all@, beside);
                }
            }
        }
        r
    }

    /// The same of one value.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, found(q, of.means(), what)),
    )]
    pub fn has(&self, of: &Column, what: Sought, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost sought = what; }
        let all = vec![what];
        let r = self.has_one(of, all.as_slice(), at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, found(q, of.means(), sought)) by {
                let of_one = seq![sought];
                assert(all@ =~= of_one);
                if found(q, of.means(), sought) {
                    assert(found(q, of.means(), of_one[0]));
                }
                assert((exists|i: int| 0 <= i < of_one.len() && found(q, of.means(), #[trigger] of_one[i])) == found(q, of.means(), sought));
            }
        }
        r
    }

    /// Whether it has the value of the `FOREACH`: its whole text, or its words.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && q.each is Some ==> true_when(w, r, s,
                as_text(value_given(q)) matches Some(text) && if whole { meaning::is_text(q, of.means(), text) } else { meaning::is_word_match_of(q, of.means(), Case::Simple, text) }),
    )]
    pub fn has_given(&self, of: &Column, whole: bool, at: ByteSpan) -> Predicate {
        let value = self.given(at);
        let case = Choice::of(Case::Simple);
        proof_decl! { let ghost folded = case; }
        let op = if whole {
            Op::Eq(Some(Choice::of(Case::Exact)))
        } else {
            words_op(case, "field_words", "exabeam_joined", "exabeam_split")
        };
        proof_decl! { let ghost written = op; }
        let values = vec![value];
        proof_decl! { let ghost given = values@; }
        let r = self.test(of, op, Some(As::Str), values, at);
        proof! {
            Case::Exact.lemma_reads();
            Case::Simple.lemma_reads();
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && q.each is Some implies true_when(w, r, s,
                as_text(value_given(q)) matches Some(text) && if whole { meaning::is_text(q, of.means(), text) } else { meaning::is_word_match_of(q, of.means(), Case::Simple, text) }) by {
                let holds = as_text(value_given(q)) matches Some(text) && if whole { meaning::is_text(q, of.means(), text) } else { meaning::is_word_match_of(q, of.means(), Case::Simple, text) };
                let b = value_given(q);
                let vs = seq![b];
                assert(each_worth(w, given, s, vs)) by {
                    assert(given =~= seq![value]);
                    assert(worth(w, value, s, b));
                }
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    let (e, own) = (w.env, w.module.tokenizers);
                    assert(asks_so(t, written, Some(As::Str)));
                    assert(true_when(w, r, s, meaning::some_value(q, of.means(), |v: Value| beside_one(w, t, v, vs))));
                    let beside = |v: Value| beside_one(w, t, v, vs);
                    lemma_some_same(q, of.means(), beside, |v: Value| beside_one(w, t, v, vs));
                    let by = meaning::field_words(q);
                    let is = |v: Value| as_text(b) matches Some(text) && as_text(v) matches Some(x) && if whole { x == text } else { meaning::has_words(by, Case::Simple, x, text) };
                    if !whole {
                        assert(field_cut(e) == by);
                        assert(form::option::<Case>(folded.formal()) == Some(t.case));
                        assert(words_test(t, e, by, Case::Simple)) by {
                            reveal_strlit("exabeam_joined");
                            reveal_strlit("exabeam_split");
                        }
                    }
                    assert forall|v: Value| #[trigger] beside(v) == is(v) by {
                        lemma_beside_alone(w, t, v, b);
                        if whole {
                            lemma_compare_texts(e, own, t, v, b);
                        } else {
                            lemma_words(e, own, t, v, b, by, Case::Simple);
                        }
                    }
                    lemma_some_same(q, of.means(), beside, is);
                    match as_text(b) {
                        Some(text) => {
                            if whole {
                                lemma_some_text(q, of.means(), |x: Text| x == text, is);
                            } else {
                                let words = |x: Text| meaning::has_words(by, Case::Simple, x, text);
                                lemma_text_same(q, of.means(), words, |x: Text| meaning::has_words(meaning::field_words(q), Case::Simple, x, text));
                                lemma_some_text(q, of.means(), words, is);
                            }
                        }
                        None => {
                            assert(!meaning::some_value(q, of.means(), is));
                        }
                    }
                }
            }
        }
        r
    }

    /// Every match of a pattern of RE2 in what a term gives: in each of its
    /// values where `lists`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) ==> worth(w, r, s, if lists { all_re2(word@, v) } else { own_re2(word@, v) }),
    )]
    fn matches(&self, of: Term, word: &str, lists: bool, at: ByteSpan) -> Term {
        let args = vec![of];
        proof_decl! { let ghost given = args@; }
        let mut made = Term::call("capture", args);
        proof_decl! { let ghost call = made.formal(); }
        made = made.with("pattern", word);
        proof_decl! { let ghost first = made.formal(); }
        made = made.with("dialect", "re2");
        proof_decl! { let ghost second_part = made.formal(); }
        made = made.with("case", "exact");
        proof_decl! { let ghost third = made.formal(); }
        made = made.with("all", true);
        proof_decl! { let ghost fourth = made.formal(); }
        if lists {
            made = made.with("lists", "each");
        }
        proof! {
            lemma_captures(seq![call, first, second_part, third, fourth, made.formal()], given, word@, lists);
        }
        let r = term(self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) implies worth(w, r, s, if lists { all_re2(word@, v) } else { own_re2(word@, v) }) by {
                let out = if lists { all_re2(word@, v) } else { own_re2(word@, v) };
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, out) by {
                    assert(says_term(made.formal(), x));
                    lemma_is_call(made.formal(), "capture"@, given, lists, x);
                    let f = x->Call_0;
                    let xs = x->Call_1;
                    lemma_every_re2(made.formal(), word@, f);
                    let values = seq![v];
                    assert forall|i: int| 0 <= i < xs.len() implies gives(w, #[trigger] xs[i], s, values[i]) by {
                        assert(each(given)->List_0[i] == given[i].formal());
                        assert(given[i] == of);
                    }
                    if lists {
                        lemma_each_re2(w.env, word@, v, values);
                    } else {
                        lemma_one_re2(w.env, word@, v, values);
                    }
                    lemma_call_gives(w, f, xs, lists, s, values, out);
                }
            }
        }
        r
    }

    /// The words of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, words_value(q, of.means(), cut_of(joined))),
    )]
    fn words_of(&self, of: &Column, joined: bool, at: ByteSpan) -> Term {
        let word = field_word(joined);
        let read = self.read(of, at);
        let every = self.matches(read, word, true, at);
        if !matches!(of.holds, Holds::List) {
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, every, s, words_value(q, of.means(), cut_of(joined))) by {
                    let v = meaning::value_of(q, of.means());
                    let own = choose|own: Value| #[trigger] worth(w, read, s, own) && one(own) == v;
                    lemma_one_is_settled(own);
                    assert(worth(w, every, s, all_re2(word@, own)));
                    assert(all_re2(word@, own) == all_re2(word@, v));
                }
            }
            return every;
        }
        // A list as one value: its text, which a list of several has none of.
        let again = self.read(of, at);
        let single = self.matches(again, word, false, at);
        let r = self.either_term("list_elements", every, single, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, words_value(q, of.means(), cut_of(joined))) by {
                let v = meaning::value_of(q, of.means());
                if other(q, "list_elements"@) {
                    let own = choose|own: Value| #[trigger] worth(w, again, s, own) && one(own) == v;
                    lemma_one_is_settled(own);
                    assert(worth(w, single, s, own_re2(word@, own)));
                    assert(as_text(own) == as_text(v));
                    assert(own_re2(word@, own) == own_re2(word@, v));
                } else {
                    let own = choose|own: Value| #[trigger] worth(w, read, s, own) && one(own) == v;
                    lemma_one_is_settled(own);
                    assert(worth(w, every, s, all_re2(word@, own)));
                    assert(all_re2(word@, own) == all_re2(word@, v));
                }
            }
        }
        r
    }

    /// A value with `*` or `?`, the words of a field being cut one way. `parted`
    /// says whether the pattern has a character that this way parts words at.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, g: Seq<Glyph>| #![trigger self.fits(q, w, s), writes(written@, g)]
                self.fits(q, w, s) && writes(written@, g) ==> true_when(w, r, s, if parted && other(q, "wildcard_across"@) {
                    whole_like(q, of.means(), case_in(q.env, unicode), g)
                } else {
                    worded_like(q, of.means(), cut_of(joined), case_in(q.env, unicode), g)
                }),
    )]
    fn wild_by(
        &self,
        of: &Column,
        written: &str,
        unicode: bool,
        joined: bool,
        parted: bool,
        at: ByteSpan,
    ) -> Predicate {
        let words = self.words_of(of, joined, at);
        let pattern = self.text(written, at);
        let op = glob_op(unicode);
        proof_decl! { let ghost asked_of_words = op; }
        let values = vec![pattern];
        proof_decl! { let ghost given = values@; }
        let test = self.test_of(words, op, Some(As::Str), values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, g: Seq<Glyph>| #![trigger self.fits(q, w, s), writes(written@, g)]
                self.fits(q, w, s) && writes(written@, g) implies true_when(w, test, s, worded_like(q, of.means(), cut_of(joined), case_in(q.env, unicode), g)) by {
                let case = case_in(q.env, unicode);
                let holds = worded_like(q, of.means(), cut_of(joined), case, g);
                let have = words_value(q, of.means(), cut_of(joined));
                let b = Value::Str(written@);
                let vs = seq![b];
                assert(each_worth(w, given, s, vs)) by {
                    assert(given =~= seq![pattern]);
                    assert(worth(w, pattern, s, b));
                }
                assert(worth(w, words, s, have));
                assert forall|x: means::Predicate| #[trigger] says(test.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    assert(asks_so(t, asked_of_words, Some(As::Str)));
                    let all = listed(one(have));
                    assert(true_when(w, test, s, exists|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs)));
                    let is = |x: Text| meaning::like(case, x, g);
                    assert forall|a: Value| #[trigger] beside_one(w, t, a, vs) == (as_text(a) matches Some(x) && is(x)) by {
                        assert(case_in(w.env, unicode) == case);
                        lemma_beside_alone(w, t, a, b);
                        lemma_compare_glob(w.env, w.module.tokenizers, t, a, written@, g, case);
                    }
                    lemma_worded(q, of.means(), cut_of(joined), case, g, is);
                    if exists|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs) {
                        let i = choose|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs);
                        assert(as_text(listed(one(have))[i]) matches Some(x) && is(x));
                    }
                    if has_text(have, is) {
                        let i = choose|i: int| 0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(x) && is(x));
                        assert(beside_one(w, t, all[i], vs));
                    }
                }
            }
        }
        if !parted {
            return test;
        }
        // A part with separators is no word: the whole value may be meant.
        let again = self.text(written, at);
        let op = glob_op(unicode);
        proof_decl! { let ghost asked_of_whole = op; }
        let values = vec![again];
        proof_decl! { let ghost given_whole = values@; }
        let whole = self.test(of, op, Some(As::Str), values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, g: Seq<Glyph>| #![trigger self.fits(q, w, s), writes(written@, g)]
                self.fits(q, w, s) && writes(written@, g) implies true_when(w, whole, s, whole_like(q, of.means(), case_in(q.env, unicode), g)) by {
                let case = case_in(q.env, unicode);
                let holds = whole_like(q, of.means(), case, g);
                let b = Value::Str(written@);
                let vs = seq![b];
                assert(each_worth(w, given_whole, s, vs)) by {
                    assert(given_whole =~= seq![again]);
                    assert(worth(w, again, s, b));
                }
                assert forall|x: means::Predicate| #[trigger] says(whole.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    assert(asks_so(t, asked_of_whole, Some(As::Str)));
                    assert(true_when(w, whole, s, meaning::some_value(q, of.means(), |v: Value| beside_one(w, t, v, vs))));
                    let beside = |v: Value| beside_one(w, t, v, vs);
                    lemma_some_same(q, of.means(), beside, |v: Value| beside_one(w, t, v, vs));
                    let is = |x: Text| meaning::like(case, x, g);
                    assert forall|a: Value| #[trigger] beside(a) == (as_text(a) matches Some(x) && is(x)) by {
                        assert(case_in(w.env, unicode) == case);
                        lemma_beside_alone(w, t, a, b);
                        lemma_compare_glob(w.env, w.module.tokenizers, t, a, written@, g, case);
                    }
                    lemma_text_same(q, of.means(), is, |s: Text| meaning::like(case, s, g));
                    lemma_some_text(q, of.means(), is, beside);
                }
            }
        }
        self.either("wildcard_across", test, whole, at)
    }

    /// A value with `*` or `?`.
    #[verus_spec(r =>
        requires
            value.reads(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_wildcard_match(q, of.means(), value.token@)),
    )]
    pub fn wildcard(&self, of: &Column, value: &Scalar, at: ByteSpan) -> Predicate {
        proof! { lemma_glyphs_proper(value.body@); }
        let unicode = foreign(&value.text);
        let written = pattern(value.glyphs.as_slice());
        let parted_joined = parted(value.glyphs.as_slice(), true);
        let as_joined = self.wild_by(of, &written, unicode, true, parted_joined, at);
        let parted_split = parted(value.glyphs.as_slice(), false);
        let as_split = self.wild_by(of, &written, unicode, false, parted_split, at);
        let r = self.either("field_words", as_joined, as_split, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_wildcard_match(q, of.means(), value.token@)) by {
                let g = value.glyphs@;
                assert(writes(written@, g));
                let case = case_in(q.env, unicode);
                assert(case == meaning::folding(q, meaning::text_of(value.token@)));
                let by = meaning::field_words(q);
                let joined = !other(q, "field_words"@);
                assert(by == cut_of(joined));
                let holds = if meaning::parted(g, by) && other(q, "wildcard_across"@) {
                    whole_like(q, of.means(), case, g)
                } else {
                    worded_like(q, of.means(), by, case, g)
                };
                lemma_text_same(q, of.means(), |s: Text| meaning::like(case, s, g), |s: Text| meaning::like(case, s, g));
                assert(holds == meaning::is_wildcard_match(q, of.means(), value.token@));
                if joined {
                    assert(true_when(w, as_joined, s, holds));
                } else {
                    assert(true_when(w, as_split, s, holds));
                }
            }
        }
        r
    }

    /// `null`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, !there(meaning::value_of(q, of.means()))),
    )]
    pub fn null(&self, of: &Column, at: ByteSpan) -> Predicate {
        let read = self.read(of, at);
        if of.unsaid.is_none() {
            let has = present(self.s, read, at);
            let r = not(self.s, has, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, !there(meaning::value_of(q, of.means()))) by {
                    let v = meaning::value_of(q, of.means());
                    assert(worth(w, read, s, v));
                    assert(true_when(w, has, s, there(v)));
                }
            }
            return r;
        }
        // What no page describes may be a list of one value that is none, which
        // `present` takes for a value. Beside itself, as one value, it is none.
        let again = self.read(of, at);
        let values = vec![again];
        proof_decl! { let ghost given = values@; }
        let lists = Choice::of(Elements::Whole);
        let itself = self.compared(read, Op::Eq(None), None, values, lists, at);
        let r = not(self.s, itself, at);
        proof! {
            Elements::Whole.lemma_reads();
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, !there(meaning::value_of(q, of.means()))) by {
                let v = meaning::value_of(q, of.means());
                assert(true_when(w, itself, s, there(v))) by {
                    let a = choose|a: Value| #[trigger] worth(w, read, s, a) && one(a) == v;
                    let b = choose|b: Value| #[trigger] worth(w, again, s, b) && one(b) == v;
                    assert forall|x: means::Predicate| #[trigger] says(itself.formal(), x) implies tells(w, x, s, there(v)) by {
                        let t = x->Test_0;
                        let vs = seq![b];
                        assert(gives(w, t.test, s, a));
                        assert(t.values.len() == 1 && gives(w, t.values[0], s, b)) by {
                            assert(given =~= seq![again]);
                            assert(each(given)->List_0[0] == again.formal());
                        }
                        assert(taken(w.env, t.elements) == Elements::Whole);
                        lemma_held_tells(w, t, s, a, vs);
                        assert(hits(w, t, v, vs) == there(v)) by {
                            lemma_one_is_settled(a);
                            lemma_one_is_settled(b);
                            assert(taken(w.env, t.case) == Case::Exact);
                            assert((compare(w.env, w.module.tokenizers, t, v, b) is True) == there(v));
                            if there(v) {
                                assert(meets(w, t, v, vs[0]));
                            }
                        }
                    }
                }
            }
        }
        r
    }

    /// Every value of the event, as a term.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, row_value(q)),
    )]
    fn row(&self, at: ByteSpan) -> Term {
        let made = Term::row();
        let r = term(self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, row_value(q)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, row_value(q)) by {
                    assert(says_term(made.formal(), x));
                    lemma_row_gives(w, s);
                }
            }
        }
        r
    }

    /// Whether some value of the event has a text, comparing case.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::anywhere_in_event(q, |x: Text| contains(x, text@))),
    )]
    fn anywhere_has(&self, text: &str, at: ByteSpan) -> Predicate {
        let row = self.row(at);
        let value = self.text(text, at);
        let op = Op::Contains(Choice::of(Case::Exact));
        proof_decl! { let ghost written = op; }
        let values = vec![value];
        proof_decl! { let ghost given = values@; }
        let r = self.test_of(row, op, Some(As::Str), values, at);
        proof! {
            Case::Exact.lemma_reads();
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::anywhere_in_event(q, |x: Text| contains(x, text@))) by {
                let is = |x: Text| contains(x, text@);
                let holds = meaning::anywhere_in_event(q, is);
                let b = Value::Str(text@);
                let vs = seq![b];
                assert(each_worth(w, given, s, vs)) by {
                    assert(given =~= seq![value]);
                    assert(worth(w, value, s, b));
                }
                assert(worth(w, row, s, row_value(q)));
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    assert(asks_so(t, written, Some(As::Str)));
                    let all = listed(one(row_value(q)));
                    assert(true_when(w, r, s, exists|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs)));
                    assert forall|a: Value| #[trigger] compare(w.env, w.module.tokenizers, t, a, b) is True == (as_text(a) matches Some(x) && is(x)) by {
                        lemma_compare_texts(w.env, w.module.tokenizers, t, a, b);
                        reveal(opentide_semantics::test::on_texts);
                        assert(as_text(b) == Some(text@));
                    }
                    lemma_row_beside(w, q, t, b, is);
                }
            }
        }
        r
    }

    /// Whether some word of the event is as a pattern says, its words being cut
    /// one way.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, g: Seq<Glyph>, by: Cut| #![trigger self.fits(q, w, s), writes(written@, g), meaning::word_of(by)]
                self.fits(q, w, s) && writes(written@, g) && word@ == meaning::word_of(by) ==> true_when(w, r, s,
                    meaning::anywhere_in_event(q, |x: Text| meaning::word_like(by, case_in(q.env, unicode), x, g))),
    )]
    fn anywhere_like(&self, word: &str, written: &str, unicode: bool, at: ByteSpan) -> Predicate {
        let row = self.row(at);
        let words = self.matches(row, word, true, at);
        let pattern = self.text(written, at);
        let op = glob_op(unicode);
        proof_decl! { let ghost asked_of = op; }
        let values = vec![pattern];
        proof_decl! { let ghost given = values@; }
        let r = self.test_of(words, op, Some(As::Str), values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, g: Seq<Glyph>, by: Cut| #![trigger self.fits(q, w, s), writes(written@, g), meaning::word_of(by)]
                self.fits(q, w, s) && writes(written@, g) && word@ == meaning::word_of(by) implies true_when(w, r, s,
                    meaning::anywhere_in_event(q, |x: Text| meaning::word_like(by, case_in(q.env, unicode), x, g))) by {
                let case = case_in(q.env, unicode);
                let like = |x: Text| meaning::word_like(by, case, x, g);
                let holds = meaning::anywhere_in_event(q, like);
                let have = all_re2(word@, row_value(q));
                let b = Value::Str(written@);
                let vs = seq![b];
                assert(each_worth(w, given, s, vs)) by {
                    assert(given =~= seq![pattern]);
                    assert(worth(w, pattern, s, b));
                }
                assert(worth(w, row, s, row_value(q)));
                assert(worth(w, words, s, have));
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    assert(asks_so(t, asked_of, Some(As::Str)));
                    let all = listed(one(have));
                    assert(true_when(w, r, s, exists|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs)));
                    let is = |x: Text| meaning::like(case, x, g);
                    assert forall|a: Value| #[trigger] beside_one(w, t, a, vs) == (as_text(a) matches Some(x) && is(x)) by {
                        assert(case_in(w.env, unicode) == case);
                        lemma_beside_alone(w, t, a, b);
                        lemma_compare_glob(w.env, w.module.tokenizers, t, a, written@, g, case);
                    }
                    let inner = |x: Text| some_re2(word@, x, is);
                    lemma_some_re2(word@, row_value(q), is);
                    lemma_row_has(q, inner);
                    assert forall|x: Text| #[trigger] inner(x) == like(x) by {
                        lemma_word_like(by, case, x, g, is);
                    }
                    assert(inner =~= like);
                    if exists|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs) {
                        let i = choose|i: int| 0 <= i < all.len() && beside_one(w, t, #[trigger] all[i], vs);
                        assert(as_text(listed(one(have))[i]) matches Some(x) && is(x));
                    }
                    if has_text(have, is) {
                        let i = choose|i: int| 0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(x) && is(x));
                        assert(beside_one(w, t, all[i], vs));
                    }
                }
            }
        }
        r
    }

    /// The event as one text.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, Value::Str(meaning::event_text(q))),
    )]
    fn event_text(&self, at: ByteSpan) -> Term {
        let row = self.row(at);
        let space = self.text(" ", at);
        let args = vec![row, space];
        proof_decl! { let ghost arguments = args@; }
        let made = Term::call("join", args);
        let r = term(self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, Value::Str(meaning::event_text(q))) by {
                let all = meaning::all_values(q);
                let as_one = Value::Str(meaning::event_text(q));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, as_one) by {
                    assert(says_term(made.formal(), x));
                    let f = x->Call_0;
                    let xs = x->Call_1;
                    lemma_plain_names("join"@, each(arguments), f);
                    let values = seq![row_value(q), Value::Str(" "@)];
                    assert(arguments =~= seq![row, space]);
                    assert(worth(w, row, s, row_value(q)));
                    assert(worth(w, space, s, Value::Str(" "@)));
                    assert(each(arguments)->List_0.len() == 2);
                    assert forall|i: int| 0 <= i < xs.len() implies gives(w, #[trigger] xs[i], s, values[i]) by {
                        assert(each(arguments)->List_0[i] == arguments[i].formal());
                    }
                    lemma_row_values(q);
                    lemma_join_texts(w.env, all, " "@, values);
                    assert(texts_of(all) =~= all.map_values(|v: Value| as_text(v)->0));
                    lemma_call_gives(w, f, xs, false, s, values, as_one);
                }
            }
        }
        r
    }

    /// Whether the words of a text are among those of the event, which is read
    /// as one text.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s,
                meaning::has_words(meaning::text_words(q), case_in(q.env, unicode), meaning::event_text(q), text@)),
    )]
    fn event_words(&self, text: &str, unicode: bool, at: ByteSpan) -> Predicate {
        let joined = self.event_text(at);
        let value = self.text(text, at);
        let case = folding(unicode);
        proof_decl! { let ghost folded = case; }
        let op = words_op(
            case,
            "text_underscore",
            "exabeam_split",
            "exabeam_underscore",
        );
        proof_decl! { let ghost written = op; }
        let values = vec![value];
        proof_decl! { let ghost given = values@; }
        let r = self.test_of(joined, op, Some(As::Str), values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s,
                meaning::has_words(meaning::text_words(q), case_in(q.env, unicode), meaning::event_text(q), text@)) by {
                let case = case_in(q.env, unicode);
                let by = meaning::text_words(q);
                let holds = meaning::has_words(by, case, meaning::event_text(q), text@);
                let as_one = Value::Str(meaning::event_text(q));
                assert(worth(w, joined, s, as_one));
                let b = Value::Str(text@);
                let vs = seq![b];
                assert(each_worth(w, given, s, vs)) by {
                    assert(given =~= seq![value]);
                    assert(worth(w, value, s, b));
                }
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    let (e, own) = (w.env, w.module.tokenizers);
                    assert(asks_so(t, written, Some(As::Str)));
                    let one_text = listed(one(as_one));
                    assert(one_text =~= seq![as_one]);
                    assert(true_when(w, r, s, exists|i: int| 0 <= i < one_text.len() && beside_one(w, t, #[trigger] one_text[i], vs)));
                    assert(op_says(written, t.op));
                    assert(second(e, open_name("text_underscore"@)) == other(q, "text_underscore"@));
                    assert(words_test(t, e, by, case)) by {
                        assert(form::option::<Case>(folded.formal()) == Some(t.case));
                        assert(folds(t.case, unicode));
                        reveal_strlit("exabeam_split");
                        reveal_strlit("exabeam_underscore");
                    }
                    lemma_beside_alone(w, t, as_one, b);
                    lemma_words(e, own, t, as_one, b, by, case);
                    if beside_one(w, t, as_one, vs) {
                        assert(beside_one(w, t, one_text[0], vs));
                    }
                }
            }
        }
        r
    }

    /// A value that stands alone.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::free(q, value@, at)),
    )]
    pub fn free(&self, value: &str, at: ByteSpan) -> Predicate {
        let scalar = Scalar::read(value);
        if let Some(keyword) = scalar.keyword() {
            let r = self.anywhere_has(&keyword, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::free(q, value@, at)) by {
                    let k = keyword@;
                    assert((|x: Text| contains(x, k)) =~= (|x: Text| contains(x, meaning::keyword(value@)->0)));
                }
            }
            return r;
        }
        if same(&scalar.body, "*") {
            return self.boxed("*", Why::Unsupported, at);
        }
        if scalar.part_keyword() {
            return self.boxed("`", Why::Unsupported, at);
        }
        let unicode = foreign(&scalar.text);
        if scalar.wild() {
            proof! { lemma_glyphs_proper(scalar.body@); }
            let written = pattern(scalar.glyphs.as_slice());
            let split = self.anywhere_like(field_word(false), &written, unicode, at);
            let under = self.anywhere_like(underscored_word(), &written, unicode, at);
            let r = self.either("text_underscore", split, under, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::free(q, value@, at)) by {
                    let g = scalar.glyphs@;
                    let case = case_in(q.env, unicode);
                    let by = meaning::text_words(q);
                    let holds = meaning::anywhere_in_event(q, |x: Text| meaning::word_like(by, case, x, g));
                    assert(writes(written@, g));
                    assert(case == meaning::folding(q, meaning::text_of(value@)));
                    assert((|x: Text| meaning::word_like(by, case, x, g)) =~= (|x: Text| meaning::word_like(meaning::text_words(q), meaning::folding(q, meaning::text_of(value@)), x, meaning::glyphs(meaning::body(value@)))));
                    assert(holds == meaning::free(q, value@, at));
                    if other(q, "text_underscore"@) {
                        assert(by == Cut::Underscore);
                        assert(true_when(w, under, s, meaning::anywhere_in_event(q, |x: Text| meaning::word_like(Cut::Underscore, case, x, g))));
                        assert((|x: Text| meaning::word_like(Cut::Underscore, case, x, g)) =~= (|x: Text| meaning::word_like(by, case, x, g)));
                    } else {
                        assert(by == Cut::Split);
                        assert(true_when(w, split, s, meaning::anywhere_in_event(q, |x: Text| meaning::word_like(Cut::Split, case, x, g))));
                        assert((|x: Text| meaning::word_like(Cut::Split, case, x, g)) =~= (|x: Text| meaning::word_like(by, case, x, g)));
                    }
                }
            }
            return r;
        }
        if wordless(&scalar.text) {
            let has = self.anywhere_has(&scalar.text, at);
            let nothing = literal(self.s, false, at);
            let r = self.either("no_words", has, nothing, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::free(q, value@, at)) by {
                    let k = scalar.text@;
                    let anywhere = meaning::anywhere_in_event(q, |x: Text| contains(x, k));
                    assert((|x: Text| contains(x, k)) =~= (|x: Text| contains(x, meaning::text_of(value@))));
                    assert(meaning::free(q, value@, at) == (!other(q, "no_words"@) && anywhere));
                    if other(q, "no_words"@) {
                        assert(true_when(w, nothing, s, false));
                    } else {
                        assert(true_when(w, has, s, anywhere));
                    }
                }
            }
            return r;
        }
        let r = self.event_words(&scalar.text, unicode, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::free(q, value@, at)) by {
                assert(case_in(q.env, unicode) == meaning::folding(q, meaning::text_of(value@)));
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_sought_is_read_as_its_kind() {
        let text = |of: &str| of.to_owned();
        assert!(matches!(
            asked(&Sought::Words(text("é"))),
            (Op::Word(..), Some(As::Str))
        ));
        assert!(matches!(
            asked(&Sought::Text(text("a"))),
            (Op::Eq(Some(_)), Some(As::Str))
        ));
        assert!(matches!(
            asked(&Sought::Part(text("a"))),
            (Op::Contains(_), Some(As::Str))
        ));
        assert!(matches!(
            asked(&Sought::Bool(true)),
            (Op::Eq(None), Some(As::Bool))
        ));
        assert!(matches!(
            asked(&Sought::Address(text("10.0.0.1"))),
            (Op::Eq(None), Some(As::Ip))
        ));
    }
}

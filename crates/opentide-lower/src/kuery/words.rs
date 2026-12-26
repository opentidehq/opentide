//! Words, as Elasticsearch's standard analyzer cuts a text field and a query of it.
//!
//! What is proved: `found`, `any` and `like` ask what the analyzer finds, given the
//! words it cuts the query's text into. That cut, and the regular expression of a
//! word, are held to the tests below and the measured cases.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::boxed;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, a_word, in_a_row, like_word, matched, middle, never_in_a_word, whole_word,
    word_expression, worded, words_of,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, plainly, says};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
pub(crate) use crate::texts::words::doubtful;
use crate::texts::words::{each_word, never, word};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_box_of, lemma_literal_tells, lemma_regex_op, lemma_tests_tell, lemma_text_worth,
    lemma_word_op, one_meets, says_so, tells, true_when, worth,
};
use crate::words::{Case, Dialect, Span, Truth, WordPart};

/// Whether a letter is another's in some case that the index keeps apart: it lowers
/// a text letter by letter, which makes `ς` and `σ`, or `µ` and `μ`, two.
#[verus_spec(r =>
    ensures
        r == meaning::folds_apart(c),
)]
pub fn folds_apart(c: char) -> bool {
    matches!(c, 'İ' | 'ı' | 'ſ' | 'µ' | 'ẞ' | '\u{212a}' | '\u{212b}')
        || matches!(c, '\u{370}'..='\u{3ff}' | '\u{1f00}'..='\u{1fff}')
}

/// Whether a text surely has no word.
#[verus_spec(r =>
    ensures
        r == (words_of(text@) == Some(Seq::<Seq<char>>::empty())),
)]
pub fn none(text: &str) -> bool {
    let words = each_word(text);
    proof! {
        if words is Some {
            let all = words->Some_0;
            let own = all@.map_values(|word: String| word@);
            assert(own.len() == all@.len());
            assert(all@.len() == 0 ==> own =~= Seq::empty());
        }
    }
    match words {
        Some(words) => words.is_empty(),
        None => false,
    }
}

/// Whether a text is one word, or nothing, by itself.
#[verus_spec(r =>
    ensures
        r == (text@.len() == 0 || whole_word(text@)),
)]
pub fn plain(text: &str) -> bool {
    text.chars().next().is_none() || whole(text)
}

/// Whether every character of a text is followed: then its words are known.
#[verus_spec(r =>
    ensures
        r == (words_of(text@) is Some),
)]
pub fn followed(text: &str) -> bool {
    each_word(text).is_some()
}

/// Words with a space between them.
#[verus_spec(r =>
    ensures
        r@ == in_a_row(of@.map_values(|word: String| word@)),
)]
fn spaced(of: &[String]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof_decl! { let ghost all = of@.map_values(|word: String| word@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            all == of@.map_values(|word: String| word@),
            out@ == in_a_row(all.take(i as int)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&of[i]);
        proof! {
            let now = all.take(i + 1);
            assert(now.drop_last() =~= all.take(i as int));
            assert(now.last() == of@[i as int]@);
            if i == 0 {
                assert(out@ =~= now[0]);
            } else {
                assert(out@ =~= before + seq![' '] + now.last());
            }
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    out
}

/// A test of words, in any letter case.
#[verus_spec(r =>
    ensures
        r matches Op::Word(case, tokenizer, of) && case.formal() == Case::Simple.formal()
            && tokenizer.formal() == "uax29".formal() && of == part,
)]
fn op(part: WordPart) -> Op {
    Op::Word(Choice::of(Case::Simple), Choice::of("uax29"), part)
}

/// Whether a value has one of the words of a text, or its words in a row.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)),
)]
pub fn found(of: &Term, text: &str, row: bool) -> Predicate {
    let Some(words) = each_word(text) else {
        let name = if row { "match_phrase" } else { "match" };
        let (own, asked) = (of.again(), Term::text(text));
        proof_decl! { let ghost args = seq![own, asked]; }
        let r = boxed(name, vec![own, asked]);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
                assert(worth(w, own, at, v));
                lemma_text_worth(w, asked, at, text@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, says_so(w.env, name@, seq![v, Value::Str(text@)])) by {
                    lemma_box_of(w, at, p, name@, args, seq![v, Value::Str(text@)]);
                }
            }
        }
        return r;
    };
    proof_decl! { let ghost all = words@.map_values(|word: String| word@); }
    if words.is_empty() {
        let r = Predicate::literal(Truth::False);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
                lemma_literal_tells(w, Truth::False, at);
            }
        }
        return r;
    }
    let (own, mut values, mut i) = (of.again(), Vec::new(), 0);
    if row {
        // As it is cut, for a text between two words would part them.
        values.push(Term::text(&spaced(&words)));
        let how = op(WordPart::Phrase);
        proof_decl! { let ghost (given, asked) = (values@, how); }
        let r = test(own, how, values);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
                assert(worth(w, own, at, v));
                lemma_text_worth(w, given[0], at, in_a_row(all));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
                    lemma_word_test(p, asked, WordPart::Phrase);
                    lemma_tests_tell(w, p, own, asked, given, at, v, seq![Value::Str(in_a_row(all))]);
                }
            }
        }
        return r;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= words.len(),
            values.len() == i,
            forall|k: int, x: means::Term| 0 <= k < i && #[trigger] crate::made::says_term(values@[k].formal(), x) ==> x == means::Term::Const(Value::Str(words@[k]@)),
        decreases words.len() - i
    ))]
    while i < words.len() {
        values.push(Term::text(&words[i]));
        i += 1;
    }
    let how = op(WordPart::Whole);
    proof_decl! { let ghost (given, asked) = (values@, how); }
    let r = test(own, how, values);
    proof! {
        let texts = all.map_values(|word: Seq<char>| Value::Str(word));
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
            assert(worth(w, own, at, v));
            assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], at, texts[k]) && !(texts[k] is List) by {
                lemma_text_worth(w, given[k], at, words@[k]@);
            }
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
                lemma_word_test(p, asked, WordPart::Whole);
                lemma_tests_tell(w, p, own, asked, given, at, v, texts);
            }
        }
    }
    r
}

verus! {

/// What a test of words is read with.
proof fn lemma_word_test(p: means::Predicate, op: Op, part: WordPart)
    requires
        p matches means::Predicate::Test(t) && op_says(op, t.op) && case_says(op, t.case),
        op matches Op::Word(case, tokenizer, of) && case.formal() == Case::Simple.formal()
            && tokenizer.formal() == "uax29".formal() && of == part,
    ensures
        p->Test_0.op == means::Op::Word(means::Choice::Set("uax29"@), means::Choice::Set(part)),
        p->Test_0.case == means::Choice::Set(Case::Simple),
{
    if let Op::Word(_, tokenizer, _) = op {
        lemma_word_op(Case::Simple, tokenizer, part, op, p->Test_0);
    }
}

} // verus!
/// Whether a value has a word.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, a_word(w.env, w.module.tokenizers, v)),
)]
pub fn any(of: &Term) -> Predicate {
    matches(of, r"[^\W_²³¹¼½¾]")
}

/// Whether a value has a match of a regular expression.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, matched(w.env, w.module.tokenizers, v, pattern@)),
)]
fn matches(of: &Term, pattern: &str) -> Predicate {
    let op = Op::Regex(Choice::of(Case::Simple), Dialect::Pcre, "", Span::Part);
    let (own, value) = (of.again(), Term::text(pattern));
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, matched(w.env, w.module.tokenizers, v, pattern@)) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, value, at, pattern@);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, matched(w.env, w.module.tokenizers, v, pattern@)) by {
                lemma_regex_op(Case::Simple, op, p->Test_0);
                lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Str(pattern@)]);
            }
        }
    }
    r
}

/// Whether a text is one word by itself.
#[verus_spec(r =>
    ensures
        r == whole_word(text@),
)]
pub fn whole(text: &str) -> bool {
    let Some(words) = each_word(text) else {
        return false;
    };
    proof_decl! { let ghost all = words@.map_values(|word: String| word@); }
    let r = words.len() == 1 && words[0].as_str() == text;
    proof! {
        if r {
            assert(all =~= seq![text@]);
        } else if whole_word(text@) {
            assert(all.len() == 1 && all[0] == text@);
            assert(words@[0]@ == text@);
        }
    }
    r
}

/// The texts of a pattern between its first and its last that have a character.
#[verus_spec(r =>
    requires
        pieces@.len() >= 2,
    ensures
        views(r@) == middle(views(pieces@)),
)]
fn between(pieces: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut i = 1;
    proof_decl! {
        let ghost all = views(pieces@);
        let ghost inner = all.subrange(1, all.len() - 1);
        let ghost some = |text: Seq<char>| text.len() > 0;
    }
    proof! {
        reveal(Seq::filter);
        assert(inner.take(0).filter(some) =~= Seq::empty());
        assert(views(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= pieces.len() - 1,
            all == views(pieces@),
            inner == all.subrange(1, all.len() - 1),
            some == (|text: Seq<char>| text.len() > 0),
            views(out@) == inner.take(i - 1).filter(some),
        decreases pieces.len() - i
    ))]
    while i < pieces.len() - 1 {
        proof_decl! { let ghost before = views(out@); }
        let one = &pieces[i];
        proof! {
            lemma_filter_push(inner.take(i - 1), one@, some);
            assert(inner.take(i as int) =~= inner.take(i - 1).push(one@));
        }
        if one.chars().next().is_some() {
            out.push(one.clone());
            proof! { assert(views(out@) =~= before.push(one@)); }
        }
        i += 1;
    }
    proof! { assert(inner.take(inner.len() as int) =~= inner); }
    out
}

/// Whether a value has what an operator says of a text, in any letter case.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, o: means::Op| #[trigger] worth(w, *of, at, v) && #[trigger] in_any_case(how, o) ==> true_when(w, r, at, one_meets(w.env, w.module.tokenizers, o, Case::Simple, v, seq![Value::Str(text@)])),
)]
fn has(of: &Term, how: Op, text: &str) -> Predicate {
    let (own, value) = (of.again(), Term::text(text));
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, how, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value, o: means::Op| #[trigger] worth(w, *of, at, v) && #[trigger] in_any_case(how, o) implies true_when(w, r, at, one_meets(w.env, w.module.tokenizers, o, Case::Simple, v, seq![Value::Str(text@)])) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, value, at, text@);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, one_meets(w.env, w.module.tokenizers, o, Case::Simple, v, seq![Value::Str(text@)])) by {
                lemma_in_any_case(p, how, o);
                lemma_tests_tell(w, p, own, how, given, at, v, seq![Value::Str(text@)]);
            }
        }
    }
    r
}

/// Whether a value has a word of which a text is a part.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Word(means::Choice::Set("uax29"@), means::Choice::Set(part)), Case::Simple, v, seq![Value::Str(text@)])),
)]
fn begun(of: &Term, part: WordPart, text: &str) -> Predicate {
    let how = op(part);
    proof! { assert(in_any_case(how, means::Op::Word(means::Choice::Set("uax29"@), means::Choice::Set(part)))); }
    has(of, how, text)
}

/// Whether a value has a text in it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Contains, Case::Simple, v, seq![Value::Str(text@)])),
)]
fn contains(of: &Term, text: &str) -> Predicate {
    let how = Op::Contains(Choice::of(Case::Simple));
    proof! { assert(in_any_case(how, means::Op::Contains)); }
    has(of, how, text)
}

verus! {

/// Whether an operator is one of the definition's, asked in any letter case.
spec fn in_any_case(how: Op, o: means::Op) -> bool {
    match how {
        Op::Word(case, tokenizer, part) => case.formal() == Case::Simple.formal()
            && tokenizer.formal() == "uax29".formal() && o == means::Op::Word(
            means::Choice::Set("uax29"@),
            means::Choice::Set(part),
        ),
        Op::Contains(case) => case.formal() == Case::Simple.formal() && o == means::Op::Contains,
        _ => false,
    }
}

/// A test with it is read with it.
proof fn lemma_in_any_case(p: means::Predicate, how: Op, o: means::Op)
    requires
        p matches means::Predicate::Test(t) && op_says(how, t.op) && case_says(how, t.case),
        in_any_case(how, o),
    ensures
        p->Test_0.op == o,
        p->Test_0.case == means::Choice::Set(Case::Simple),
{
    match how {
        Op::Word(_, _, part) => lemma_word_test(p, how, part),
        _ => Case::Simple.lemma_reads(),
    }
}

/// What is kept of some with one more.
pub(super) proof fn lemma_filter_push<T>(of: Seq<T>, one: T, keep: spec_fn(T) -> bool)
    ensures
        of.push(one).filter(keep) == if keep(one) {
            of.filter(keep).push(one)
        } else {
            of.filter(keep)
        },
{
    reveal(Seq::filter);
    assert(of.push(one).drop_last() =~= of);
}

} // verus!
/// Whether a value has a word like a pattern, given as the texts between its
/// wildcards. `None` where it has a character that is not followed.
#[verus_spec(r =>
    ensures
        pieces@.len() >= 2 ==> match r {
            Some(p) => never_in_a_word(views(pieces@)) is Some && forall|w: World, at: Scope, v: Value|
                #[trigger] worth(w, *of, at, v) ==> true_when(w, p, at, like_word(w.env, w.module.tokenizers, v, views(pieces@))),
            None => never_in_a_word(views(pieces@)) is None,
        },
)]
pub fn like(of: &Term, pieces: &[String]) -> Option<Predicate> {
    let never = never(pieces)?;
    if never {
        let r = Predicate::literal(Truth::False);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, false) by {
                lemma_literal_tells(w, Truth::False, at);
            }
        }
        return Some(r);
    }
    if pieces.len() < 2 {
        return None;
    }
    let (first, last) = (pieces[0].as_str(), pieces[pieces.len() - 1].as_str());
    let middle = between(pieces);
    proof! { assert(middle@.len() == views(middle@).len()); }
    let (no_first, no_last) = (
        first.chars().next().is_none(),
        last.chars().next().is_none(),
    );
    if middle.is_empty() && no_last {
        if no_first {
            return Some(any(of));
        }
        if whole(first) {
            return Some(begun(of, WordPart::Prefix, first));
        }
    } else if middle.is_empty() && no_first {
        if whole(last) {
            return Some(begun(of, WordPart::Suffix, last));
        }
    } else if middle.len() == 1 && no_first && no_last {
        proof! { assert(views(middle@)[0] == middle@[0]@); }
        if whole(&middle[0]) {
            return Some(contains(of, &middle[0]));
        }
    }
    Some(matches(of, &word(pieces)))
}

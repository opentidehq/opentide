//! Words, as Elasticsearch's standard analyzer cuts a text field and a query of it.
//!
//! What is proved: `found`, `any` and `like` ask what the analyzer finds, given the
//! words it cuts the query's text into, and leave to the index a value whose tokens
//! may be other than a module's words. That cut, and the regular expression of a
//! word, are `crate::texts::words`.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, first_case};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_choose;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::joined;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::boxed;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, a_word, beyond_ascii_alone, exactly, in_a_row, like_word, long_word, matched, middle,
    never_in_a_word, not_followed, too_long, unlike_ascii_tokens, unlike_tokens, whole_word,
    worded, words_of,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
use crate::index::{pure, test};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, cases_say, op_says, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
pub(crate) use crate::texts::words::doubtful;
use crate::texts::words::{each_word, never, word};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, gives, lemma_asks_worth, lemma_box_of, lemma_constant_worth,
    lemma_literal_tells, lemma_regex_op, lemma_tests_tell, lemma_text_worth, lemma_truth_tells,
    lemma_word_op, one_meets, says_so, tells, true_when, worth,
};
use crate::words::{Case, Dialect, Span, Truth, WordPart};
use opentide_mir::spelled;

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

/// Where a value has a match of a pattern, in its letter case, what the index says of it
/// and a text; else what another predicate says. The index is not asked where it has none.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value, b: bool|
            #![trigger worth(w, *of, at, v), true_when(w, then, at, b)]
            admits(w.module, w.env) && worth(w, *of, at, v) && true_when(w, then, at, b) ==> true_when(w, r, at,
                if exactly(w.env, w.module.tokenizers, v, pattern@) {
                    says_so(w.env, name@, seq![v, Value::Str(asked@)])
                } else {
                    b
                }),
)]
fn guarded(of: &Term, pattern: &str, name: &str, asked: &str, then: Predicate) -> Predicate {
    let guard = exact_match(of, pattern);
    let (boxed_of, text) = (of.again(), Term::text(asked));
    proof_decl! { let ghost args = seq![boxed_of, text]; }
    let boxed = pure(name, vec![boxed_of, text]);
    let (yes, no) = (Constant::Bool(true), Constant::Bool(false));
    let (so, not_so) = (Term::constant(yes), Term::constant(no));
    proof_decl! { let ghost (g, t, x, y, z) = (guard, then, boxed, so, not_so); }
    let chosen = Term::choose(vec![(guard, boxed), (then, so)], Some(not_so));
    proof_decl! { let ghost made = chosen; }
    let r = Predicate::truth(chosen);
    proof! {
        assert forall|w: World, at: Scope, v: Value, b: bool|
            #![trigger worth(w, *of, at, v), true_when(w, t, at, b)]
            admits(w.module, w.env) && worth(w, *of, at, v) && true_when(w, t, at, b) implies true_when(w, r, at,
                if exactly(w.env, w.module.tokenizers, v, pattern@) {
                    says_so(w.env, name@, seq![v, Value::Str(asked@)])
                } else {
                    b
                }) by {
            let found = exactly(w.env, w.module.tokenizers, v, pattern@);
            let values = seq![v, Value::Str(asked@)];
            let answered = answer(w.env, name@, values);
            assert(true_when(w, g, at, found));
            assert(worth(w, x, at, answered)) by {
                assert(worth(w, boxed_of, at, v));
                lemma_text_worth(w, text, at, asked@);
                assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] args[i]).formal()) && worth(w, args[i], at, values[i]) by {
                    if i == 0 {
                        assert(args[i] == boxed_of);
                    } else {
                        assert(args[i] == text);
                    }
                }
                assert forall|u: means::Term| #[trigger] says_term(x.formal(), u) implies gives(w, u, at, answered) by {
                    lemma_asks_worth(w, u, name@, args, at, values);
                }
            }
            lemma_constant_worth(w, yes, y, at);
            lemma_constant_worth(w, no, z, at);
            lemma_choose_two(w, g, x, t, y, z, made, at, found, b, answered, Value::Bool(true), Value::Bool(false));
            let picked = if found {
                answered
            } else if b {
                Value::Bool(true)
            } else {
                Value::Bool(false)
            };
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at,
                if found { says_so(w.env, name@, values) } else { b }) by {
                lemma_truth_tells(w, p->Truth_0, at, picked);
            }
        }
    }
    r
}

verus! {

/// A choice of two cases, else a third value.
proof fn lemma_choose_two(
    w: World,
    first: Predicate,
    one: Term,
    second: Predicate,
    two: Term,
    otherwise: Term,
    made: Term,
    at: Scope,
    a: bool,
    b: bool,
    u: Value,
    v: Value,
    x: Value,
)
    requires
        forall|t: means::Term| #[trigger]
            says_term(made.formal(), t) ==> (t matches means::Term::Choose(ps, other) && cases_say(
                seq![(first, one), (second, two)],
                ps,
            ) && (other matches Some(y) && says_term(otherwise.formal(), *y))),
        true_when(w, first, at, a),
        true_when(w, second, at, b),
        worth(w, one, at, u),
        worth(w, two, at, v),
        worth(w, otherwise, at, x),
    ensures
        forall|t: means::Term| #[trigger]
            says_term(made.formal(), t) ==> gives(
                w,
                t,
                at,
                if a {
                    u
                } else if b {
                    v
                } else {
                    x
                },
            ),
{
    reveal(tells);
    reveal(gives);
    let picked = if a {
        u
    } else if b {
        v
    } else {
        x
    };
    assert forall|t: means::Term| #[trigger] says_term(made.formal(), t) implies gives(
        w,
        t,
        at,
        picked,
    ) by {
        let ps = t->Choose_0;
        let other = t->Choose_1;
        let cases = seq![(first, one), (second, two)];
        assert(cases[0] == (first, one));
        assert(cases[1] == (second, two));
        assert(tells(w, ps[0].0, at, a));
        assert(gives(w, ps[0].1, at, u));
        assert(tells(w, ps[1].0, at, b));
        assert(gives(w, ps[1].1, at, v));
        assert(gives(w, *other->0, at, x));
        assert forall|here: Scope| #[trigger] alike(here, at) implies (
        opentide_semantics::meaning::term(w, t, here) matches Ok(y) && y == picked) by {
            lemma_choose(w, ps, other, here);
            assert(alike(here.part(0), at));
            assert(alike(here.part(1), at));
            assert(alike(here.part(2), at));
            reveal_with_fuel(first_case, 3);
        }
    }
}

} // verus!

/// Whether a value has one of the words of a text, or its words in a row.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)),
)]
pub fn found(of: &Term, text: &str, row: bool) -> Predicate {
    let cut = each_word(text);
    // A word longer than a token is cut into several by the analyzer.
    let long = match &cut {
        Some(all) => longer(all.as_slice()),
        None => false,
    };
    proof! {
        if long {
            let all = cut->Some_0;
            assert(views(all@) =~= all@.map_values(|word: String| word@));
            assert(words_of(text@) matches Some(ws) && too_long(ws) && ws.len() > 0);
        }
    }
    let words = if long { None } else { cut };
    let Some(words) = words else {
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
    proof! { assert(!too_long(all)); }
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
        let t = test(own, how, values);
        let r = guarded(of, &tokens_unlike(), "match_phrase", text, t);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
                let met = one_meets(w.env, w.module.tokenizers, means::Op::Word(means::Choice::Set("uax29"@), means::Choice::Set(WordPart::Phrase)), Case::Simple, v, seq![Value::Str(in_a_row(all))]);
                assert(worth(w, own, at, v));
                lemma_text_worth(w, given[0], at, in_a_row(all));
                assert forall|p: means::Predicate| #[trigger] says(t.formal(), p) implies tells(w, p, at, met) by {
                    lemma_word_test(p, asked, WordPart::Phrase);
                    lemma_tests_tell(w, p, own, asked, given, at, v, seq![Value::Str(in_a_row(all))]);
                }
                assert(true_when(w, t, at, met));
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
    let t = test(own, how, values);
    let r = guarded(of, &tokens_unlike(), "match", text, t);
    proof! {
        let texts = all.map_values(|word: Seq<char>| Value::Str(word));
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, worded(w.env, w.module.tokenizers, v, text@, row)) by {
            let met = one_meets(w.env, w.module.tokenizers, means::Op::Word(means::Choice::Set("uax29"@), means::Choice::Set(WordPart::Whole)), Case::Simple, v, texts);
            assert(worth(w, own, at, v));
            assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], at, texts[k]) && !(texts[k] is List) by {
                lemma_text_worth(w, given[k], at, words@[k]@);
            }
            assert forall|p: means::Predicate| #[trigger] says(t.formal(), p) implies tells(w, p, at, met) by {
                lemma_word_test(p, asked, WordPart::Whole);
                lemma_tests_tell(w, p, own, asked, given, at, v, texts);
            }
            assert(true_when(w, t, at, met));
        }
    }
    r
}

/// Whether one of some texts is longer than a token.
#[verus_spec(r =>
    ensures
        r == too_long(views(of@)),
)]
fn longer(of: &[String]) -> bool {
    let mut i = 0;
    proof_decl! { let ghost all = views(of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == views(of@),
            forall|k: int| 0 <= k < i ==> (#[trigger] all[k]).len() <= 255,
        decreases of.len() - i
    ))]
    while i < of.len() {
        let s = spelled::characters(&of[i]);
        proof! { assert(all[i as int] == of@[i as int]@); }
        if s.len() > 255 {
            proof! { assert(all[i as int].len() > 255); }
            return true;
        }
        i += 1;
    }
    false
}

/// The texts of a pattern with a `*` between each two.
#[verus_spec(r =>
    ensures
        r@ == joined(views(pieces@), seq!['*']),
)]
fn starred(pieces: &[String]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof_decl! { let ghost all = views(pieces@); }
    proof! { assert(all.take(0) =~= Seq::<Seq<char>>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces@.len(),
            all == views(pieces@),
            out@ == joined(all.take(i as int), seq!['*']),
        decreases pieces.len() - i
    ))]
    while i < pieces.len() {
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push('*');
        }
        out.push_str(&pieces[i]);
        proof! {
            let now = all.take(i + 1);
            assert(now.drop_last() =~= all.take(i as int));
            assert(now.last() == pieces@[i as int]@);
            if i == 0 {
                assert(out@ =~= now[0]);
            } else {
                assert(out@ =~= before + seq!['*'] + now.last());
            }
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    out
}

/// What `unlike_tokens` looks for.
#[verus_spec(r =>
    ensures
        r@ == not_followed() + "|"@ + long_word(),
)]
fn tokens_unlike() -> String {
    let mut out = String::new();
    out.push_str(
        r"[^\x{0}-\x{7f}\x{a0}\x{aa}\x{ba}\x{c0}-\x{d6}\x{d8}-\x{f6}\x{f8}-\x{12f}\x{132}-\x{17e}\x{180}-\x{2c1}\x{2c6}-\x{2d1}\x{2e0}-\x{2e4}\x{2ec}\x{2ee}\x{400}-\x{481}\x{48a}-\x{52f}\x{2010}-\x{2015}\x{201c}-\x{201d}]",
    );
    out.push('|');
    out.push_str(r"[^\t-\r !#-&(-+\-/<-@\[-^`{-~]{255}");
    proof! {
        reveal_strlit("|");
        assert(out@ =~= not_followed() + "|"@ + long_word());
    }
    out
}

/// What `unlike_ascii_tokens` looks for.
#[verus_spec(r =>
    ensures
        r@ == r"[\x{80}-\x{10ffff}]|"@ + long_word(),
)]
fn ascii_unlike() -> String {
    let mut out = String::new();
    out.push_str(r"[\x{80}-\x{10ffff}]|");
    out.push_str(r"[^\t-\r !#-&(-+\-/<-@\[-^`{-~]{255}");
    out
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
/// Whether a value has a word: one with a letter or a digit of ASCII has one, and
/// whether one with other characters alone has one, only the index says.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value| admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, a_word(w.env, w.module.tokenizers, v)),
)]
pub fn any(of: &Term) -> Predicate {
    let t = exact_match(of, "[0-9A-Za-z]");
    let r = guarded(
        of,
        r"\A[^0-9A-Za-z]*[\x{80}-\x{10ffff}][^0-9A-Za-z]*\z",
        "wildcard",
        "*",
        t,
    );
    proof! {
        assert forall|w: World, at: Scope, v: Value| admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, a_word(w.env, w.module.tokenizers, v)) by {
            assert(true_when(w, t, at, exactly(w.env, w.module.tokenizers, v, "[0-9A-Za-z]"@)));
        }
    }
    r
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

/// The same in its letter case.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, exactly(w.env, w.module.tokenizers, v, pattern@)),
)]
fn exact_match(of: &Term, pattern: &str) -> Predicate {
    let op = Op::Regex(Choice::of(Case::Exact), Dialect::Pcre, "", Span::Part);
    let (own, value) = (of.again(), Term::text(pattern));
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, exactly(w.env, w.module.tokenizers, v, pattern@)) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, value, at, pattern@);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, exactly(w.env, w.module.tokenizers, v, pattern@)) by {
                lemma_regex_op(Case::Exact, op, p->Test_0);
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
    requires
        plainly(of.formal()),
    ensures
        pieces@.len() >= 2 ==> match r {
            Some(p) => never_in_a_word(views(pieces@)) is Some && forall|w: World, at: Scope, v: Value|
                admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, p, at, like_word(w.env, w.module.tokenizers, v, views(pieces@))),
            None => never_in_a_word(views(pieces@)) is None,
        },
)]
pub fn like(of: &Term, pieces: &[String]) -> Option<Predicate> {
    let never = never(pieces)?;
    if longer(pieces) {
        let (own, asked) = (of.again(), Term::text(&starred(pieces)));
        proof_decl! {
            let ghost args = seq![own, asked];
            let ghost text = joined(views(pieces@), seq!['*']);
        }
        let r = boxed("word_like", vec![own, asked]);
        proof! {
            assert forall|w: World, at: Scope, v: Value|
                admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, like_word(w.env, w.module.tokenizers, v, views(pieces@))) by {
                assert(worth(w, own, at, v));
                lemma_text_worth(w, asked, at, text);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, says_so(w.env, "word_like"@, seq![v, Value::Str(text)])) by {
                    lemma_box_of(w, at, p, "word_like"@, args, seq![v, Value::Str(text)]);
                }
            }
        }
        return Some(r);
    }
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
    let asked = starred(pieces);
    let t = if middle.is_empty() && no_last && no_first {
        return Some(any(of));
    } else if middle.is_empty() && no_last && whole(first) {
        begun(of, WordPart::Prefix, first)
    } else if middle.is_empty() && no_first && whole(last) {
        begun(of, WordPart::Suffix, last)
    } else if middle.len() == 1 && no_first && no_last && whole(&middle[0]) {
        proof! { assert(views(middle@)[0] == middle@[0]@); }
        contains(of, &middle[0])
    } else {
        let t = matches(of, &word(pieces));
        return Some(guarded(of, &ascii_unlike(), "word_like", &asked, t));
    };
    Some(guarded(of, &tokens_unlike(), "word_like", &asked, t))
}

#[cfg(test)]
mod tests {
    use opentide_mir::spelled::mapped;
    use opentide_semantics::unicode::Mapping;

    use super::{ascii_unlike, tokens_unlike};
    use crate::texts::words::{Is, is};

    /// The characters of a class, its ranges filled in.
    fn spans(of: &str) -> Vec<char> {
        let inner = of.strip_prefix('[').unwrap().strip_suffix(']').unwrap();
        let mut ends: Vec<(u32, u32)> = Vec::new();
        let mut rest = inner;
        while let Some(after) = rest.strip_prefix("\\x{") {
            let (from, more) = after.split_once('}').unwrap();
            let from = u32::from_str_radix(from, 16).unwrap();
            if let Some(after) = more.strip_prefix("-\\x{") {
                let (to, more) = after.split_once('}').unwrap();
                ends.push((from, u32::from_str_radix(to, 16).unwrap()));
                rest = more;
            } else {
                ends.push((from, from));
                rest = more;
            }
        }
        assert!(rest.is_empty(), "{of}: {rest}");
        ends.into_iter()
            .flat_map(|(from, to)| (from..=to).filter_map(char::from_u32))
            .collect()
    }

    /// Measured on the Java of Elasticsearch 9.5.6 (27.0.1), whose `Character.toLowerCase` is
    /// Unicode 17.0's simple lower case, and on Java 21.0, which lowers these as themselves:
    /// they are new since its tables.
    const JAVA_21: &[(u32, u32)] = &[
        (0x1c89, 0x1c89),
        (0xa7cb, 0xa7cc),
        (0xa7ce, 0xa7ce),
        (0xa7d2, 0xa7d2),
        (0xa7d4, 0xa7d4),
        (0xa7da, 0xa7da),
        (0xa7dc, 0xa7dc),
        (0x10d50, 0x10d65),
        (0x16ea0, 0x16eb8),
    ];

    /// The characters that the guard leaves to the index are those that the reading of a
    /// query does not follow, and among them every one that the analyzer lowers otherwise than
    /// a module folds it, and those measured to be cut otherwise on Elasticsearch 9.5.6.
    #[test]
    fn a_value_with_a_character_not_followed_is_the_index_s() {
        let pattern = tokens_unlike();
        let (apart, long) = pattern.split_once('|').unwrap();
        let followed = spans(&apart.replacen("[^", "[", 1));
        let guarded = |c: char| followed.binary_search(&c).is_err();
        for c in (0..=0x10_ffff_u32).filter_map(char::from_u32) {
            assert_eq!(guarded(c), is(c).is_none(), "{c:?}");
        }
        // The analyzer lowers each character by itself, as Java's `Character.toLowerCase`.
        let mut lowered: Vec<char> = (0..=0x10_ffff_u32)
            .filter_map(char::from_u32)
            .filter(|&c| mapped(Mapping::Fold, c) != mapped(Mapping::Lower, c))
            .collect();
        // `Ⓜ` is a pictograph, and `ⓜ`, which it lowers and folds to, is none.
        lowered.push('\u{24c2}');
        for &(from, to) in JAVA_21 {
            lowered.extend((from..=to).filter_map(char::from_u32));
        }
        for c in lowered {
            assert!(guarded(c), "{c:?}");
        }
        // Letters new since Unicode 12, whose word tables Lucene 10.5.2 has, and symbols that
        // are tokens of their own: measured to part a word, or a phrase.
        for c in [
            '\u{10570}',
            '\u{10e80}',
            '\u{1e290}',
            '\u{a7c0}',
            '\u{870}',
            '\u{11f04}',
            '\u{1e4d0}',
            '\u{31350}',
            '\u{10d50}',
            '©',
            '®',
            '™',
            '❤',
            '⭐',
            '😀',
            '🫨',
        ] {
            assert!(guarded(c), "{c:?}");
        }
        for c in [
            'a', 'Z', '0', '_', ' ', '-', 'é', 'Ж', 'ß', '\u{a0}', '–', '“',
        ] {
            assert!(!guarded(c), "{c:?}");
        }
        assert_eq!(long, r"[^\t-\r !#-&(-+\-/<-@\[-^`{-~]{255}");
        assert_eq!(ascii_unlike(), format!(r"[\x{{80}}-\x{{10ffff}}]|{long}"));
    }

    /// The words of a query are of characters that lower as they fold, so a module that folds
    /// both sides compares what the analyzer lowers.
    #[test]
    fn a_letter_of_a_query_lowers_as_it_folds() {
        let letters: Vec<char> = (0..=0x10_ffff_u32)
            .filter_map(char::from_u32)
            .filter(|&c| is(c) == Some(Is::Letter))
            .collect();
        assert!(letters.contains(&'é') && letters.contains(&'Ж'));
        for c in letters {
            assert_eq!(mapped(Mapping::Fold, c), mapped(Mapping::Lower, c), "{c:?}");
        }
    }
}

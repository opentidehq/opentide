//! `strings.trim`, `strings.ltrim` and `strings.rtrim`: a text without the characters of
//! the second argument at its ends, and maybe without white space there.
//!
//! What is proved: the term is worth what `meaning::functions::trim` says of any values.
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, group_text, some_list, some_missing, trimmed_end, trimmed_start,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{TextSide, Word as _};
use vstd::prelude::*;

use super::coded::text_at;
#[cfg(verus_keep_ghost)]
use super::coded::{as_flagged, lemma_same_worth, terms_of};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{text_of, text_or, trim, trims, white_space};
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, put_in, says_term, term_opens};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, second, worth};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The characters that Unicode calls white space.
#[verus_spec(r =>
    ensures
        r@ == white_space(),
)]
fn white() -> &'static str {
    "\t\n\u{b}\u{c}\r \u{85}\u{a0}\u{1680}\u{2000}\u{2001}\u{2002}\u{2003}\u{2004}\u{2005}\u{2006}\u{2007}\u{2008}\u{2009}\u{200a}\u{2028}\u{2029}\u{202f}\u{205f}\u{3000}"
}

verus! {

/// A text without the characters that `of` takes, at its start, its end or both.
spec fn cut(text: Text, of: spec_fn(char) -> bool, start: bool, end: bool) -> Text {
    let from = if start {
        trimmed_start(text, of)
    } else {
        text
    };
    if end {
        trimmed_end(from, of)
    } else {
        from
    }
}

/// The end that is trimmed.
spec fn side_of(start: bool, end: bool) -> TextSide {
    if start && end {
        TextSide::Both
    } else if start {
        TextSide::Start
    } else {
        TextSide::End
    }
}

/// Its word.
spec fn side_word(side: TextSide) -> Text {
    match side {
        TextSide::Both => "both"@,
        TextSide::Start => "start"@,
        TextSide::End => "end"@,
    }
}

/// Two sets of the same characters trim the same.
proof fn lemma_start_alike(s: Text, a: spec_fn(char) -> bool, b: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] a(c) == b(c),
    ensures
        trimmed_start(s, a) == trimmed_start(s, b),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(a(s[0]) == b(s[0]));
        lemma_start_alike(s.skip(1), a, b);
    }
}

/// The same at the end.
proof fn lemma_end_alike(s: Text, a: spec_fn(char) -> bool, b: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] a(c) == b(c),
    ensures
        trimmed_end(s, a) == trimmed_end(s, b),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(a(s.last()) == b(s.last()));
        lemma_end_alike(s.drop_last(), a, b);
    }
}

/// The same at both.
proof fn lemma_cut_alike(
    s: Text,
    a: spec_fn(char) -> bool,
    b: spec_fn(char) -> bool,
    start: bool,
    end: bool,
)
    requires
        forall|c: char| #[trigger] a(c) == b(c),
    ensures
        cut(s, a, start, end) == cut(s, b, start, end),
{
    lemma_start_alike(s, a, b);
    lemma_end_alike(s, a, b);
    lemma_end_alike(trimmed_start(s, a), a, b);
}

/// No characters trim nothing.
proof fn lemma_cut_of_none(s: Text, a: spec_fn(char) -> bool, start: bool, end: bool)
    requires
        forall|c: char| !#[trigger] a(c),
    ensures
        cut(s, a, start, end) == s,
{
}

/// What two texts in a row contain.
proof fn lemma_either_has<T>(a: Seq<T>, b: Seq<T>, x: T)
    ensures
        (a + b).contains(x) <==> a.contains(x) || b.contains(x),
{
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a + b)[i] == x);
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert((a + b)[a.len() + i] == x);
    }
    if (a + b).contains(x) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == x;
        if i < a.len() {
            assert(a[i] == x);
        } else {
            assert(b[i - a.len()] == x);
        }
    }
}

/// A call with a side and characters is `trim` of them.
#[verifier::spinoff_prover]
proof fn lemma_made_trim(
    first: Term,
    sided: Term,
    r: Term,
    args: Seq<Term>,
    side: TextSide,
    chars: Text,
)
    requires
        first.formal() == call_json("trim"@, each(args)),
        put_in(first.formal(), "side"@, formal::Json::Str(side_word(side)), sided.formal()),
        put_in(sided.formal(), "chars"@, formal::Json::Str(chars), r.formal()),
        chars.len() > 0,
    ensures
        made_call(
            r,
            means::Function::Trim { chars: Some(chars), side: means::Choice::Set(side) },
            args,
        ),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "side" "chars" "both" "start" "end" "call" "args" "lists" "field" "const" "open"];
    lemma_calls("trim"@, each(args));
    let word = formal::Json::Str(side_word(side));
    lemma_option(first.formal(), "trim"@, each(args), "side"@, word, sided.formal());
    lemma_option(
        sided.formal(),
        "trim"@,
        each(args),
        "chars"@,
        formal::Json::Str(chars),
        r.formal(),
    );
    assert forall|u: TextSide| #[trigger] u.word() == side.word() implies u == side by {
        assert("both"@.len() == 4 && "start"@.len() == 5 && "end"@.len() == 3);
    }
    lemma_word(side, word);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Trim {
        chars: Some(chars),
        side: means::Choice::Set(side),
    }) && crate::made::terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "trim"@, each(args), x);
        reveal(form::function_form);
        reveal(form::trim_form);
    }
}

/// The characters that `trim` takes, as the module says it.
spec fn named(chars: Option<Text>) -> spec_fn(char) -> bool {
    |c: char|
        match chars {
            Some(chars) => chars.contains(c),
            None => opentide_semantics::unicode::unicode_space(c),
        }
}

/// `trim` of a text at one side or both.
#[verifier::spinoff_prover]
proof fn lemma_function_trims(
    e: Env,
    text: Text,
    chars: Option<Text>,
    side: TextSide,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args[0] == Value::Str(text),
    ensures
        function(e, means::Function::Trim { chars, side: means::Choice::Set(side) }, args, inner)
            == Ok::<Value, Stop>(
            Value::Str(
                match side {
                    TextSide::Both => trimmed_end(trimmed_start(text, named(chars)), named(chars)),
                    TextSide::Start => trimmed_start(text, named(chars)),
                    TextSide::End => trimmed_end(text, named(chars)),
                },
            ),
        ),
{
    reveal(function);
    assert(as_text(args[0]) == Some(text));
    assert(group_text(as_text(args[0])) == text);
}

/// `trim` of a text.
#[verifier::spinoff_prover]
proof fn lemma_trims(
    e: Env,
    text: Text,
    chars: Text,
    start: bool,
    end: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        start || end,
    ensures
        call(
            e,
            means::Function::Trim {
                chars: Some(chars),
                side: means::Choice::Set(side_of(start, end)),
            },
            seq![Value::Str(text)],
            false,
            inner,
        ) == Ok::<Value, Stop>(Value::Str(cut(text, |c: char| chars.contains(c), start, end))),
{
    let own = seq![Value::Str(text)].map_values(|v: Value| one(v));
    assert(own =~= seq![Value::Str(text)]);
    lemma_function_trims(e, text, Some(chars), side_of(start, end), own, inner);
    lemma_cut_alike(text, |c: char| chars.contains(c), named(Some(chars)), start, end);
    reveal(call);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
}

} // verus!

/// A text without some characters at its ends.
#[verus_spec(r =>
    requires
        start || end,
    ensures
        plainly(of.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, text: Text| #[trigger] worth(w, *of, at, Value::Str(text))
            ==> worth(w, r, at, Value::Str(cut(text, |c: char| chars@.contains(c), start, end))),
)]
fn without(of: &Term, chars: &str, start: bool, end: bool) -> Term {
    let again = of.again();
    proof_decl! { let ghost value = again; }
    if chars.is_empty() {
        // A module names no empty set of characters.
        proof! {
            assert forall|w: World, at: Scope, text: Text| #[trigger] worth(w, *of, at, Value::Str(text))
                implies worth(w, value, at, Value::Str(cut(text, |c: char| chars@.contains(c), start, end))) by {
                lemma_same_worth(w, *of, value, at, Value::Str(text));
                lemma_cut_of_none(text, |c: char| chars@.contains(c), start, end);
            }
        }
        return again;
    }
    let side = if start && end {
        "both"
    } else if start {
        "start"
    } else {
        "end"
    };
    let args = vec![again];
    proof! {
        assert(args@ =~= seq![value]);
        letters!["trim" "side" "chars" "call" "args"];
    }
    let first = Term::call("trim", args);
    proof_decl! { let ghost called = first; }
    let sided = first.with("side", side);
    proof_decl! { let ghost before = sided; }
    let r = sided.with("chars", chars);
    proof! {
        let way = side_of(start, end);
        lemma_made_trim(called, before, r, seq![value], way, chars@);
        let f = means::Function::Trim { chars: Some(chars@), side: means::Choice::Set(way) };
        assert forall|w: World, at: Scope, text: Text| #[trigger] worth(w, *of, at, Value::Str(text))
            implies worth(w, r, at, Value::Str(cut(text, |c: char| chars@.contains(c), start, end))) by {
            lemma_same_worth(w, *of, value, at, Value::Str(text));
            let u = Value::Str(cut(text, |c: char| chars@.contains(c), start, end));
            let own = seq![Value::Str(text)];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, f, own, false, inner) == Ok::<Value, Stop>(u) by {
                lemma_trims(w.env, text, chars@, start, end, inner);
            }
            assert(comes_out(w.env, f, own, u));
            lemma_call_worth(w, r, f, seq![value], at, own, u);
        }
    }
    r
}

/// The first argument without the characters of the second at its ends, which are these,
/// and maybe without white space.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        literal@.len() == given@.len(),
        start || end,
    ensures
        plainly(r.formal()),
        why.name() == "yaral:trimmed_space"@ ==> forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
            #![trigger all_worth(w, terms_of(given@), at, values), trim(q, values, start, end)]
            q.env == w.env && all_worth(w, terms_of(given@), at, values) && as_flagged(literal@, values)
                && text_or(values, 1, Seq::empty()) == chars@ ==> worth(w, r, at, trim(q, values, start, end)),
)]
pub(super) fn trimmed(
    given: &[Given],
    literal: &[bool],
    chars: &str,
    start: bool,
    end: bool,
    why: &Unknown,
) -> Term {
    let of = text_at(&given[0].term, literal[0]);
    let mut more = String::new();
    more.push_str(chars);
    more.push_str(white());
    let named = without(&of, chars, start, end);
    let white = without(&of, more.as_str(), start, end);
    proof_decl! { let ghost (one_of, other) = (named, white); }
    let r = Term::open(why, named, white);
    proof! {
        assert(more@ =~= chars@ + white_space());
        assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
            #![trigger all_worth(w, terms_of(given@), at, values), trim(q, values, start, end)]
            why.name() == "yaral:trimmed_space"@ && q.env == w.env && all_worth(w, terms_of(given@), at, values) && as_flagged(literal@, values)
                && text_or(values, 1, Seq::empty()) == chars@ implies worth(w, r, at, trim(q, values, start, end)) by {
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, values[0]));
            let text = text_of(one(values[0]));
            assert(worth(w, of, at, Value::Str(text)));
            let taken = |c: char| trims(q, chars@, c);
            let picks = second(w.env, "yaral:trimmed_space"@);
            let v = trim(q, values, start, end);
            assert(v == Value::Str(cut(text, taken, start, end)));
            if picks {
                let named = |c: char| more@.contains(c);
                assert forall|c: char| #[trigger] taken(c) == named(c) by {
                    lemma_either_has(chars@, white_space(), c);
                }
                lemma_cut_alike(text, taken, named, start, end);
                assert(worth(w, other, at, v));
            } else {
                let named = |c: char| chars@.contains(c);
                lemma_cut_alike(text, taken, named, start, end);
                assert(worth(w, one_of, at, v));
            }
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, v) by {
                let open = x->Open_0;
                assert(term_opens(open, *why, one_of.formal(), other.formal()));
                lemma_open_term_taken(w, open, at, v);
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    /// The characters of [`super::white`] are those of Unicode's property.
    #[test]
    fn white_space_is_that_of_unicode() {
        let all: String = ('\0'..=char::MAX).filter(|c| c.is_whitespace()).collect();
        assert_eq!(super::white(), all);
    }
}

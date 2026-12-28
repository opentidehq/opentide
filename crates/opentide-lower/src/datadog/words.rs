//! Free text and `*:`: searches of words, with and without wildcards.
//!
//! What is proved: each search is true of an event exactly when `meaning` says
//! that the event has it.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::breaks::uax29;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, cut, fold, glob, joined, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Wildcards;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compared::one_takes;
use super::compared::{Asking, Letters};
use super::letters::{is_lower, is_upper};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, row_of, searched, some_text, text_case, value_of, word, words_in,
};
#[cfg(verus_keep_ghost)]
use super::place::each_when;
use super::place::{Lower, unknown};
use super::scan::{self, Letter};
#[cfg(verus_keep_ghost)]
use super::scan::{lemma_glob_alone, lemma_glob_between, terms};
use super::word::WORD;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, lemma_absent, lemma_there, plainly, put_in, says, says_function, says_term,
    terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::many::{
    all_matches, every_match, has_text, is_call, lemma_call_gives, lemma_each_matched,
    lemma_every_match, lemma_flat, lemma_is_call, lemma_joined, lemma_leaves_are_flat,
    lemma_matches_are_texts, lemma_one_matched, lemma_plain_names, lemma_some_match,
    lemma_together, matches_in, matches_joined, own_matches, some_match, together,
    writes_every_match,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_plain_gives, lemma_row_gives, lemma_settle_tells, lemma_some_tells,
    lemma_text_worth, tells, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::WordPart;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// What a search of words reads.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Searched {
    /// "Free text reads `message`, `@title`, `@error.message` and `@error.stack`."
    Text,
    /// "`*:` reads every value."
    All,
    /// The message alone, which a wildcard of free text reads.
    Message,
}

verus! {

/// Two questions with the same answers.
pub proof fn lemma_same(v: Value, a: spec_fn(Text) -> bool, b: spec_fn(Text) -> bool)
    requires
        forall|s: Text| #[trigger] a(s) == b(s),
    ensures
        some_text(v, a) == some_text(v, b),
{
    if some_text(v, a) {
        let i = choose|i: int|
            0 <= i < listed(one(v)).len() && (as_text(#[trigger] listed(one(v))[i]) matches Some(s)
                && a(s));
        assert(b(as_text(listed(one(v))[i])->0));
    }
    if some_text(v, b) {
        let i = choose|i: int|
            0 <= i < listed(one(v)).len() && (as_text(#[trigger] listed(one(v))[i]) matches Some(s)
                && b(s));
        assert(a(as_text(listed(one(v))[i])->0));
    }
}

/// A field as a term is its value.
pub proof fn lemma_field_worth(w: World, of: Term, s: Scope, name: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        worth(w, of, s, one(column(Value::Map(s.row), name))),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        one(column(Value::Map(s.row), name)),
    ) by {
        lemma_plain_gives(w, x, s, one(column(Value::Map(s.row), name)));
    }
}

} // verus!
/// What a wildcard reads: of free text, the message alone.
#[verus_spec(r =>
    ensures
        r == meaning::for_wildcards(of),
)]
const fn for_wildcards(of: Searched) -> Searched {
    match of {
        Searched::Text => Searched::Message,
        of => of,
    }
}

/// The letter case of a search: ignored, beyond ASCII as far as nobody says.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] r.case(q) == text_case(q, text@),
)]
fn case_of(text: &str) -> Letters {
    let mut beyond = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            beyond == exists|i: int| 0 <= i < iter.index() && (#[trigger] text@[i]) as u32 > 127 && (meaning::is_upper(text@[i]) || meaning::is_lower(text@[i])),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost n = iter.index() as int; }
        if c as u32 > 127 && (is_upper(c) || is_lower(c)) {
            beyond = true;
            proof! { assert(text@[n] == c); }
        }
    }
    if beyond {
        Letters::Either(
            "free_text_case",
            crate::words::Case::Ascii,
            crate::words::Case::Simple,
        )
    } else {
        Letters::Known(crate::words::Case::Simple)
    }
}

/// The parts of a row of words with a space between them, as an expression.
#[verus_spec(r =>
    ensures
        r@ == row_of(terms(parts@)),
)]
fn row_expression(parts: &[Vec<Letter>]) -> String {
    let mut out = "(?:^| )".to_owned();
    let mut i = 0;
    proof_decl! {
        let ghost each = terms(parts@).map_values(|one: Seq<Letter>| meaning::expression(one, "[^ ]*"@, "[^ ]"@));
    }
    proof! { assert(joined(each.take(0), " "@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts.len(),
            each == terms(parts@).map_values(|one: Seq<Letter>| meaning::expression(one, "[^ ]*"@, "[^ ]"@)),
            out@ =~= "(?:^| )"@ + joined(each.take(i as int), " "@),
        decreases parts.len() - i
    ))]
    while i < parts.len() {
        if i > 0 {
            out.push(' ');
            proof! {
                reveal_strlit(" ");
                assert(" "@ =~= seq![' ']);
            }
        }
        out.push_str(&scan::expression(&parts[i], "[^ ]*", "[^ ]"));
        proof! {
            let now = each.take(i + 1);
            assert(now.drop_last() =~= each.take(i as int));
            assert(now.last() == each[i as int]);
            assert(terms(parts@)[i as int] == parts@[i as int]@);
            lemma_one_more(now, " "@);
        }
        i += 1;
    }
    out.push_str("(?: |$)");
    proof! { assert(each.take(each.len() as int) =~= each); }
    out
}

/// A term with something before it and something behind it.
#[verus_spec(r =>
    ensures
        r@ == before@ + of@ + behind@,
)]
fn between(before: &str, of: &str, behind: &str) -> String {
    let mut out = before.to_owned();
    out.push_str(of);
    out.push_str(behind);
    out
}

verus! {

/// Texts with something between them, one more at the end.
proof fn lemma_one_more(of: Seq<Text>, by: Text)
    requires
        of.len() > 0,
    ensures
        joined(of, by) =~= if of.len() == 1 {
            of.last()
        } else {
            joined(of.drop_last(), by) + by + of.last()
        },
{
}

} // verus!
#[verus_verify]
impl Lower<'_, '_> {
    /// A field.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, value_of(q, name@)),
    )]
    pub fn field(&self, name: &str, at: ByteSpan) -> Term {
        let r = self.term_at(Term::field(name, None), at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, value_of(q, name@)) by {
                lemma_field_worth(w, r, s, name@);
            }
        }
        r
    }

    /// The four fields that free text reads, as one list.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, searched(q, Searched::Text)),
    )]
    fn text_fields(&self, at: ByteSpan) -> Term {
        let message = self.field("message", at);
        let title = self.field("@title", at);
        let error = self.field("@error.message", at);
        let stack = self.field("@error.stack", at);
        let of = vec![message, title, error, stack];
        proof_decl! { let ghost given = of@; }
        let made = Term::call("list_concat", of);
        let r = self.term_at(made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, searched(q, Searched::Text)) by {
                let values = seq![value_of(q, "message"@), value_of(q, "@title"@), value_of(q, "@error.message"@), value_of(q, "@error.stack"@)];
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, searched(q, Searched::Text)) by {
                    assert(says_term(made.formal(), x));
                    let xs = x->Call_1;
                    assert(given =~= seq![message, title, error, stack]);
                    lemma_plain_names("list_concat"@, crate::made::each(given), x->Call_0);
                    assert forall|i: int| 0 <= i < xs.len() implies gives(w, #[trigger] xs[i], s, values[i]) by {
                        assert(crate::made::each(given)->List_0[i] == given[i].formal());
                        assert(worth(w, given[i], s, values[i]));
                    }
                    lemma_together(w.env, values);
                    assert(together(values) == searched(q, Searched::Text));
                    lemma_call_gives(w, x->Call_0, xs, false, s, values, together(values));
                }
            }
        }
        r
    }

    /// What a search reads.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()) || of is All,
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> worth(w, r, s, searched(q, of)),
    )]
    fn reads(&self, of: Searched, at: ByteSpan) -> Term {
        match of {
            Searched::Text => self.text_fields(at),
            Searched::Message => self.field("message", at),
            Searched::All => {
                let r = self.term_at(Term::row(), at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies worth(w, r, s, searched(q, of)) by {
                        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, searched(q, of)) by {
                            lemma_row_gives(w, s);
                        }
                    }
                }
                r
            }
        }
    }

    /// Every word of what a term gives: of each of its values where it is a list.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) ==> worth(w, r, s, if lists { all_matches(word(), v) } else { own_matches(word(), v) }),
    )]
    fn each_word(&self, of: Term, lists: bool, at: ByteSpan) -> Term {
        let args = vec![of];
        proof_decl! { let ghost given = args@; }
        let mut made = Term::call("capture", args);
        proof_decl! { let ghost call = made.formal(); }
        made = made.with("pattern", WORD);
        proof_decl! { let ghost first = made.formal(); }
        made = made.with("dialect", "pcre");
        proof_decl! { let ghost second = made.formal(); }
        made = made.with("case", "exact");
        proof_decl! { let ghost third = made.formal(); }
        made = made.with("all", true);
        proof_decl! { let ghost fourth = made.formal(); }
        if lists {
            made = made.with("lists", "each");
        }
        proof! { lemma_captures(seq![call, first, second, third, fourth, made.formal()], given, lists); }
        let r = self.term_at(made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) implies worth(w, r, s, if lists { all_matches(word(), v) } else { own_matches(word(), v) }) by {
                let to = if lists { all_matches(word(), v) } else { own_matches(word(), v) };
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, to) by {
                    assert(says_term(made.formal(), x));
                    lemma_is_call(made.formal(), "capture"@, given, lists, x);
                    let f = x->Call_0;
                    let xs = x->Call_1;
                    lemma_every_match(made.formal(), word(), f);
                    assert(crate::made::each(given)->List_0[0] == of.formal());
                    assert(says_term(of.formal(), xs[0]));
                    let values = seq![v];
                    if lists {
                        lemma_each_matched(w.env, word(), v, values);
                    } else {
                        lemma_one_matched(w.env, word(), v, values);
                    }
                    lemma_call_gives(w, f, xs, lists, s, values, to);
                }
            }
        }
        r
    }

    /// Whether one of the values of a term meets a predicate, which knows it as
    /// `e`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, hold: spec_fn(Value) -> bool|
                #![trigger worth(w, of, s, v), each_meets(w, meets, s, v, hold)]
                worth(w, of, s, v) && each_meets(w, meets, s, v, hold) ==> true_when(w, r, s, !(v is Missing) && exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])),
    )]
    pub fn some(&self, of: Term, meets: Predicate, at: ByteSpan) -> Predicate {
        let some = Predicate::some(of, "e", meets);
        let placed = self.at(some, at);
        let settled = Predicate::settle(placed);
        let r = self.at(settled, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, hold: spec_fn(Value) -> bool|
                #![trigger worth(w, of, s, v), each_meets(w, meets, s, v, hold)]
                worth(w, of, s, v) && each_meets(w, meets, s, v, hold) implies true_when(w, r, s, !(v is Missing) && exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])) by {
                let so = !(v is Missing) && exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, so) by {
                    assert(says(settled.formal(), p));
                    let inner = *p->Settle_0;
                    assert(says(placed.formal(), inner));
                    assert(says(some.formal(), inner));
                    let own = *inner->Some_2;
                    assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies tells(w, own, #[trigger] here.element(i as nat, "e"@, listed(v)[i]), hold(listed(v)[i])) by {
                        assert(true_when(w, meets, here.element(i as nat, "e"@, listed(v)[i]), hold(listed(v)[i])));
                    }
                    lemma_some_tells(w, inner->Some_0, "e"@, own, s, v, hold);
                    lemma_settle_tells(w, inner, s, so);
                }
            }
        }
        r
    }

    /// The value that `some` is at.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, r, s, v) <== s.elements.contains_key("e"@) && s.elements["e"@] == v,
    )]
    pub fn element(&self, at: ByteSpan) -> Term {
        let r = self.term_at(Term::element("e"), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| s.elements.contains_key("e"@) && s.elements["e"@] == v implies #[trigger] worth(w, r, s, v) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    lemma_plain_gives(w, x, s, v);
                }
            }
        }
        r
    }
}

verus! {

/// Whether a predicate is true of each value of a list exactly when it holds,
/// where that is the element `e`.
pub open spec fn each_meets(
    w: World,
    p: Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
) -> bool {
    forall|i: int, here: Scope|
        0 <= i < listed(v).len() && alike(here, at) ==> true_when(
            w,
            p,
            #[trigger] here.element(i as nat, "e"@, listed(v)[i]),
            hold(listed(v)[i]),
        )
}

/// What `each_word` writes, one option after the other, is a call that gives
/// every word.
proof fn lemma_captures(parts: Seq<formal::Json>, given: Seq<Term>, lists: bool)
    requires
        parts.len() == 6,
        parts[0] == call_json("capture"@, crate::made::each(given)),
        put_in(parts[0], "pattern"@, formal::Json::Str(word()), parts[1]),
        put_in(parts[1], "dialect"@, formal::Json::Str("pcre"@), parts[2]),
        put_in(parts[2], "case"@, formal::Json::Str("exact"@), parts[3]),
        put_in(parts[3], "all"@, formal::Json::Bool(true), parts[4]),
        if lists {
            put_in(parts[4], "lists"@, formal::Json::Str("each"@), parts[5])
        } else {
            parts[5] == parts[4]
        },
    ensures
        is_call(parts[5], "capture"@, given, lists),
        writes_every_match(parts[5], word()),
{
    letters!["call" "args" "pattern" "dialect" "case" "all" "lists" "field" "const" "flags" "group"
        "no_match" "max"];
    let all = parts[0]->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
}

} // verus!
#[verus_verify]
impl Lower<'_, '_> {
    /// A word that matches a pattern.
    #[verus_spec(r =>
        requires
            !(of is Text),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_a_row(q, of, seq![part@], case.case(q))),
    )]
    fn one_word(&self, of: Searched, part: &[Letter], case: Letters, at: ByteSpan) -> Predicate {
        let read = self.reads(of, at);
        let each = self.each_word(read, true, at);
        let one = scan::glob(part);
        let patterns = vec![one];
        let r = self.takes(each, Asking::Glob, case, &patterns, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_a_row(q, of, seq![part@], case.case(q))) by {
                let v = searched(q, of);
                assert(worth(w, read, s, v));
                assert(worth(w, each, s, all_matches(word(), v)));
                assert(patterns@ =~= seq![one]);
                lemma_one_word(q, of, part@, case.case(q), patterns@);
            }
        }
        r
    }

    /// Words that follow each other, each matching its pattern.
    #[verus_spec(r =>
        requires
            !(of is Text),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_a_row(q, of, terms(parts@), case.case(q))),
    )]
    fn in_a_row(
        &self,
        of: Searched,
        parts: &[Vec<Letter>],
        case: Letters,
        at: ByteSpan,
    ) -> Predicate {
        if parts.len() == 1 {
            proof! { assert(terms(parts@) =~= seq![parts@[0]@]); }
            return self.one_word(of, &parts[0], case, at);
        }
        let element = self.element(at);
        let each = self.each_word(element, false, at);
        let space = self.term_at(Term::text(" "), at);
        let args = vec![each, space];
        proof_decl! { let ghost given = args@; }
        let call = Term::call("join", args);
        let together = self.term_at(call, at);
        let patterns = vec![row_expression(parts)];
        let meets = self.takes(together, Asking::Regex(false), case, &patterns, at);
        let read = self.reads(of, at);
        let r = self.some(read, meets, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_a_row(q, of, terms(parts@), case.case(q))) by {
                let v = searched(q, of);
                assert(worth(w, read, s, v));
                let hold = |one: Value| in_order(q, terms(parts@), case.case(q), one);
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies true_when(w, meets, #[trigger] here.element(i as nat, "e"@, listed(v)[i]), hold(listed(v)[i])) by {
                    let there = here.element(i as nat, "e"@, listed(v)[i]);
                    let one = listed(v)[i];
                    assert(self.fits(q, w, there));
                    assert(worth(w, element, there, one));
                    assert(worth(w, each, there, own_matches(word(), one)));
                    lemma_text_worth(w, space, there, " "@);
                    assert(given =~= seq![each, space]);
                    lemma_joined_worth(w, call, given, there, one);
                    assert(worth(w, together, there, matches_joined(word(), one, " "@)));
                    assert(patterns@.len() == 1 && patterns@[0]@ == row_of(terms(parts@)));
                    lemma_in_order(q, terms(parts@), case.case(q), one, patterns@);
                }
                assert(each_meets(w, meets, s, v, hold));
                lemma_row(q, of, terms(parts@), case.case(q), hold);
            }
        }
        r
    }

    /// Words of one text that is searched, one for each pattern, wherever they
    /// stand in it.
    #[verus_spec(r =>
        requires
            !(of is Text),
            parts.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_any_order(q, of, terms(parts@), case.case(q))),
    )]
    fn in_any_order(
        &self,
        of: Searched,
        parts: &[Vec<Letter>],
        case: Letters,
        at: ByteSpan,
    ) -> Predicate {
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && s.elements.contains_key("e"@) && 0 <= k < i ==> true_when(w, tests@[k], s, word_of(parts@[k]@, case.case(q), s.elements["e"@])),
            decreases parts.len() - i
        ))]
        while i < parts.len() {
            let element = self.element(at);
            let each = self.each_word(element, false, at);
            let one = scan::glob(&parts[i]);
            let patterns = vec![one];
            let test = self.takes(each, Asking::Glob, case, &patterns, at);
            proof_decl! { let ghost (before, new) = (tests@, test); }
            tests.push(test);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && s.elements.contains_key("e"@) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, word_of(parts@[k]@, case.case(q), s.elements["e"@])) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    } else {
                        let v = s.elements["e"@];
                        assert(worth(w, element, s, v));
                        assert(worth(w, each, s, own_matches(word(), v)));
                        assert(patterns@ =~= seq![one]);
                        lemma_word_of(q, parts@[k]@, case.case(q), v, patterns@);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let meets = self.all(tests, at);
        let read = self.reads(of, at);
        let r = self.some(read, meets, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_any_order(q, of, terms(parts@), case.case(q))) by {
                let v = searched(q, of);
                let k = case.case(q);
                let all = terms(parts@);
                let hold = |one: Value| forall|n: int| 0 <= n < parts@.len() ==> word_of((#[trigger] parts@[n])@, k, one);
                assert(worth(w, read, s, v));
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies true_when(w, meets, #[trigger] here.element(i as nat, "e"@, listed(v)[i]), hold(listed(v)[i])) by {
                    let there = here.element(i as nat, "e"@, listed(v)[i]);
                    let one = listed(v)[i];
                    assert(self.fits(q, w, there));
                    let each = Seq::new(parts@.len(), |n: int| word_of(parts@[n]@, k, one));
                    assert(each_when(w, given, there, each));
                    assert((forall|n: int| 0 <= n < each.len() ==> each[n]) == hold(one)) by {
                        if forall|n: int| 0 <= n < each.len() ==> each[n] {
                            assert forall|n: int| 0 <= n < parts@.len() implies word_of((#[trigger] parts@[n])@, k, one) by {
                                assert(each[n]);
                            }
                        }
                    }
                }
                assert(each_meets(w, meets, s, v, hold));
                let is = |t: Text| forall|n: int| 0 <= n < all.len() ==> meaning::a_word(t, #[trigger] all[n], k);
                assert forall|one: Value| #[trigger] hold(one) == (as_text(one) matches Some(t) && is(t)) by {
                    if hold(one) {
                        assert(word_of(parts@[0]@, k, one));
                        assert forall|n: int| 0 <= n < all.len() implies meaning::a_word(as_text(one)->0, #[trigger] all[n], k) by {
                            assert(word_of(parts@[n]@, k, one));
                        }
                    }
                    if as_text(one) matches Some(t) && is(t) {
                        assert forall|n: int| 0 <= n < parts@.len() implies word_of((#[trigger] parts@[n])@, k, one) by {
                            assert(meaning::a_word(as_text(one)->0, all[n], k));
                        }
                    }
                }
                lemma_some_value(q, of, is, hold);
            }
        }
        r
    }

    /// A word for each pattern, each in any of the texts that are searched.
    #[verus_spec(r =>
        requires
            !(of is Text),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_any_text(q, of, terms(parts@), case.case(q))),
    )]
    fn in_any_text(
        &self,
        of: Searched,
        parts: &[Vec<Letter>],
        case: Letters,
        at: ByteSpan,
    ) -> Predicate {
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !(of is Text),
                i <= parts.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, tests@[k], s, meaning::in_a_row(q, of, seq![parts@[k]@], case.case(q))),
            decreases parts.len() - i
        ))]
        while i < parts.len() {
            let test = self.one_word(of, &parts[i], case, at);
            proof_decl! { let ghost before = tests@; }
            tests.push(test);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, meaning::in_a_row(q, of, seq![parts@[k]@], case.case(q))) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let r = self.all(tests, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_any_text(q, of, terms(parts@), case.case(q))) by {
                let k = case.case(q);
                let all = terms(parts@);
                let each = Seq::new(parts@.len(), |n: int| meaning::in_a_row(q, of, seq![all[n]], k));
                assert(each_when(w, given, s, each));
                assert((forall|n: int| 0 <= n < each.len() ==> each[n]) == meaning::in_any_text(q, of, all, k)) by {
                    if forall|n: int| 0 <= n < each.len() ==> each[n] {
                        assert forall|n: int| 0 <= n < all.len() implies meaning::in_a_row(q, of, seq![#[trigger] all[n]], k) by {
                            assert(each[n]);
                        }
                    }
                }
            }
        }
        r
    }

    /// A term with wildcards anywhere in what a search reads.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::anywhere(q, of, term@, case.case(q))),
    )]
    fn anywhere(&self, of: Searched, term: &[Letter], case: Letters, at: ByteSpan) -> Predicate {
        let read = self.reads(of, at);
        let own = scan::glob(term);
        let patterns = vec![between("*", &own, "*")];
        let r = self.takes(read, Asking::Glob, case, &patterns, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::anywhere(q, of, term@, case.case(q))) by {
                let v = searched(q, of);
                assert(worth(w, read, s, v));
                let k = case.case(q);
                reveal_strlit("*");
                assert("*"@ =~= seq!['*']);
                lemma_glob_between(term@, k);
                assert(patterns@.len() == 1);
                lemma_one_pattern(q, Asking::Glob, k, patterns@, v);
                lemma_same(v, |t: Text| Asking::Glob.takes(q, k, t, patterns@[0]@), |t: Text| glob(fold(k, t), seq![Piece::Run] + meaning::pattern(term@, k) + seq![Piece::Run]));
            }
        }
        r
    }

    /// The same from where a word may start to where one may end, `?` being a
    /// special character or a space.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::between_words(q, of, term@, any@, case.case(q))),
    )]
    fn between_words(
        &self,
        of: Searched,
        term: &[Letter],
        any: &str,
        case: Letters,
        at: ByteSpan,
    ) -> Predicate {
        let read = self.reads(of, at);
        let own = scan::expression(term, any, r"(?-i:[^\p{L}\p{M}\p{N}])");
        let patterns = vec![between(
            r"(?:^|(?-i:[^\p{L}\p{M}\p{N}_]))",
            &own,
            r"(?:(?-i:[^\p{L}\p{M}\p{N}_])|$)",
        )];
        let r = self.takes(read, Asking::Regex(false), case, &patterns, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::between_words(q, of, term@, any@, case.case(q))) by {
                let v = searched(q, of);
                assert(worth(w, read, s, v));
                let k = case.case(q);
                assert(patterns@.len() == 1);
                lemma_one_pattern(q, Asking::Regex(false), k, patterns@, v);
                lemma_same(v, |t: Text| Asking::Regex(false).takes(q, k, t, patterns@[0]@), |t: Text| meaning::matches(r"(?:^|(?-i:[^\p{L}\p{M}\p{N}_]))"@ + meaning::expression(term@, any@, r"(?-i:[^\p{L}\p{M}\p{N}])"@) + r"(?:(?-i:[^\p{L}\p{M}\p{N}_])|$)"@, k, false, t));
            }
        }
        r
    }

    /// A search of a term with wildcards.
    #[verus_spec(r =>
        requires
            !(of is Text),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_pattern(q, of, term@)),
    )]
    pub fn pattern(&self, of: Searched, term: &[Letter], at: ByteSpan) -> Predicate {
        let case = case_of(&scan::text(term));
        if scan::twice(term, '*') {
            let anywhere = self.anywhere(of, term, case, at);
            let at_words = self.between_words(of, term, ".*", case, at);
            return self.either("double_star", anywhere, at_words, at);
        }
        let any_character = self.wildcards(of, term, case, at);
        if !scan::has(term, '?') {
            return any_character;
        }
        // `?` for a letter or a digit is not said.
        let special = self.between_words(of, term, r"(?-i:[\p{L}\p{M}\p{N}_])*", case, at);
        self.either("question_mark", any_character, special, at)
    }

    /// What a pattern's `*` and `?` match, `?` being any character.
    #[verus_spec(r =>
        requires
            !(of is Text),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, by_words(q, of, term@, case.case(q))),
    )]
    fn wildcards(&self, of: Searched, term: &[Letter], case: Letters, at: ByteSpan) -> Predicate {
        // An escaped space joins words; the query's own spaces ended the term.
        let parts = scan::segments(term);
        if parts.is_empty() {
            return self.anywhere(of, term, case, at);
        }
        if scan::each_one_word(&parts) {
            return self.in_a_row(of, &parts, case, at);
        }
        // The pattern is one of a word as it stands, or is cut at its separators as
        // the page says of a query, or is one of the whole text, or asks for the
        // words between its separators wherever one text has them, or the event.
        let cut = scan::cut(&parts);
        let all = self.readings(of, term, &parts, &cut, case, at);
        let why = unknown("wildcard_separators");
        proof_decl! { let ghost given = all@; }
        let r = self.one_of(&why, all, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, by_words(q, of, term@, case.case(q))) by {
                let k = case.case(q);
                let hold = heard(q, of, terms(parts@), terms(cut@), term@, k);
                assert(each_when(w, given, s, hold));
                lemma_by_words(q, of, term@, terms(parts@), terms(cut@), k);
            }
        }
        r
    }

    /// The readings of a pattern that is not of one word, in the order in which
    /// `by_words` picks among them.
    #[verus_spec(r =>
        requires
            !(of is Text),
            parts.len() > 0,
        ensures
            r@.len() == 5,
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> each_when(w, r@, s, heard(q, of, terms(parts@), terms(cut@), term@, case.case(q))),
    )]
    fn readings(
        &self,
        of: Searched,
        term: &[Letter],
        parts: &[Vec<Letter>],
        cut: &[Vec<Letter>],
        case: Letters,
        at: ByteSpan,
    ) -> Vec<Predicate> {
        let first = self.in_a_row(of, parts, case, at);
        let second = if cut.is_empty() {
            self.in_a_row(of, parts, case, at)
        } else {
            self.in_a_row(of, cut, case, at)
        };
        let third = self.anywhere(of, term, case, at);
        let fourth = if cut.is_empty() {
            self.in_a_row(of, parts, case, at)
        } else {
            self.in_any_order(of, cut, case, at)
        };
        let fifth = if cut.is_empty() {
            self.in_a_row(of, parts, case, at)
        } else {
            self.in_any_text(of, cut, case, at)
        };
        let r = vec![first, second, third, fourth, fifth];
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies each_when(w, r@, s, heard(q, of, terms(parts@), terms(cut@), term@, case.case(q))) by {
                assert(r@ =~= seq![first, second, third, fourth, fifth]);
            }
        }
        r
    }

    /// A search of some words.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_words(q, of, text@, part)),
    )]
    pub fn words(&self, of: Searched, text: &str, part: WordPart, at: ByteSpan) -> Predicate {
        if scan::count_words(text) == 0 {
            // A value without a word: nothing, or everything with a text.
            let nothing = self.literal(false, at);
            let any = if matches!(of, Searched::All) {
                self.literal(true, at)
            } else {
                let field = self.field("message", at);
                self.present(field, at)
            };
            let r = self.either("no_words", nothing, any, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::has_words(q, of, text@, part)) by {
                    assert(true_when(w, nothing, s, false));
                    assert(true_when(w, any, s, of is All || crate::told::there(value_of(q, "message"@)))) by {
                        if of is All {
                            assert(true_when(w, any, s, true));
                        }
                    }
                }
            }
            return r;
        }
        let read = self.reads(of, at);
        let case = case_of(text);
        let given = vec![text.to_owned()];
        let r = self.takes(read, Asking::Words(part), case, &given, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::has_words(q, of, text@, part)) by {
                let v = searched(q, of);
                assert(worth(w, read, s, v));
                let k = text_case(q, text@);
                assert(case.case(q) == k);
                assert(given@.len() == 1 && given@[0]@ == text@);
                lemma_one_pattern(q, Asking::Words(part), k, given@, v);
                lemma_same(v, |t: Text| Asking::Words(part).takes(q, k, t, given@[0]@), |t: Text| opentide_semantics::text::has_word(q.own, "uax29"@, part, fold(k, t), fold(k, text@)));
            }
        }
        r
    }

    /// Each word of a text, each in any of the texts that are searched.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::each_word(q, of, text@)),
    )]
    fn each_of(&self, of: Searched, text: &str, at: ByteSpan) -> Predicate {
        let own = scan::own_words(text);
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= own.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, tests@[k], s, meaning::has_words(q, of, own@[k]@, WordPart::Phrase)),
            decreases own.len() - i
        ))]
        while i < own.len() {
            let found = self.words(of, &own[i], WordPart::Phrase, at);
            proof_decl! { let ghost before = tests@; }
            tests.push(found);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, meaning::has_words(q, of, own@[k]@, WordPart::Phrase)) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let r = self.all(tests, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::each_word(q, of, text@)) by {
                let all = cut(text@, uax29(text@));
                let each = Seq::new(own@.len(), |n: int| meaning::has_words(q, of, own@[n]@, WordPart::Phrase));
                assert(each_when(w, given, s, each));
                assert((forall|n: int| 0 <= n < each.len() ==> each[n]) == meaning::each_word(q, of, text@)) by {
                    if forall|n: int| 0 <= n < each.len() ==> each[n] {
                        assert forall|n: int| 0 <= n < all.len() implies meaning::has_words(q, of, #[trigger] all[n], WordPart::Phrase) by {
                            assert(own@[n]@ == all[n]);
                            assert(each[n]);
                        }
                    }
                    if meaning::each_word(q, of, text@) {
                        assert forall|n: int| 0 <= n < each.len() implies each[n] by {
                            assert(own@[n]@ == all[n]);
                        }
                    }
                }
            }
        }
        r
    }

    /// A search of a term without wildcards.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_several(q, of, term@, phrase)),
    )]
    pub fn several(&self, of: Searched, term: &[Letter], phrase: bool, at: ByteSpan) -> Predicate {
        let text = scan::text(term);
        let row = self.words(of, &text, WordPart::Phrase, at);
        if scan::settled(term, phrase) {
            return row;
        }
        // Several words without quotes: side by side, or anywhere in one text, or
        // in the event.
        let one = self.words(of, &text, WordPart::AllWords, at);
        let any = self.each_of(of, &text, at);
        let all = vec![row, one, any];
        proof_decl! { let ghost given = all@; }
        let r = self.one_of(&unknown("term_words"), all, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::has_several(q, of, term@, phrase)) by {
                let hold = seq![
                    meaning::has_words(q, of, text@, WordPart::Phrase),
                    meaning::has_words(q, of, text@, WordPart::AllWords),
                    meaning::each_word(q, of, text@),
                ];
                assert(given =~= seq![row, one, any]);
                assert(each_when(w, given, s, hold));
            }
        }
        r
    }

    /// Whether the element `e` has some words.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && s.elements.contains_key("e"@) ==> true_when(w, r, s, words_of_value(q, part, text@, s.elements["e"@])),
    )]
    fn element_has(&self, text: &str, part: WordPart, at: ByteSpan) -> Predicate {
        let element = self.element(at);
        let case = case_of(text);
        let given = vec![text.to_owned()];
        let r = self.takes(element, Asking::Words(part), case, &given, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && s.elements.contains_key("e"@) implies true_when(w, r, s, words_of_value(q, part, text@, s.elements["e"@])) by {
                let v = s.elements["e"@];
                assert(worth(w, element, s, v));
                let k = text_case(q, text@);
                assert(case.case(q) == k);
                assert(given@.len() == 1 && given@[0]@ == text@);
                lemma_one_pattern(q, Asking::Words(part), k, given@, v);
                lemma_same(v, |t: Text| Asking::Words(part).takes(q, k, t, given@[0]@), |t: Text| opentide_semantics::text::has_word(q.own, "uax29"@, part, fold(k, t), fold(k, text@)));
            }
        }
        r
    }

    /// Whether the element `e` has what a side of `&&` asks for.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && s.elements.contains_key("e"@) ==> true_when(w, r, s, meaning::side_in(q, side@, s.elements["e"@])),
    )]
    fn side_in(&self, side: &[Letter], at: ByteSpan) -> Predicate {
        let text = scan::text(side);
        if scan::count_words(&text) == 0 {
            let nothing = self.literal(false, at);
            let any = self.literal(true, at);
            let r = self.either("no_words", nothing, any, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && s.elements.contains_key("e"@) implies true_when(w, r, s, meaning::side_in(q, side@, s.elements["e"@])) by {
                    assert(true_when(w, nothing, s, false));
                    assert(true_when(w, any, s, true));
                }
            }
            return r;
        }
        let row = self.element_has(&text, WordPart::Phrase, at);
        if scan::settled(side, scan::quoted(side)) {
            return row;
        }
        // In one text, "anywhere in the event" is anywhere in it.
        let one = self.element_has(&text, WordPart::AllWords, at);
        let any = self.element_has(&text, WordPart::AllWords, at);
        let all = vec![row, one, any];
        proof_decl! { let ghost given = all@; }
        let r = self.one_of(&unknown("term_words"), all, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && s.elements.contains_key("e"@) implies true_when(w, r, s, meaning::side_in(q, side@, s.elements["e"@])) by {
                let v = s.elements["e"@];
                let hold = seq![
                    words_of_value(q, WordPart::Phrase, text@, v),
                    words_of_value(q, WordPart::AllWords, text@, v),
                    words_of_value(q, WordPart::AllWords, text@, v),
                ];
                assert(given =~= seq![row, one, any]);
                assert(each_when(w, given, s, hold));
            }
        }
        r
    }

    /// Whether one value that is searched has every side.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_one_value(q, of, terms(sides@))),
    )]
    fn in_one_value(&self, of: Searched, sides: &[Vec<Letter>], at: ByteSpan) -> Predicate {
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sides.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && s.elements.contains_key("e"@) && 0 <= k < i ==> true_when(w, tests@[k], s, meaning::side_in(q, sides@[k]@, s.elements["e"@])),
            decreases sides.len() - i
        ))]
        while i < sides.len() {
            let test = self.side_in(&sides[i], at);
            proof_decl! { let ghost before = tests@; }
            tests.push(test);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && s.elements.contains_key("e"@) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, meaning::side_in(q, sides@[k]@, s.elements["e"@])) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let meets = self.all(tests, at);
        let read = self.reads(of, at);
        let r = self.some(read, meets, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_one_value(q, of, terms(sides@))) by {
                let v = searched(q, of);
                let all = terms(sides@);
                let hold = |one: Value| meaning::has_sides(q, all, one);
                assert(worth(w, read, s, v));
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies true_when(w, meets, #[trigger] here.element(i as nat, "e"@, listed(v)[i]), hold(listed(v)[i])) by {
                    let there = here.element(i as nat, "e"@, listed(v)[i]);
                    let one = listed(v)[i];
                    assert(self.fits(q, w, there));
                    let each = Seq::new(sides@.len(), |n: int| meaning::side_in(q, all[n], one));
                    assert(each_when(w, given, there, each)) by {
                        assert forall|n: int| 0 <= n < given.len() implies true_when(w, #[trigger] given[n], there, each[n]) by {
                            assert(all[n] == sides@[n]@);
                        }
                    }
                    assert((forall|n: int| 0 <= n < each.len() ==> each[n]) == hold(one)) by {
                        if forall|n: int| 0 <= n < each.len() ==> each[n] {
                            assert forall|n: int| 0 <= n < all.len() implies meaning::side_in(q, #[trigger] all[n], one) by {
                                assert(each[n]);
                            }
                        }
                    }
                }
                assert(each_meets(w, meets, s, v, hold));
                assert((!(v is Missing) && exists|i: int| 0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])) == meaning::in_one_value(q, of, all)) by {
                    if meaning::in_one_value(q, of, all) {
                        let i = choose|i: int| 0 <= i < listed(v).len() && meaning::has_sides(q, all, #[trigger] listed(v)[i]);
                        assert(hold(listed(v)[i]));
                    }
                }
            }
        }
        r
    }

    /// A term without an operator in it.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_one(q, of, term@, phrase)),
    )]
    fn one(&self, of: Searched, term: &[Letter], phrase: bool, at: ByteSpan) -> Predicate {
        if scan::starred(term) {
            return if matches!(of, Searched::Message) {
                self.presence(Some("message"), at)
            } else {
                self.literal(true, at)
            };
        }
        if scan::wild(term) {
            return self.pattern(for_wildcards(of), term, at);
        }
        self.several(of, term, phrase, at)
    }

    /// A term without a field or a `!` in it.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_term(q, term@, phrase)),
    )]
    fn term(&self, term: &[Letter], phrase: bool, at: ByteSpan) -> Predicate {
        match scan::around_and(term) {
            Some(sides) => self.both_sides(Searched::Text, term, &sides, at),
            None => self.one(Searched::Text, term, phrase, at),
        }
    }

    /// `a&&b`, cut into its sides.
    #[verus_spec(r =>
        requires
            terms(sides@) == meaning::sides(term@, term@.len()),
            sides.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_both(q, of, term@)),
    )]
    pub fn both_sides(
        &self,
        of: Searched,
        term: &[Letter],
        sides: &[Vec<Letter>],
        at: ByteSpan,
    ) -> Predicate {
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sides.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, tests@[k], s, meaning::has_one(q, of, sides@[k]@, meaning::quoted(sides@[k]@))),
            decreases sides.len() - i
        ))]
        while i < sides.len() {
            let side = &sides[i];
            let test = self.one(of, side, scan::quoted(side), at);
            proof_decl! { let ghost before = tests@; }
            tests.push(test);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, meaning::has_one(q, of, sides@[k]@, meaning::quoted(sides@[k]@))) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let apart = self.all(tests, at);
        // `&&` is AND, or asks that one text has both.
        let together = if scan::wild(term) {
            let case = case_of(&scan::text(term));
            self.in_any_order(for_wildcards(of), sides, case, at)
        } else {
            self.in_one_value(of, sides, at)
        };
        let r = self.either("glued_and", apart, together, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::has_both(q, of, term@)) by {
                let all = terms(sides@);
                let each = Seq::new(sides@.len(), |n: int| meaning::has_one(q, of, all[n], meaning::quoted(all[n])));
                assert(each_when(w, given, s, each)) by {
                    assert forall|n: int| 0 <= n < given.len() implies true_when(w, #[trigger] given[n], s, each[n]) by {
                        assert(all[n] == sides@[n]@);
                    }
                }
                let so = forall|n: int| 0 <= n < each.len() ==> each[n];
                assert(true_when(w, apart, s, so));
                assert(so == (forall|k: int| 0 <= k < all.len() ==> meaning::has_one(q, of, #[trigger] all[k], meaning::quoted(all[k])))) by {
                    if so {
                        assert forall|k: int| 0 <= k < all.len() implies meaning::has_one(q, of, #[trigger] all[k], meaning::quoted(all[k])) by {
                            assert(each[k]);
                        }
                    }
                }
            }
        }
        r
    }

    /// Free text with one `!`: the words before it without those behind it, nothing, or
    /// all of it, nobody says which.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, bang_of(q, value@, rest@, term@)),
    )]
    fn banged(
        &self,
        term: &[Letter],
        value: &[Letter],
        rest: &[Letter],
        at: ByteSpan,
    ) -> Predicate {
        let has = self.term(value, false, at);
        let other = self.term(rest, false, at);
        let not = self.not(other, at);
        let split = self.both(has, not, at);
        // Or it finds nothing, or the `!` only separates words.
        let nothing = self.literal(false, at);
        let whole = self.term(term, false, at);
        let why = unknown("bang_in_text");
        let all = vec![split, nothing, whole];
        proof_decl! { let ghost given = all@; }
        let r = self.one_of(&why, all, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, bang_of(q, value@, rest@, term@)) by {
                let a = meaning::has_term(q, value@, false);
                let b = meaning::has_term(q, rest@, false);
                assert(true_when(w, has, s, a));
                assert(true_when(w, other, s, b));
                assert(true_when(w, not, s, !b));
                assert(true_when(w, split, s, a && !b));
                let hold = seq![a && !b, false, meaning::has_term(q, term@, false)];
                assert(given =~= seq![split, nothing, whole]);
                assert(each_when(w, given, s, hold));
            }
        }
        r
    }

    /// Free text whose quotes are settled.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, free_of(q, term@, phrase, at, negated)),
    )]
    fn settled(&self, term: &[Letter], phrase: bool, at: ByteSpan, negated: bool) -> Predicate {
        if scan::has(term, '~') || scan::has(term, '^') {
            return self.boxed("~", Why::Closed, at);
        }
        if scan::crossed(term, negated) {
            return self.boxed("&&", Why::Closed, at);
        }
        if !scan::has(term, '!') {
            return self.term(term, phrase, at);
        }
        match scan::around_bang(term) {
            Some((value, rest)) => self.banged(term, &value, &rest, at),
            None => self.boxed("!", Why::Closed, at),
        }
    }

    /// Free text: a term or a phrase that no field stands before. `negated` says
    /// whether a negation does.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::free_letters(q, term@, at, negated)),
    )]
    pub fn free(&self, term: &[Letter], at: ByteSpan, negated: bool) -> Predicate {
        let phrase = scan::alone(term);
        let grouped = self.settled(&scan::grouped(term), phrase, at, negated);
        if !scan::glued(term) {
            return grouped;
        }
        // Quotes glued to a term group its text, or are characters of it.
        let kept = self.settled(&scan::as_characters(term), phrase, at, negated);
        self.either("glued_quotes", grouped, kept, at)
    }
}

verus! {

/// `has_pattern` without `**` and with `?` for any character.
pub open spec fn by_words(q: Asked, of: Searched, term: Seq<Letter>, case: Case) -> bool {
    let parts = meaning::segments(term, term.len());
    if parts.len() == 0 {
        meaning::anywhere(q, of, term, case)
    } else if forall|i: int| 0 <= i < parts.len() ==> meaning::one_word(#[trigger] parts[i]) {
        meaning::in_a_row(q, of, parts, case)
    } else {
        let cut = meaning::begun(meaning::ended(meaning::all_words(parts)));
        let nth = meaning::picks(q, meaning::open_name("wildcard_separators"@), 5);
        if nth == 0 || (nth != 2 && cut.len() == 0) {
            meaning::in_a_row(q, of, parts, case)
        } else if nth == 1 {
            meaning::in_a_row(q, of, cut, case)
        } else if nth == 2 {
            meaning::anywhere(q, of, term, case)
        } else if nth == 3 {
            meaning::in_any_order(q, of, cut, case)
        } else {
            meaning::in_any_text(q, of, cut, case)
        }
    }
}

/// What each reading of a pattern of several words says, in the order of `by_words`.
spec fn heard(
    q: Asked,
    of: Searched,
    parts: Seq<Seq<Letter>>,
    cut: Seq<Seq<Letter>>,
    term: Seq<Letter>,
    case: Case,
) -> Seq<bool> {
    let row = meaning::in_a_row(q, of, parts, case);
    seq![
        row,
        if cut.len() == 0 {
            row
        } else {
            meaning::in_a_row(q, of, cut, case)
        },
        meaning::anywhere(q, of, term, case),
        if cut.len() == 0 {
            row
        } else {
            meaning::in_any_order(q, of, cut, case)
        },
        if cut.len() == 0 {
            row
        } else {
            meaning::in_any_text(q, of, cut, case)
        },
    ]
}

/// `by_words` of such a pattern is the reading that is picked.
proof fn lemma_by_words(
    q: Asked,
    of: Searched,
    term: Seq<Letter>,
    parts: Seq<Seq<Letter>>,
    cut: Seq<Seq<Letter>>,
    case: Case,
)
    requires
        parts == meaning::segments(term, term.len()),
        parts.len() > 0,
        !(forall|i: int| 0 <= i < parts.len() ==> meaning::one_word(#[trigger] parts[i])),
        cut == meaning::begun(meaning::ended(meaning::all_words(parts))),
    ensures
        by_words(q, of, term, case) == heard(q, of, parts, cut, term, case)[meaning::picks(
            q,
            meaning::open_name("wildcard_separators"@),
            5,
        )],
{
    // Only which reading is picked is looked at, not what a reading says.
    hide(meaning::segments);
    hide(meaning::one_word);
    hide(meaning::all_words);
    hide(meaning::ended);
    hide(meaning::begun);
    hide(meaning::anywhere);
    hide(meaning::in_a_row);
    hide(meaning::in_any_order);
    hide(meaning::in_any_text);
}

/// What free text with one `!` says of an event: `value` stands before it, `rest` behind.
pub open spec fn bang_of(
    q: Asked,
    value: Seq<Letter>,
    rest: Seq<Letter>,
    term: Seq<Letter>,
) -> bool {
    let nth = meaning::picks(q, meaning::open_name("bang_in_text"@), 3);
    if nth == 0 {
        meaning::has_term(q, value, false) && !meaning::has_term(q, rest, false)
    } else if nth == 1 {
        false
    } else {
        meaning::has_term(q, term, false)
    }
}

/// `free_letters` behind what its quotes are.
pub open spec fn free_of(
    q: Asked,
    term: Seq<Letter>,
    phrase: bool,
    at: ByteSpan,
    negated: bool,
) -> bool {
    if meaning::has(term, '~') || meaning::has(term, '^') {
        meaning::unsaid(q, "~"@, at)
    } else if meaning::crossed(term, negated) {
        meaning::unsaid(q, "&&"@, at)
    } else if !meaning::has(term, '!') {
        meaning::has_term(q, term, phrase)
    } else if meaning::one_bang(term) {
        bang_of(q, term.take(meaning::bang(term)), term.skip(meaning::bang(term) + 1), term)
    } else {
        meaning::unsaid(q, "!"@, at)
    }
}

/// Whether a value has some words.
spec fn words_of_value(q: Asked, part: WordPart, text: Text, v: Value) -> bool {
    let case = text_case(q, text);
    some_text(
        v,
        |s: Text|
            opentide_semantics::text::has_word(
                q.own,
                "uax29"@,
                part,
                fold(case, s),
                fold(case, text),
            ),
    )
}

/// Whether the words of one value match a row.
spec fn in_order(q: Asked, parts: Seq<Seq<Letter>>, case: Case, v: Value) -> bool {
    as_text(v) matches Some(s) && words_in(s).len() > 0 && meaning::matches(
        row_of(parts),
        case,
        false,
        joined(words_in(s), " "@),
    )
}

/// What is asked of one pattern alone.
pub proof fn lemma_one_pattern(q: Asked, asks: Asking, case: Case, patterns: Seq<String>, v: Value)
    requires
        patterns.len() == 1,
    ensures
        some_text(v, |t: Text| one_takes(q, asks, case, patterns, t)) == some_text(
            v,
            |t: Text| asks.takes(q, case, t, patterns[0]@),
        ),
{
    lemma_same(
        v,
        |t: Text| one_takes(q, asks, case, patterns, t),
        |t: Text| asks.takes(q, case, t, patterns[0]@),
    );
}

/// The words of a text are the matches of a word's pattern.
proof fn lemma_words_in(s: Text)
    ensures
        words_in(s) =~= matches_in(word(), s).map_values(|v: Value| v->Str_0),
{
}

/// One word that matches a pattern.
proof fn lemma_one_word(
    q: Asked,
    of: Searched,
    part: Seq<Letter>,
    case: Case,
    patterns: Seq<String>,
)
    requires
        patterns.len() == 1,
        patterns[0]@ == scan::glob_of(part),
    ensures
        some_text(
            all_matches(word(), searched(q, of)),
            |t: Text| one_takes(q, Asking::Glob, case, patterns, t),
        ) == meaning::in_a_row(q, of, seq![part], case),
{
    let v = searched(q, of);
    let is = |t: Text| one_takes(q, Asking::Glob, case, patterns, t);
    let all = seq![part];
    let fits = |t: Text| glob(fold(case, t), meaning::pattern(all[0], case));
    lemma_glob_alone(part, case);
    assert forall|t: Text| #[trigger] is(t) == fits(t) by {
        assert(Asking::Glob.takes(q, case, t, patterns[0]@) == fits(t));
    }
    assert(some_text(all_matches(word(), v), is) == has_text(all_matches(word(), v), is));
    lemma_some_match(word(), v, is);
    let inner = |s: Text| some_match(word(), s, is);
    assert(has_text(v, inner) == some_text(v, inner));
    let asked = |s: Text|
        if all.len() == 1 {
            exists|i: int|
                0 <= i < words_in(s).len() && glob(
                    fold(case, #[trigger] words_in(s)[i]),
                    meaning::pattern(all[0], case),
                )
        } else {
            words_in(s).len() > 0 && meaning::matches(
                row_of(all),
                case,
                false,
                joined(words_in(s), " "@),
            )
        };
    assert forall|s: Text| #[trigger] inner(s) == asked(s) by {
        lemma_words_in(s);
        let found = matches_in(word(), s);
        if inner(s) {
            let k = choose|k: int| 0 <= k < found.len() && is((#[trigger] found[k])->Str_0);
            assert(fits(words_in(s)[k]));
        }
        if asked(s) {
            let i = choose|i: int|
                0 <= i < words_in(s).len() && glob(
                    fold(case, #[trigger] words_in(s)[i]),
                    meaning::pattern(all[0], case),
                );
            assert(is(found[i]->Str_0));
        }
    }
    lemma_same(v, inner, asked);
}

/// Whether a value is a text with a word that matches a pattern.
spec fn word_of(part: Seq<Letter>, case: Case, v: Value) -> bool {
    as_text(v) matches Some(s) && meaning::a_word(s, part, case)
}

/// What is asked of the words of one value.
proof fn lemma_word_of(q: Asked, part: Seq<Letter>, case: Case, v: Value, patterns: Seq<String>)
    requires
        patterns.len() == 1,
        patterns[0]@ == scan::glob_of(part),
    ensures
        some_text(own_matches(word(), v), |t: Text| one_takes(q, Asking::Glob, case, patterns, t))
            == word_of(part, case, v),
{
    let all = own_matches(word(), v);
    lemma_one_pattern(q, Asking::Glob, case, patterns, all);
    lemma_glob_alone(part, case);
    let is = |t: Text| Asking::Glob.takes(q, case, t, patterns[0]@);
    let fits = |t: Text| glob(fold(case, t), meaning::pattern(part, case));
    assert forall|t: Text| #[trigger] is(t) == fits(t) by {}
    lemma_same(all, is, fits);
    match as_text(v) {
        None => {
            assert(all is Missing);
        },
        Some(s) => {
            lemma_words_in(s);
            let found = matches_in(word(), s);
            if found.len() > 0 {
                lemma_matches_are_texts(word(), s);
                assert(all == Value::List(found));
                lemma_flat(found);
                assert(listed(one(all)) =~= found);
                if some_text(all, fits) {
                    let i = choose|i: int|
                        0 <= i < listed(one(all)).len() && (as_text(
                            #[trigger] listed(one(all))[i],
                        ) matches Some(t) && fits(t));
                    assert(fits(words_in(s)[i]));
                }
                if meaning::a_word(s, part, case) {
                    let i = choose|i: int|
                        0 <= i < words_in(s).len() && glob(
                            fold(case, #[trigger] words_in(s)[i]),
                            meaning::pattern(part, case),
                        );
                    assert(found[i] is Str);
                    assert(as_text(listed(one(all))[i]) == Some(words_in(s)[i]));
                }
            } else {
                assert(all is Missing);
                assert(words_in(s).len() == 0);
            }
        },
    }
}

/// The words of a value with a space between them.
proof fn lemma_joined_worth(w: World, call: Term, given: Seq<Term>, at: Scope, v: Value)
    requires
        given.len() == 2,
        worth(w, given[0], at, own_matches(word(), v)),
        worth(w, given[1], at, Value::Str(" "@)),
        forall|x: means::Term| #[trigger]
            says_term(call.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                crate::made::each(given),
                xs,
            ) && says_function(call_json("join"@, crate::made::each(given)), f)),
    ensures
        worth(w, call, at, matches_joined(word(), v, " "@)),
{
    let to = matches_joined(word(), v, " "@);
    assert forall|x: means::Term| #[trigger] says_term(call.formal(), x) implies gives(
        w,
        x,
        at,
        to,
    ) by {
        let (f, xs) = (x->Call_0, x->Call_1);
        lemma_plain_names("join"@, crate::made::each(given), f);
        let values = seq![own_matches(word(), v), Value::Str(" "@)];
        assert forall|i: int| 0 <= i < xs.len() implies gives(
            w,
            #[trigger] xs[i],
            at,
            values[i],
        ) by {
            assert(crate::made::each(given)->List_0[i] == given[i].formal());
            assert(worth(w, given[i], at, values[i]));
        }
        lemma_joined(w.env, word(), v, " "@, values);
        lemma_call_gives(w, f, xs, false, at, values, to);
    }
}

/// They match the row where they do.
proof fn lemma_in_order(
    q: Asked,
    parts: Seq<Seq<Letter>>,
    case: Case,
    v: Value,
    patterns: Seq<String>,
)
    requires
        patterns.len() == 1,
        patterns[0]@ == row_of(parts),
    ensures
        some_text(
            matches_joined(word(), v, " "@),
            |t: Text| one_takes(q, Asking::Regex(false), case, patterns, t),
        ) == in_order(q, parts, case, v),
{
    let all = matches_joined(word(), v, " "@);
    lemma_one_pattern(q, Asking::Regex(false), case, patterns, all);
    let is = |t: Text| Asking::Regex(false).takes(q, case, t, patterns[0]@);
    match as_text(v) {
        None => {
            assert(all is Missing);
        },
        Some(s) => {
            lemma_words_in(s);
            if words_in(s).len() > 0 {
                let own = matches_in(word(), s);
                assert(own.map_values(|v: Value| v->Str_0) =~= words_in(s));
                assert(all == Value::Str(joined(words_in(s), " "@)));
                let of = listed(one(all));
                assert(of[0] == all);
                assert(as_text(all) == Some(joined(words_in(s), " "@)));
                assert(some_text(all, is) == is(joined(words_in(s), " "@)));
            } else {
                assert(all is Missing);
            }
        },
    }
}

/// A search of each value that is read is true when one of them is a text that
/// is so.
proof fn lemma_some_value(
    q: Asked,
    of: Searched,
    is: spec_fn(Text) -> bool,
    hold: spec_fn(Value) -> bool,
)
    requires
        !(of is Text),
        forall|v: Value| #[trigger] hold(v) == (as_text(v) matches Some(s) && is(s)),
    ensures
        ({
            let v = searched(q, of);
            !(v is Missing) && exists|i: int|
                0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])
        }) == some_text(searched(q, of), is),
{
    let v = searched(q, of);
    match of {
        Searched::All => {
            let row = Value::Map(
                q.row.filter(|c: (Text, Value)| !opentide_semantics::value::own(c.0)),
            );
            lemma_leaves_are_flat(row);
            lemma_flat(opentide_semantics::value::leaves(row));
            assert(listed(one(v)) =~= listed(v));
        },
        _ => {
            opentide_semantics::value::lemma_one_is_settled(column(Value::Map(q.row), "message"@));
        },
    }
    let all = listed(v);
    if some_text(v, is) {
        let i = choose|i: int|
            0 <= i < listed(one(v)).len() && (as_text(#[trigger] listed(one(v))[i]) matches Some(s)
                && is(s));
        assert(hold(all[i]));
        if v is Missing {
            assert(as_text(all[i]) is None);
        }
    }
    if exists|i: int| 0 <= i < all.len() && hold(#[trigger] all[i]) {
        let i = choose|i: int| 0 <= i < all.len() && hold(#[trigger] all[i]);
        assert(as_text(listed(one(v))[i]) matches Some(s) && is(s));
    }
}

/// Several words in a row are so in one of the values.
proof fn lemma_row(
    q: Asked,
    of: Searched,
    parts: Seq<Seq<Letter>>,
    case: Case,
    hold: spec_fn(Value) -> bool,
)
    requires
        !(of is Text),
        parts.len() != 1,
        forall|v: Value| #[trigger] hold(v) == in_order(q, parts, case, v),
    ensures
        ({
            let v = searched(q, of);
            !(v is Missing) && exists|i: int|
                0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i])
        }) == meaning::in_a_row(q, of, parts, case),
{
    let is = |s: Text|
        if parts.len() == 1 {
            exists|i: int|
                0 <= i < words_in(s).len() && glob(
                    fold(case, #[trigger] words_in(s)[i]),
                    meaning::pattern(parts[0], case),
                )
        } else {
            words_in(s).len() > 0 && meaning::matches(
                row_of(parts),
                case,
                false,
                joined(words_in(s), " "@),
            )
        };
    assert(meaning::in_a_row(q, of, parts, case) == some_text(searched(q, of), is));
    assert forall|v: Value| #[trigger] hold(v) == (as_text(v) matches Some(s) && is(s)) by {
        assert(hold(v) == in_order(q, parts, case, v));
    }
    lemma_some_value(q, of, is, hold);
}

} // verus!

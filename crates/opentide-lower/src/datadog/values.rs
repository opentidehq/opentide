//! What a field has beside a term or a phrase, or several.
//!
//! What is proved: each test is true of an event exactly when `meaning` says
//! that the field has the value.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, glob};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compared::one_takes;
use super::compared::{Asking, Letters};
use super::fields::{a_tag, other_key, same};
use super::letters::{is_lower, is_upper};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, found, is_tag, key_of, other, some_text, value_case, value_of};
#[cfg(verus_keep_ghost)]
use super::place::each_when;
use super::place::{Lower, unknown};
use super::scan::{self, Letter};
#[cfg(verus_keep_ghost)]
use super::scan::{glob_of, lemma_glob_alone, terms};
use super::words::Searched;
#[cfg(verus_keep_ghost)]
use super::words::lemma_same;
use crate::form::{Predicate, Why};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use crate::words::WordPart;

/// How a value is written beside others.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
enum Written {
    /// As its text.
    Text,
    /// As a pattern of `*` and `?`.
    Glob,
    /// As an expression, `?` being a special character or a space.
    Special,
}

verus! {

/// The name of a field; none of `*`.
pub open spec fn named(name: Option<&str>) -> Option<Text> {
    match name {
        Some(name) => Some(name@),
        None => None,
    }
}

/// The text of a value so written.
spec fn written(how: Written, of: Seq<Letter>) -> Text {
    match how {
        Written::Text => meaning::text_of(of),
        Written::Glob => glob_of(of),
        Written::Special => meaning::expression(of, ".*"@, r"(?-i:[^\p{L}\p{M}\p{N}])"@),
    }
}

/// `attribute` of the column that the key names.
pub open spec fn column_has(q: Asked, name: Text, values: Seq<Seq<Letter>>) -> bool {
    let case = value_case(q, name, values);
    let special = other(q, "question_mark"@);
    some_text(
        value_of(q, name),
        |s: Text|
            exists|i: int|
                0 <= i < values.len() && meaning::is_value(
                    #[trigger] values[i],
                    case,
                    exists|i: int| 0 <= i < values.len() && meaning::wild(#[trigger] values[i]),
                    special && exists|i: int|
                        0 <= i < values.len() && meaning::has(#[trigger] values[i], '?'),
                    s,
                ),
    )
}

/// Whether one of some characters is so.
spec fn some_char(values: Seq<Seq<Letter>>, is: spec_fn(char) -> bool) -> bool {
    exists|i: int, j: int|
        0 <= i < values.len() && 0 <= j < meaning::text_of(values[i]).len() && is(
            #[trigger] meaning::text_of(values[i])[j],
        )
}

} // verus!
/// Some values, each so written.
#[verus_spec(r =>
    ensures
        r.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] r[i])@ == written(how, of[i]@),
)]
fn write(of: &[Vec<Letter>], how: Written) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out[k])@ == written(how, of[k]@),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let one = &of[i];
        out.push(match how {
            Written::Text => scan::text(one),
            Written::Glob => scan::glob(one),
            Written::Special => scan::expression(one, ".*", r"(?-i:[^\p{L}\p{M}\p{N}])"),
        });
        i += 1;
    }
    out
}

/// Whether some values have a wildcard, or a `?`.
#[verus_spec(r =>
    ensures
        r.0 == exists|i: int| 0 <= i < terms(of@).len() && meaning::wild(#[trigger] terms(of@)[i]),
        r.1 == exists|i: int| 0 <= i < terms(of@).len() && meaning::has(#[trigger] terms(of@)[i], '?'),
)]
fn wildcards(of: &[Vec<Letter>]) -> (bool, bool) {
    let mut wild = false;
    let mut question = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            wild == exists|k: int| 0 <= k < i && meaning::wild(#[trigger] terms(of@)[k]),
            question == exists|k: int| 0 <= k < i && meaning::has(#[trigger] terms(of@)[k], '?'),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { assert(terms(of@)[i as int] == of@[i as int]@); }
        wild = wild || scan::wild(&of[i]);
        question = question || scan::has(&of[i], '?');
        i += 1;
    }
    (wild, question)
}

/// Whether some values have a letter of upper case, and one of either.
#[verus_spec(r =>
    ensures
        r.0 == exists|i: int, j: int| 0 <= i < terms(of@).len() && 0 <= j < meaning::text_of(terms(of@)[i]).len() && meaning::is_upper(#[trigger] meaning::text_of(terms(of@)[i])[j]),
        r.1 == exists|i: int, j: int| 0 <= i < terms(of@).len() && 0 <= j < meaning::text_of(terms(of@)[i]).len() && (meaning::is_upper(#[trigger] meaning::text_of(terms(of@)[i])[j]) || meaning::is_lower(meaning::text_of(terms(of@)[i])[j])),
)]
fn cased(of: &[Vec<Letter>]) -> (bool, bool) {
    let mut upper = false;
    let mut either = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            upper == exists|k: int, j: int| 0 <= k < i && 0 <= j < meaning::text_of(terms(of@)[k]).len() && meaning::is_upper(#[trigger] meaning::text_of(terms(of@)[k])[j]),
            either == exists|k: int, j: int| 0 <= k < i && 0 <= j < meaning::text_of(terms(of@)[k]).len() && (meaning::is_upper(#[trigger] meaning::text_of(terms(of@)[k])[j]) || meaning::is_lower(meaning::text_of(terms(of@)[k])[j])),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let text = scan::text(&of[i]);
        let (a, b) = letters_in(&text);
        proof! {
            assert(terms(of@)[i as int] == of@[i as int]@);
            let own = meaning::text_of(terms(of@)[i as int]);
            assert(own == text@);
            if a {
                let j = choose|j: int| 0 <= j < own.len() && meaning::is_upper(#[trigger] own[j]);
                assert(meaning::is_upper(meaning::text_of(terms(of@)[i as int])[j]));
            }
            if b {
                let j = choose|j: int| 0 <= j < own.len() && (meaning::is_upper(#[trigger] own[j]) || meaning::is_lower(own[j]));
                assert(meaning::is_upper(meaning::text_of(terms(of@)[i as int])[j]) || meaning::is_lower(meaning::text_of(terms(of@)[i as int])[j]));
            }
        }
        upper = upper || a;
        either = either || b;
        i += 1;
    }
    (upper, either)
}

/// The same of one text.
#[verus_spec(r =>
    ensures
        r.0 == exists|j: int| 0 <= j < of@.len() && meaning::is_upper(#[trigger] of@[j]),
        r.1 == exists|j: int| 0 <= j < of@.len() && (meaning::is_upper(#[trigger] of@[j]) || meaning::is_lower(of@[j])),
)]
fn letters_in(of: &str) -> (bool, bool) {
    let mut upper = false;
    let mut either = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            upper == exists|j: int| 0 <= j < iter.index() && meaning::is_upper(#[trigger] of@[j]),
            either == exists|j: int| 0 <= j < iter.index() && (meaning::is_upper(#[trigger] of@[j]) || meaning::is_lower(of@[j])),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! { assert(of@[n] == c); }
        upper = upper || is_upper(c);
        either = either || is_upper(c) || is_lower(c);
    }
    (upper, either)
}

/// The letter case that a column's values compare with.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] r.case(q) == value_case(q, name@, terms(values@)),
)]
fn value_letters(name: &str, values: &[Vec<Letter>]) -> Letters {
    let (upper, either) = cased(values);
    if same(name, "status") && upper {
        // Datadog writes a status in lower case.
        Letters::Either("status_case", Case::Exact, Case::Simple)
    } else if a_tag(name) && either {
        Letters::Either("tag_case", Case::Exact, Case::Simple)
    } else {
        Letters::Known(Case::Exact)
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A column compared, as text, with some values.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, column_has(q, name@, terms(values@))),
    )]
    fn column(&self, name: &str, values: &[Vec<Letter>], at: ByteSpan) -> Predicate {
        let (wild, question) = wildcards(values);
        let case = value_letters(name, values);
        let field = self.field(name, at);
        let (asks, how) = if wild {
            (Asking::Glob, Written::Glob)
        } else {
            (Asking::Same, Written::Text)
        };
        let texts = write(values, how);
        let test = self.takes(field, asks, case, &texts, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, test, s, taken_as(q, name@, terms(values@), how, asks)) by {
                assert(worth(w, field, s, value_of(q, name@)));
                lemma_written(q, name@, values@, how, asks, texts@);
            }
        }
        if !question {
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, test, s, column_has(q, name@, terms(values@))) by {
                    lemma_column(q, name@, terms(values@), how, asks);
                }
            }
            return test;
        }
        // `?` for a letter or a digit is not said.
        let again = self.field(name, at);
        let patterns = write(values, Written::Special);
        let special = self.takes(again, Asking::Regex(true), case, &patterns, at);
        let r = self.either("question_mark", test, special, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, column_has(q, name@, terms(values@))) by {
                assert(worth(w, again, s, value_of(q, name@)));
                lemma_written(q, name@, values@, Written::Special, Asking::Regex(true), patterns@);
                assert(true_when(w, special, s, taken_as(q, name@, terms(values@), Written::Special, Asking::Regex(true))));
                assert(true_when(w, test, s, taken_as(q, name@, terms(values@), how, asks)));
                if other(q, "question_mark"@) {
                    lemma_column(q, name@, terms(values@), Written::Special, Asking::Regex(true));
                } else {
                    lemma_column(q, name@, terms(values@), how, asks);
                }
            }
        }
        r
    }

    /// The same of the column that a field's name is.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::attribute(q, name@, terms(values@))),
    )]
    pub fn attribute(&self, name: &str, values: &[Vec<Letter>], at: ByteSpan) -> Predicate {
        let as_written = self.column(name, values, at);
        proof! {
            assert forall|q: Asked| #[trigger] meaning::attribute(q, name@, terms(values@)) == column_has(q, key_of(q, name@), terms(values@)) by {}
        }
        let Some(lower) = other_key(name) else {
            return as_written;
        };
        let other = self.column(&lower, values, at);
        self.either("tag_key_case", as_written, other, at)
    }

    /// Whether the event has a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_there(q, named(name))),
    )]
    pub fn presence(&self, name: Option<&str>, at: ByteSpan) -> Predicate {
        let Some(name) = name else {
            return self.literal(true, at);
        };
        let field = self.field(name, at);
        let as_written = self.present(field, at);
        let Some(lower) = other_key(name) else {
            return as_written;
        };
        let field = self.field(&lower, at);
        let other = self.present(field, at);
        self.either("tag_key_case", as_written, other, at)
    }

    /// A search for one of some texts.
    #[verus_spec(r =>
        requires
            !(of is Text),
            phrases.len() == values.len(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::some_search(q, of, terms(values@), phrases@)),
    )]
    fn search(
        &self,
        of: Searched,
        values: &[Vec<Letter>],
        phrases: &[bool],
        at: ByteSpan,
    ) -> Predicate {
        if values.len() == 1 {
            let r = self.search_one(of, &values[0], phrases[0], at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::some_search(q, of, terms(values@), phrases@)) by {
                    let all = terms(values@);
                    assert(all[0] == values@[0]@);
                    assert(meaning::some_search(q, of, all, phrases@) == found(q, of, all[0], phrases@[0]));
                }
            }
            return r;
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !(of is Text),
                phrases.len() == values.len(),
                i <= values.len(),
                tests.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, tests@[k], s, found(q, of, terms(values@)[k], phrases@[k])),
            decreases values.len() - i
        ))]
        while i < values.len() {
            let one = self.search_one(of, &values[i], phrases[i], at);
            proof_decl! { let ghost before = tests@; }
            tests.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), tests@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, tests@[k], s, found(q, of, terms(values@)[k], phrases@[k])) by {
                    if k < i {
                        assert(tests@[k] == before[k]);
                    } else {
                        assert(terms(values@)[k] == values@[k]@);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = tests@; }
        let r = self.any(tests, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::some_search(q, of, terms(values@), phrases@)) by {
                let all = terms(values@);
                let hold = Seq::new(all.len(), |k: int| found(q, of, all[k], phrases@[k]));
                assert(each_when(w, given, s, hold));
                assert((exists|k: int| 0 <= k < hold.len() && hold[k]) == meaning::some_search(q, of, all, phrases@)) by {
                    if meaning::some_search(q, of, all, phrases@) {
                        let k = choose|k: int| 0 <= k < all.len() && found(q, of, #[trigger] all[k], phrases@[k]);
                        assert(hold[k]);
                    }
                    if exists|k: int| 0 <= k < hold.len() && hold[k] {
                        let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                        assert(found(q, of, all[k], phrases@[k]));
                    }
                }
            }
        }
        r
    }

    /// The same of one.
    #[verus_spec(r =>
        requires
            !(of is Text),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, found(q, of, value@, phrase)),
    )]
    fn search_one(&self, of: Searched, value: &[Letter], phrase: bool, at: ByteSpan) -> Predicate {
        let whole = if scan::wild(value) {
            self.pattern(of, value, at)
        } else {
            self.several(of, value, phrase, at)
        };
        let Some(sides) = scan::around_and(value) else {
            return whole;
        };
        // Nobody says whether `&&` separates words here, or is as in free text.
        let both = self.both_sides(of, value, &sides, at);
        self.either("searched_and", whole, both, at)
    }

    /// Whether what a clause reads is one of some texts, whose quotes are settled.
    #[verus_spec(r =>
        requires
            phrases.len() == values.len(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, matched_text(q, named(name), terms(values@), phrases@, at)),
    )]
    fn matched_text(
        &self,
        name: Option<&str>,
        values: &[Vec<Letter>],
        phrases: &[bool],
        at: ByteSpan,
    ) -> Predicate {
        let Some(name) = name else {
            return self.full_text(values, phrases, at);
        };
        let whole = self.attribute(name, values, at);
        if !same(name, "message") {
            return whole;
        }
        // Nobody says whether this searches words or compares.
        let words = self.search(Searched::Message, values, phrases, at);
        self.either("message_search", words, whole, at)
    }

    /// `*:`: a search of every value. Where the tags are not among them, what
    /// the message has is found, and Datadog is asked of the rest.
    #[verus_spec(r =>
        requires
            phrases.len() == values.len(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, matched_text(q, None, terms(values@), phrases@, at)),
    )]
    fn full_text(&self, values: &[Vec<Letter>], phrases: &[bool], at: ByteSpan) -> Predicate {
        let found = self.search(Searched::All, values, phrases, at);
        let read = self.literal(true, at);
        let message = self.search(Searched::Message, values, phrases, at);
        let asked = self.boxed_in(None, "*:", Why::Closed, at);
        let either = vec![message, asked];
        proof_decl! { let ghost given = either@; }
        let certain = self.any(either, at);
        let tags = self.either("full_text_tags", read, certain, at);
        let r = self.both(found, tags, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, matched_text(q, None, terms(values@), phrases@, at)) by {
                let there = meaning::unsaid_in(q, None, "*:"@, at);
                let in_message = meaning::some_search(q, Searched::Message, terms(values@), phrases@);
                let hold = seq![in_message, there];
                assert(true_when(w, message, s, in_message));
                assert(true_when(w, asked, s, there));
                assert(given =~= seq![message, asked]);
                assert(each_when(w, given, s, hold));
                assert((exists|k: int| 0 <= k < hold.len() && hold[k]) == (in_message || there)) by {
                    assert(hold[0] == in_message && hold[1] == there);
                }
                let is = if other(q, "full_text_tags"@) { in_message || there } else { true };
                assert(true_when(w, read, s, true));
                assert(true_when(w, certain, s, in_message || there));
                assert(true_when(w, tags, s, is));
                assert(true_when(w, found, s, meaning::some_search(q, Searched::All, terms(values@), phrases@)));
            }
        }
        r
    }

    /// Whether what a clause reads is one of some texts.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::matched(q, named(name), terms(values@), at)),
    )]
    pub fn matched(&self, name: Option<&str>, values: &[Vec<Letter>], at: ByteSpan) -> Predicate {
        let (grouped, kept, glued) = both_ways(values);
        let phrases = as_phrases(values);
        proof! {
            assert(phrases@ =~= terms(values@).map_values(|one: Seq<Letter>| meaning::alone(one))) by {
                assert forall|i: int| 0 <= i < values.len() implies #[trigger] terms(values@)[i] == values@[i]@ by {}
            }
            assert(terms(grouped@).len() == terms(values@).len());
            assert(terms(kept@).len() == terms(values@).len());
        }
        let without = self.matched_text(name, &grouped, &phrases, at);
        if !glued {
            proof! {
                assert forall|q: Asked| #[trigger] meaning::matched(q, named(name), terms(values@), at) == matched_text(q, named(name), terms(grouped@), phrases@, at) by {
                    lemma_unglued(q, values@, grouped@, kept@);
                }
            }
            return without;
        }
        // Quotes glued to a term group its text, or are characters of it.
        let with = self.matched_text(name, &kept, &phrases, at);
        let r = self.either("glued_quotes", without, with, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::matched(q, named(name), terms(values@), at)) by {
                lemma_unglued(q, values@, grouped@, kept@);
            }
        }
        r
    }

    /// A term or a phrase as a value of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::has_value(q, named(name), source@, at, negated)),
    )]
    pub fn value(
        &self,
        name: Option<&str>,
        source: &str,
        at: ByteSpan,
        negated: bool,
    ) -> Predicate {
        let term = scan::read(source);
        match leaf(name, &term, negated) {
            Leaf::Presence => self.presence(name, at),
            Leaf::Odd => self.boxed_in(name, "value", Why::Closed, at),
            Leaf::Plain => {
                let values = vec![term];
                proof! { assert(terms(values@) =~= seq![meaning::read(source@)]); }
                self.matched(name, &values, at)
            }
            // `value!rest`: the value, and not the free text after the `!`.
            Leaf::Bang => match scan::around_bang(&term) {
                None => self.boxed_in(name, "!", Why::Closed, at),
                Some((value, rest)) => {
                    let free = self.free(&rest, at, true);
                    let not = self.not(free, at);
                    let has = if scan::starred(&value) {
                        self.presence(name, at)
                    } else {
                        let values = vec![value];
                        proof! { assert(terms(values@) =~= seq![meaning::read(source@).take(meaning::bang(meaning::read(source@)))]); }
                        self.matched(name, &values, at)
                    };
                    let split = self.both(has, not, at);
                    // Or it finds nothing.
                    let nothing = self.literal(false, at);
                    let words = match name {
                        Some(name) => same(name, "message"),
                        None => true,
                    };
                    if !words {
                        let r = self.either("bang_in_value", split, nothing, at);
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::has_value(q, named(name), source@, at, negated)) by {
                                let term = meaning::read(source@);
                                let value = term.take(meaning::bang(term));
                                let is = if meaning::starred(value) {
                                    meaning::is_there(q, named(name))
                                } else {
                                    meaning::matched(q, named(name), seq![value], at)
                                };
                                let behind = meaning::free_letters(q, term.skip(meaning::bang(term) + 1), at, true);
                                assert(true_when(w, free, s, behind));
                                assert(true_when(w, not, s, !behind));
                                assert(true_when(w, has, s, is));
                                assert(true_when(w, split, s, is && !behind));
                                assert(true_when(w, nothing, s, false));
                            }
                        }
                        return r;
                    }
                    // Or the `!` only separates words, where they are searched.
                    let values = vec![term];
                    proof! { assert(terms(values@) =~= seq![meaning::read(source@)]); }
                    let whole = self.matched(name, &values, at);
                    let why = unknown("bang_in_text");
                    let all = vec![split, nothing, whole];
                    proof_decl! { let ghost given = all@; }
                    let r = self.one_of(&why, all, at);
                    proof! {
                        assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::has_value(q, named(name), source@, at, negated)) by {
                            let term = meaning::read(source@);
                            let value = term.take(meaning::bang(term));
                            let is = if meaning::starred(value) {
                                meaning::is_there(q, named(name))
                            } else {
                                meaning::matched(q, named(name), seq![value], at)
                            };
                            let behind = meaning::free_letters(q, term.skip(meaning::bang(term) + 1), at, true);
                            let as_one = meaning::matched(q, named(name), seq![term], at);
                            assert(true_when(w, free, s, behind));
                            assert(true_when(w, not, s, !behind));
                            assert(true_when(w, has, s, is));
                            assert(true_when(w, split, s, is && !behind));
                            assert(true_when(w, nothing, s, false));
                            assert(true_when(w, whole, s, as_one));
                            let hold = seq![is && !behind, false, as_one];
                            assert(given =~= seq![split, nothing, whole]);
                            assert(each_when(w, given, s, hold));
                        }
                    }
                    r
                }
            },
        }
    }
}

/// What a term or a phrase is as a value.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub enum Leaf {
    /// A text, with or without wildcards.
    Plain,
    /// `*`: the field is there.
    Presence,
    /// A text, then `!` and more. What that does is open.
    Bang,
    /// A form that the APIs refuse, or that no page describes.
    Odd,
}

verus! {

impl Leaf {
    /// It in the definition.
    pub open spec fn means(self) -> meaning::Leaf {
        match self {
            Self::Plain => meaning::Leaf::Plain,
            Self::Presence => meaning::Leaf::Presence,
            Self::Bang => meaning::Leaf::Bang,
            Self::Odd => meaning::Leaf::Odd,
        }
    }
}

} // verus!
/// Which one a term is. `negated` says whether a negation stands before it, inside
/// the field's parentheses.
#[verus_spec(r =>
    ensures
        r.means() == meaning::leaf(named(name), term@, negated),
)]
pub fn leaf(name: Option<&str>, term: &[Letter], negated: bool) -> Leaf {
    if scan::starred(term) {
        return Leaf::Presence;
    }
    // A list of tags holds `key:value`.
    let tags = match name {
        Some(name) => same(name, "tags"),
        None => false,
    };
    // `*:` and `message:` may search words.
    let words = match name {
        Some(name) => same(name, "message"),
        None => true,
    };
    let first = !term.is_empty() && matches!(term[0], Letter::Plain('-' | '!'));
    if scan::has(term, '~')
        || scan::has(term, '^')
        || (scan::has(term, ':') && !tags)
        || first
        || (words && scan::crossed(term, negated))
    {
        Leaf::Odd
    } else if scan::has(term, '!') {
        Leaf::Bang
    } else {
        Leaf::Plain
    }
}

/// Some values without their quotes, the same with them as characters, and
/// whether the two differ.
#[verus_spec(r =>
    ensures
        terms(r.0@) =~= terms(of@).map_values(|one: Seq<Letter>| meaning::grouped(one)),
        terms(r.1@) =~= terms(of@).map_values(|one: Seq<Letter>| if meaning::glued(one) { meaning::as_characters(one) } else { meaning::grouped(one) }),
        r.2 == exists|i: int| 0 <= i < of@.len() && meaning::glued((#[trigger] of@[i])@),
)]
fn both_ways(of: &[Vec<Letter>]) -> (Vec<Vec<Letter>>, Vec<Vec<Letter>>, bool) {
    let mut without: Vec<Vec<Letter>> = Vec::new();
    let mut with: Vec<Vec<Letter>> = Vec::new();
    let mut glued = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            without.len() == i,
            with.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] without[k])@ == meaning::grouped(of[k]@),
            forall|k: int| 0 <= k < i ==> (#[trigger] with[k])@ == if meaning::glued(of[k]@) { meaning::as_characters(of[k]@) } else { meaning::grouped(of[k]@) },
            glued == exists|k: int| 0 <= k < i && meaning::glued((#[trigger] of@[k])@),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let one = &of[i];
        let own = scan::glued(one);
        without.push(scan::grouped(one));
        with.push(if own {
            scan::as_characters(one)
        } else {
            scan::grouped(one)
        });
        proof! { assert(own == meaning::glued(of@[i as int]@)); }
        glued = glued || own;
        i += 1;
    }
    (without, with, glued)
}

/// Which of some values are phrases, as written.
#[verus_spec(r =>
    ensures
        r.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] r[i] == meaning::alone(of[i]@),
)]
fn as_phrases(of: &[Vec<Letter>]) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out[k] == meaning::alone(of[k]@),
        decreases of.len() - i
    ))]
    while i < of.len() {
        out.push(scan::alone(&of[i]));
        i += 1;
    }
    out
}

verus! {

/// `matched` behind what the quotes are.
pub open spec fn matched_text(
    q: Asked,
    field: Option<Text>,
    values: Seq<Seq<Letter>>,
    phrases: Seq<bool>,
    at: ByteSpan,
) -> bool {
    match field {
        None => meaning::some_search(q, Searched::All, values, phrases) && (other(
            q,
            "full_text_tags"@,
        ) ==> (meaning::some_search(q, Searched::Message, values, phrases) || meaning::unsaid_in(
            q,
            None,
            "*:"@,
            at,
        ))),
        Some(name) => if name == "message"@ && !other(q, "message_search"@) {
            meaning::some_search(q, Searched::Message, values, phrases)
        } else {
            meaning::attribute(q, name, values)
        },
    }
}

/// The values as one of the two.
proof fn lemma_unglued(
    q: Asked,
    values: Seq<Vec<Letter>>,
    grouped: Seq<Vec<Letter>>,
    kept: Seq<Vec<Letter>>,
)
    requires
        terms(grouped) == terms(values).map_values(|one: Seq<Letter>| meaning::grouped(one)),
        terms(kept) == terms(values).map_values(
            |one: Seq<Letter>|
                if meaning::glued(one) {
                    meaning::as_characters(one)
                } else {
                    meaning::grouped(one)
                },
        ),
    ensures
        terms(values).map_values(|one: Seq<Letter>| meaning::unglued(q, one)) == if other(
            q,
            "glued_quotes"@,
        ) {
            terms(kept)
        } else {
            terms(grouped)
        },
        !(exists|i: int| 0 <= i < values.len() && meaning::glued((#[trigger] values[i])@))
            ==> terms(kept) == terms(grouped),
{
    let own = terms(values).map_values(|one: Seq<Letter>| meaning::unglued(q, one));
    if other(q, "glued_quotes"@) {
        assert(own =~= terms(kept));
    } else {
        assert(own =~= terms(grouped));
    }
    if !(exists|i: int| 0 <= i < values.len() && meaning::glued((#[trigger] values[i])@)) {
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] terms(kept)[i] == terms(
            grouped,
        )[i] by {
            assert(terms(values)[i] == values[i]@);
        }
        assert(terms(kept) =~= terms(grouped));
    }
}

/// Whether a column has a text that one of some values, so written, takes.
spec fn taken_as(
    q: Asked,
    name: Text,
    values: Seq<Seq<Letter>>,
    how: Written,
    asks: Asking,
) -> bool {
    some_text(
        value_of(q, name),
        |s: Text|
            exists|i: int|
                0 <= i < values.len() && asks.takes(
                    q,
                    value_case(q, name, values),
                    s,
                    written(how, #[trigger] values[i]),
                ),
    )
}

/// What the test of the written values says.
proof fn lemma_written(
    q: Asked,
    name: Text,
    values: Seq<Vec<Letter>>,
    how: Written,
    asks: Asking,
    texts: Seq<String>,
)
    requires
        texts.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> (#[trigger] texts[i])@ == written(how, values[i]@),
    ensures
        some_text(
            value_of(q, name),
            |t: Text| one_takes(q, asks, value_case(q, name, terms(values)), texts, t),
        ) == taken_as(q, name, terms(values), how, asks),
{
    let case = value_case(q, name, terms(values));
    let all = terms(values);
    let a = |t: Text| one_takes(q, asks, case, texts, t);
    let b = |s: Text|
        exists|i: int|
            0 <= i < all.len() && asks.takes(q, case, s, written(how, #[trigger] all[i]));
    assert forall|t: Text| #[trigger] a(t) == b(t) by {
        if a(t) {
            let j = choose|j: int|
                0 <= j < texts.len() && asks.takes(q, case, t, (#[trigger] texts[j])@);
            assert(asks.takes(q, case, t, written(how, all[j])));
        }
        if b(t) {
            let i = choose|i: int|
                0 <= i < all.len() && asks.takes(q, case, t, written(how, #[trigger] all[i]));
            assert(asks.takes(q, case, t, texts[i]@));
        }
    }
    lemma_same(value_of(q, name), a, b);
}

/// The values are written as what they are.
proof fn lemma_column(q: Asked, name: Text, values: Seq<Seq<Letter>>, how: Written, asks: Asking)
    requires
        ({
            let wild = exists|i: int| 0 <= i < values.len() && meaning::wild(#[trigger] values[i]);
            let special = other(q, "question_mark"@) && exists|i: int|
                0 <= i < values.len() && meaning::has(#[trigger] values[i], '?');
            if special {
                how is Special && asks == Asking::Regex(true)
            } else if wild {
                how is Glob && asks is Glob
            } else {
                how is Text && asks is Same
            }
        }),
    ensures
        taken_as(q, name, values, how, asks) == column_has(q, name, values),
{
    let case = value_case(q, name, values);
    let wild = exists|i: int| 0 <= i < values.len() && meaning::wild(#[trigger] values[i]);
    let special = other(q, "question_mark"@) && exists|i: int|
        0 <= i < values.len() && meaning::has(#[trigger] values[i], '?');
    assert forall|i: int, s: Text| 0 <= i < values.len() implies #[trigger] asks.takes(
        q,
        case,
        s,
        written(how, values[i]),
    ) == meaning::is_value(values[i], case, wild, special, s) by {
        lemma_glob_alone(values[i], case);
    }
    let a = |s: Text|
        exists|i: int|
            0 <= i < values.len() && asks.takes(q, case, s, written(how, #[trigger] values[i]));
    let b = |s: Text|
        exists|i: int|
            0 <= i < values.len() && meaning::is_value(
                #[trigger] values[i],
                case,
                exists|i: int| 0 <= i < values.len() && meaning::wild(#[trigger] values[i]),
                other(q, "question_mark"@) && exists|i: int|
                    0 <= i < values.len() && meaning::has(#[trigger] values[i], '?'),
                s,
            );
    assert forall|s: Text| #[trigger] a(s) == b(s) by {
        if a(s) {
            let i = choose|i: int|
                0 <= i < values.len() && asks.takes(q, case, s, written(how, #[trigger] values[i]));
            assert(meaning::is_value(values[i], case, wild, special, s));
        }
        if b(s) {
            let i = choose|i: int|
                0 <= i < values.len() && meaning::is_value(
                    #[trigger] values[i],
                    case,
                    wild,
                    special,
                    s,
                );
            assert(asks.takes(q, case, s, written(how, values[i])));
        }
    }
    lemma_same(value_of(q, name), a, b);
}

} // verus!

//! The terms of `search`: tests of fields, words of the event, subsearches.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::asked::{
    asks_alike, lemma_all_said, lemma_among_part, lemma_any_said, lemma_compare_part,
    lemma_directive_part, lemma_empty_part, lemma_macro_part, lemma_not_said, lemma_part_dressed,
    lemma_part_grown, lemma_restored, lemma_said_alike, lemma_smaller, lemma_turned_back,
    lemma_unheard, lemma_unread_part, lemma_word_part, no_rows, part_said,
};
#[cfg(verus_keep_ghost)]
use super::compared::{by_shape, compare_said, lemma_refused, lemma_signed_said};
use super::compared::{glob, loose_backslash, signed, value};
use super::expression::{is, macro_box};
#[cfg(verus_keep_ghost)]
use super::flows::{grown, lemma_grown_cuts, lemma_grown_flags, lemma_grown_on};
#[cfg(verus_keep_ghost)]
use super::held;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, terms, whole_row};
use super::plain::{Among, Asked, Asks, At, Called, Compare, Given, Pipeline, Search, When};
use super::read::is_when;
use super::settled;
use super::stages::MOST_OF_A_SUBSEARCH;
use super::table::{Kind, Table, own, whole};
use super::time::{between, characters};
#[cfg(verus_keep_ghost)]
use super::times::{
    asked_name, asked_time, asked_word, end_read, held_args, is_valued, lemma_asked_args,
    lemma_dressed_worth, texts_of,
};
#[cfg(verus_keep_ghost)]
use super::windowed::{
    is_marker, is_sep, keeps, lemma_inside_group, lemma_inside_leaf, lemma_inside_more,
    lemma_last_piece, lemma_noted_more, lemma_piece, noted, on_row, plain_field, plain_fields,
    reader_marks, returns_fields_of, row_holds, rows_read,
};
#[cfg(verus_keep_ghost)]
use super::words::within;
#[cfg(verus_keep_ghost)]
use super::words::{lemma_macro_tells, macro_so};
use super::words::{spoken, unquote};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, From as Who, Keys, Limit, Op, Order, Predicate, Term,
    Why,
};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::rows::lemma_filter_rows;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::told::{tells, true_when};
use crate::words::{Case, Depends, OnEmpty, OnFailure, Repeats, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as plan_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Held;
use vstd::prelude::*;

/// Whether a text is a sign of a comparison that is no `=`.
#[verus_spec(r =>
    ensures
        r == terms::sign_text(of@),
)]
fn is_sign(of: &str) -> bool {
    of == "!=" || of == "<" || of == ">" || of == "<=" || of == ">="
}

/// Whether a word is this one, with or without a sign behind it that is no `=`.
#[verus_spec(r =>
    ensures
        r == terms::signed_or_not(word@, base@),
)]
fn signed_or_not(word: &str, base: &str) -> bool {
    let all = characters(word);
    let own = characters(base);
    if all.len() < own.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == word@,
            own@ == base@,
            i <= own@.len() <= all@.len(),
            forall|k: int| 0 <= k < i ==> word@[k] == base@[k],
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        if all[i] != own[i] {
            return false;
        }
        i += 1;
    }
    if all.len() == own.len() {
        proof! { assert(word@ =~= base@); }
        return true;
    }
    let sign = between(&all, own.len(), all.len());
    proof! {
        assert(word@.take(base@.len() as int) =~= base@);
        assert(sign@ =~= word@.skip(base@.len() as int));
    }
    is_sign(&sign)
}

/// Whether a term of the window says from when events were indexed (`Some(true)`), or until
/// when (`Some(false)`): `_index_earliest` and `_index_latest`, which set no window of `_time`.
/// `None` for another one.
#[verus_spec(r =>
    ensures
        r is Some <==> terms::by_index(of.word@),
        r == Some(true) <==> terms::index_start(of.word@),
)]
pub(super) fn arrival(of: &When) -> Option<bool> {
    if signed_or_not(&of.word, "_index_earliest") {
        Some(true)
    } else if signed_or_not(&of.word, "_index_latest") {
        Some(false)
    } else {
        None
    }
}

/// Whether a word of a `return` is a field's: a column of the subsearch that is no word of the
/// window and gives no search.
#[verus_spec(r =>
    ensures
        r == plain_field(word@),
)]
fn plain_field_word(word: &str) -> bool {
    let all = characters(word);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == word@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> !is_marker(#[trigger] word@[k]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let c = all[i];
        if c == '$' || c == '=' || c == '"' || c == '`' {
            return false;
        }
        i += 1;
    }
    word != "search" && word != "query" && !is_when(word)
}

/// Whether each word of what a `return` is given, split at a space or a comma, is a field's.
#[verus_spec(r =>
    ensures
        r == plain_fields(of@),
)]
fn plain_fields_text(of: &str) -> bool {
    let all = characters(of);
    let mut start = 0;
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            start <= i <= all@.len(),
            forall|k: int| start <= k < i ==> !is_sep(#[trigger] of@[k]),
            plain_fields(of@) == plain_fields(of@.skip(start as int)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == ' ' || all[i] == ',' {
            let word = between(&all, start, i);
            proof! { lemma_piece(of@, start as int, i as int); }
            if !plain_field_word(&word) {
                return false;
            }
            start = i + 1;
        }
        i += 1;
    }
    proof! { lemma_last_piece(of@, start as int); }
    let word = between(&all, start, all.len());
    plain_field_word(&word)
}

/// Whether a subsearch ends in a `return` of fields alone, none of them a word of the window or
/// one whose value is read as a search: `return 5 src, dest`.
#[verus_spec(r =>
    ensures
        r == returns_fields_of(*of),
)]
fn returns_fields(of: &Pipeline) -> bool {
    if of.stages.is_empty() {
        return false;
    }
    let last = &of.stages[of.stages.len() - 1];
    if last.name.as_str() != "return" {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= last.given@.len(),
            last == of.stages@.last(),
            forall|k: int|
                0 <= k < i ==> (#[trigger] last.given@[k]).0 is None && plain_fields(
                    last.given@[k].1@,
                ),
        decreases last.given@.len() - i,
    ))]
    while i < last.given.len() {
        if last.given[i].0.is_some() || !plain_fields_text(&last.given[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lowering<'_> {
    /// The time that a term of the window gives, or the box that asks Splunk for it.
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, of.value@) ==> worth(
                    w,
                    r,
                    sc,
                    end_read(on, asked_name(of.word@), of.value@),
                ),
    )]
    pub(super) fn end(&mut self, of: &When) -> Term {
        proof_decl! { let ghost me = *self; }
        let read = self.moment(&of.value);
        proof_decl! { let ghost moved = read; }
        let time = match read {
            Some(time) => time,
            None => {
                let texts = vec![of.value.clone()];
                let name = match arrival(of) {
                    Some(true) => "_index_earliest",
                    Some(false) => "_index_latest",
                    None => of.word.as_str(),
                };
                proof! {
                    assert(texts_of(texts@) =~= seq![of.value@]);
                    assert(name@ == asked_name(of.word@));
                }
                Self::unsaid(name, &texts)
            }
        };
        proof_decl! { let ghost bare = time; }
        let r = time.at(of.at.span, &of.at.via);
        proof! {
            assert forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(me, on, w, sc, of.value@) implies worth(
                w,
                r,
                sc,
                end_read(on, asked_name(of.word@), of.value@),
            ) by {
                if moved is None {
                    assert(held_args(seq![of.value@], w.run.now)
                        =~= seq![Held::Str(of.value@), Held::Time(w.run.now)]);
                    assert(worth(w, bare, sc, asked_word(w, asked_name(of.word@), of.value@)));
                }
                lemma_dressed_worth(w, r, bare, sc, end_read(on, asked_name(of.word@), of.value@));
            }
        }
        r
    }

    /// An end of the window that is Splunk's to say, by the texts that set it, as they are
    /// written, and the start of the run.
    #[verus_spec(r =>
        ensures
            forall|w: World, sc: Scope|
                admits(w.module, w.env) ==> #[trigger] worth(
                    w,
                    r,
                    sc,
                    answer(w.env, name@, held_args(texts_of(texts@), w.run.now)),
                ),
    )]
    pub(super) fn unsaid(name: &str, texts: &[String]) -> Term {
        let mut args: Vec<Argument> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= texts@.len(),
                args@.len() == i,
                forall|k: int| 0 <= k < i ==> is_valued(#[trigger] args@[k], texts@[k]@),
            decreases texts@.len() - i,
        ))]
        while i < texts.len() {
            args.push(Argument::Of(Term::text(&texts[i])));
            i += 1;
        }
        // `@w` is another time in another run, so the start of the run is asked with it.
        args.push(Argument::Of(Term::now()));
        let mut of = Boxed::new(name, Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost made = of; }
        let r = Term::boxed(of);
        proof! {
            assert forall|w: World, sc: Scope| admits(w.module, w.env) implies #[trigger] worth(
                w,
                r,
                sc,
                answer(w.env, name@, held_args(texts_of(texts@), w.run.now)),
            ) by {
                let values = texts_of(texts@);
                assert forall|k: int| 0 <= k < values.len() implies is_valued(
                    made.args@[k],
                    #[trigger] values[k],
                ) by {
                    assert(values[k] == texts@[k]@);
                }
                lemma_asked_args(w, r, made, sc, values);
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// `field sign value`: true where the meaning's comparison is, and under a `NOT` where
    /// it is not false.
    #[verus_spec(r =>
        ensures
            within(old(self).session.cuts(), final(self).session.cuts()),
            grown(*final(self), *old(self)),
            asks_alike(*final(self), *old(self)),
            !of.is_time ==> *final(self) == *old(self),
            noted(final(self).timed@) == noted(old(self).timed@) + if of.is_time {
                seq![Held::Str(of.text@)]
            } else {
                Seq::empty()
            },
            compare_said(*old(self), *table, r, *of),
    )]
    fn compared(&mut self, of: &Compare, at: &At, table: &Table) -> Predicate {
        // A word of the window sets it, whatever else is written of the term.
        if of.is_time {
            self.note_time(of.text.clone(), true);
        }
        proof! { lemma_grown_flags(*self, *old(self)); }
        let field = match &of.field {
            Some(name) => self.compared_field(name, table),
            None => None,
        };
        // A box at its place, so that a search nested in the value is kept.
        let (Some(field), Some(written)) = (field, &of.value) else {
            return self.compare_unsaid(of, at, table);
        };
        if of.is_time {
            return self.compare_unsaid(of, at, table);
        }
        let Given::Written(written) = written else {
            return self.compare_unsaid(of, at, table);
        };
        if loose_backslash(written) {
            return self.compare_unsaid(of, at, table);
        }
        let Some(sign) = of.sign else {
            return self.compare_unsaid(of, at, table);
        };
        let taken = value(written);
        proof_decl! { let ghost tested = field; }
        let r = signed(field, sign, &taken, self.negated);
        proof! {
            let name = of.field->0@;
            lemma_signed_said(*old(self), *table, r, *of, name, sign, written@, tested, taken);
        }
        r
    }

    /// A comparison that is Splunk's to say.
    #[verus_spec(r =>
        requires
            by_shape(*of),
        ensures
            *final(self) == *old(self),
            compare_said(*old(self), *table, r, *of),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the table")
    )]
    fn compare_unsaid(&mut self, of: &Compare, at: &At, table: &Table) -> Predicate {
        let r = self.unread(&of.text, at);
        proof! { lemma_refused(*old(self), *table, r, *of); }
        r
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A condition of `search`, at its place. What a search keeps is one.
    #[verus_spec(r =>
        ensures
            no_rows(*of) ==> asks_alike(*final(self), *old(self)),
            no_rows(*of) ==> within(old(self).session.cuts(), final(self).session.cuts()),
            no_rows(*of) && reader_marks(*of) ==> noted(final(self).timed@) == noted(
                old(self).timed@,
            ) + terms::inside_setters(*of),
            no_rows(*of) ==> grown(*final(self), *old(self)),
            part_said(*old(self), final(self).session.cuts(), *table, r, *of),
        decreases *of,
    )]
    #[expect(clippy::too_many_lines, reason = "one arm for each kind of term")]
    pub(super) fn search_test(&mut self, of: &Asked, table: &Table) -> Predicate {
        proof! { old(self).lemma_same_self(); lemma_grown_flags(*old(self), *old(self)); }
        let made = match &of.asks {
            Asks::All(all) => {
                let mut made: Vec<Predicate> = Vec::new();
                let mut i = 0;
                proof! {
                    assert(noted(old(self).timed@) + Seq::<Held>::empty() =~= noted(old(self).timed@));
                    assert(terms::inside_first(*of, 0) =~= Seq::<Held>::empty());
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= all@.len(),
                        made@.len() == i,
                        of.asks matches Asks::All(of_all) && of_all == all,
                        no_rows(*of) ==> asks_alike(*self, *old(self)),
                        no_rows(*of) ==> within(old(self).session.cuts(), self.session.cuts()),
                        no_rows(*of) ==> grown(*self, *old(self)),
                        no_rows(*of) && reader_marks(*of) ==> noted(self.timed@) == noted(
                            old(self).timed@,
                        ) + terms::inside_first(*of, i as int),
                        no_rows(*of) ==> forall|k: int|
                            0 <= k < i ==> part_said(*old(self), self.session.cuts(), *table,
                                #[trigger] made@[k], all@[k]),
                    decreases all@.len() - i,
                ))]
                while i < all.len() {
                    proof_decl! { let ghost before = *self; }
                    proof! { lemma_smaller(*of, i as int); }
                    let one = self.search_test(&all[i], table);
                    proof! {
                        if no_rows(*of) && reader_marks(*of) {
                            lemma_noted_more(
                                *of,
                                i as int,
                                noted(old(self).timed@),
                                noted(before.timed@),
                                noted(self.timed@),
                            );
                        }
                        if no_rows(*of) {
                            assert(no_rows(all@[i as int]));
                            lemma_grown_on(*self, before, *old(self));
                            lemma_said_alike(self.session.cuts(), before, *old(self), *table, one,
                                all@[i as int]);
                            assert forall|k: int| 0 <= k < i implies part_said(*old(self),
                                self.session.cuts(), *table, #[trigger] made@[k], all@[k]) by {
                                lemma_part_grown(*old(self), before.session.cuts(),
                                    self.session.cuts(), *table, made@[k], all@[k]);
                            }
                        }
                    }
                    made.push(one);
                    i += 1;
                }
                proof_decl! { let ghost parts = made@; }
                let r = Predicate::all(made);
                proof! {
                    lemma_inside_group(*of);
                    if no_rows(*of) {
                        lemma_all_said(self.session.cuts(), *old(self), *table, r, *of, all@, parts);
                    } else {
                        lemma_unheard(self.session.cuts(), *old(self), *table, r, *of);
                    }
                }
                r
            }
            Asks::Any(any) => {
                let loose = self.loose;
                self.loose = true;
                proof_decl! { let ghost inner = *self; }
                proof! {
                    inner.lemma_flags(*old(self));
                    lemma_grown_flags(inner, *old(self));
                    assert(inner.timed == old(self).timed);
                    assert(noted(old(self).timed@) + Seq::<Held>::empty() =~= noted(old(self).timed@));
                    assert(terms::inside_first(*of, 0) =~= Seq::<Held>::empty());
                }
                let mut made: Vec<Predicate> = Vec::new();
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= any@.len(),
                        made@.len() == i,
                        of.asks matches Asks::Any(of_any) && of_any == any,
                        no_rows(*of) ==> asks_alike(*self, inner),
                        no_rows(*of) ==> within(old(self).session.cuts(), self.session.cuts()),
                        no_rows(*of) ==> grown(*self, *old(self)),
                        no_rows(*of) && reader_marks(*of) ==> noted(self.timed@) == noted(
                            old(self).timed@,
                        ) + terms::inside_first(*of, i as int),
                        no_rows(*of) ==> forall|k: int|
                            0 <= k < i ==> part_said(inner, self.session.cuts(), *table,
                                #[trigger] made@[k], any@[k]),
                    decreases any@.len() - i,
                ))]
                while i < any.len() {
                    proof_decl! { let ghost before = *self; }
                    proof! { lemma_smaller(*of, i as int); }
                    let one = self.search_test(&any[i], table);
                    proof! {
                        if no_rows(*of) && reader_marks(*of) {
                            lemma_noted_more(
                                *of,
                                i as int,
                                noted(old(self).timed@),
                                noted(before.timed@),
                                noted(self.timed@),
                            );
                        }
                        if no_rows(*of) {
                            assert(no_rows(any@[i as int]));
                            lemma_grown_on(*self, before, *old(self));
                            lemma_said_alike(self.session.cuts(), before, inner, *table, one,
                                any@[i as int]);
                            assert forall|k: int| 0 <= k < i implies part_said(inner,
                                self.session.cuts(), *table, #[trigger] made@[k], any@[k]) by {
                                lemma_part_grown(inner, before.session.cuts(),
                                    self.session.cuts(), *table, made@[k], any@[k]);
                            }
                        }
                    }
                    made.push(one);
                    i += 1;
                }
                proof_decl! { let ghost read = *self; }
                self.loose = loose;
                proof! {
                    self.lemma_flags(read);
                    lemma_grown_flags(*self, read);
                    if no_rows(*of) {
                        lemma_grown_on(*self, read, *old(self));
                        lemma_restored(*self, read, *old(self), inner);
                    }
                }
                proof_decl! { let ghost parts = made@; }
                let r = Predicate::some_of(made);
                proof! {
                    lemma_inside_group(*of);
                    if no_rows(*of) {
                        lemma_any_said(self.session.cuts(), *old(self), inner, *table, r, *of, any@, parts);
                    } else {
                        lemma_unheard(self.session.cuts(), *old(self), *table, r, *of);
                    }
                }
                r
            }
            Asks::Not(one) => {
                let loose = self.loose;
                self.negated = !self.negated;
                self.loose = true;
                proof_decl! { let ghost inner = *self; }
                proof! { inner.lemma_flags(*old(self)); lemma_grown_flags(inner, *old(self)); }
                let part = self.search_test(one, table);
                proof_decl! { let ghost read = part; }
                proof_decl! { let ghost after = *self; }
                self.loose = loose;
                self.negated = !self.negated;
                proof! {
                    self.lemma_flags(after);
                    lemma_grown_flags(*self, after);
                    if no_rows(*of) {
                        lemma_grown_on(after, inner, *old(self));
                        lemma_grown_on(*self, after, *old(self));
                        lemma_turned_back(*self, after, *old(self), inner);
                    }
                    lemma_inside_group(*of);
                    if no_rows(*of) && reader_marks(*of) {
                        assert(inner.timed == old(self).timed);
                        assert(terms::count_inside(*of) == 1);
                        lemma_inside_more(*of, 1);
                        assert(terms::inside_first(*of, 0) =~= Seq::<Held>::empty());
                        assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                    }
                }
                let settled = Predicate::settle(part);
                proof_decl! { let ghost kept = settled; }
                let r = Predicate::not(settled);
                proof! {
                    if no_rows(*of) {
                        lemma_not_said(self.session.cuts(), *old(self), inner, *table, r, *of, **one, read, kept);
                    } else {
                        lemma_unheard(self.session.cuts(), *old(self), *table, r, *of);
                    }
                }
                r
            }
            Asks::Compare(compare) => {
                let r = self.compared(compare, &of.at, table);
                proof! {
                    lemma_compare_part(self.session.cuts(), *old(self), *table, r, *of, *compare);
                    lemma_inside_leaf(*of);
                    if reader_marks(*of) {
                        assert(terms::sets_window(*of) == compare.is_time);
                        assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                    }
                }
                r
            }
            Asks::Among(among) => {
                self.note_list(among);
                let r = self.among(among, &of.at, table);
                proof! {
                    lemma_among_part(self.session.cuts(), *old(self), *table, r, *of, *among);
                    lemma_inside_leaf(*of);
                    assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                }
                r
            }
            Asks::Macro(called) => {
                let r = self.macro_asked(called);
                proof! {
                    lemma_macro_part(self.session.cuts(), *old(self), *table, r, *of, *called);
                    lemma_inside_leaf(*of);
                    assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                }
                r
            }
            Asks::Rows(pipeline, written) => {
                let p = pipeline.as_ref();
                let r = self.subsearch(p, written, &of.at, table);
                proof! { lemma_unheard(self.session.cuts(), *old(self), *table, r, *of); }
                r
            }
            Asks::Directive(directive) => {
                let r = self.directive(directive, &of.at, table);
                proof! {
                    self.lemma_same_but_cuts(*old(self));
                    lemma_grown_cuts(*self, *old(self));
                    lemma_directive_part(self.session.cuts(), *old(self), *table, r, *of, *directive);
                    lemma_inside_leaf(*of);
                    assert(self.timed == old(self).timed);
                    assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                }
                r
            }
            Asks::Unread(written) => {
                let r = self.unread(written, &of.at);
                proof! {
                    lemma_unread_part(self.session.cuts(), *old(self), *table, r, *of, written@);
                    lemma_inside_leaf(*of);
                    assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                }
                r
            }
            // `TERM()` and `CASE()` ask nothing, as `TERM( )` and `""` do (measured).
            Asks::Word(written) if written.as_str() == "TERM()" || written.as_str() == "CASE()" => {
                let r = Predicate::literal(Truth::True);
                proof! {
                    lemma_empty_part(self.session.cuts(), *old(self), *table, r, *of, written@);
                    lemma_inside_leaf(*of);
                    assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                }
                r
            }
            Asks::Word(written) => {
                let word = unquote(written);
                let word = spoken(&word);
                let r = self.words(&word, table, false, Case::Ascii);
                proof! {
                    self.lemma_same_but_cuts(*old(self));
                    lemma_grown_cuts(*self, *old(self));
                    lemma_word_part(self.session.cuts(), *old(self), *table, r, *of, written@, word@);
                    lemma_inside_leaf(*of);
                    assert(self.timed == old(self).timed);
                    assert(noted(self.timed@) =~= noted(old(self).timed@) + terms::inside_setters(*of));
                }
                r
            }
        };
        proof_decl! { let ghost bare = made; }
        let r = made.at(of.at.span, &of.at.via);
        proof! { lemma_part_dressed(self.session.cuts(), *old(self), *table, r, bare, *of); }
        r
    }

    /// Notes an `IN` whose field says when.
    #[verus_spec(
        ensures
            within(old(self).session.cuts(), final(self).session.cuts()),
            grown(*final(self), *old(self)),
            asks_alike(*final(self), *old(self)),
            noted(final(self).timed@) == noted(old(self).timed@) + if of.field matches Some(
                name,
            ) && terms::window_word(name@) {
                seq![Held::Str(of.text@)]
            } else {
                Seq::empty()
            },
    )]
    fn note_list(&mut self, of: &Among) {
        let timed = match &of.field {
            Some(field) => is_when(field),
            None => false,
        };
        if timed {
            self.note_time(of.text.clone(), true);
        }
        proof! { lemma_grown_flags(*self, *old(self)); }
    }

    /// A macro that nobody gave, as a term of a condition.
    #[verus_spec(r =>
        ensures
            forall|on: On, w: World, at: Scope|
                admits(w.module, w.env) && held::fits(on, w, at) ==> #[trigger] true_when(
                    w,
                    r,
                    at,
                    terms::macro_says(on, *called),
                ),
    )]
    fn macro_asked(&self, called: &Called) -> Predicate {
        let made = settled(macro_box(called, vec![Argument::Row]));
        proof_decl! { let ghost kept = made; }
        let r = self.unsure(made);
        proof! {
            let rest = match &called.given {
                Some(given) => seq![Held::Str(given@)],
                None => Seq::empty(),
            };
            let more = rest;
            if called.given is Some {
                assert(kept.args@[1] == kept.args@.last());
            }
            assert forall|on: On, w: World, at: Scope|
                admits(w.module, w.env) && held::fits(on, w, at) implies #[trigger] true_when(
                w,
                r,
                at,
                terms::macro_says(on, *called),
            ) by {
                assert(seq![whole_row(on)] + Seq::<Held>::empty() + rest =~= seq![whole_row(on)] + more);
                    lemma_macro_tells(r, kept, more, on, w, at);
                let so = macro_so(on, kept.name@, more);
                assert(true_when(w, r, at, so));
                assert(terms::macro_says(on, *called) == so);
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_> {
    // unproved(pending #5244): nothing is claimed of it until the next change proves it.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn subsearch(
        &mut self,
        pipeline: Option<&Pipeline>,
        written: &str,
        at: &At,
        table: &Table,
    ) -> Predicate {
        let Some(pipeline) = pipeline else {
            return Predicate::literal(Truth::False);
        };
        let inner = self.pipeline(pipeline).all_known();
        let names: Vec<String> = inner
            .columns
            .names()
            .iter()
            .filter(|n| !n.starts_with('_'))
            .cloned()
            .collect();
        let text = inner
            .columns
            .names()
            .iter()
            .any(|n| matches!(n.as_str(), "search" | "query"));
        let when = inner.columns.names().iter().any(|n| is_when(n));
        if when || text || (!inner.closed && !returns_fields(pipeline)) {
            self.timed.push((written.to_owned(), when));
        }
        if !inner.closed || text || when || names.is_empty() {
            // Its fields are the condition's, and the search does not say them.
            let mut unknown = Boxed::new(
                "subsearch",
                Why::Dynamic,
                vec![Argument::Of(Term::text(written)), Argument::Row],
            );
            unknown.same_answer = Some(Repeats::Run);
            return Predicate::truth(Term::boxed(unknown).at(at.span, &at.via));
        }
        let limit = Limit::by(Who::Default, MOST_OF_A_SUBSEARCH);
        let order = inner.running(self.session.profile);
        let most = inner.plan.keep(limit, Keys::None, order);
        self.slow();
        let name = self.fresh("subsearch");
        let rows = self.session.plan(&name, most, true);

        let mut fields = Vec::new();
        let mut params = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let param = format!("p{i}");
            let there = self.field(name, table);
            let column = inner.columns.get(name);
            let mut here = Term::field(&own(name), None);
            if column.is_some_and(|c| c.kind == Kind::Time) {
                here = super::table::seconds(here);
            }
            // The value is written into the search in quotes, where a `*` is
            // still a wildcard and an address with a length still a network.
            let safe = Term::call(
                "replace",
                vec![here.again(), Term::text("\\"), Term::text("\\\\")],
            )
            .with("case", Case::Exact)
            .with("lists", "each");
            let value = || Term::param(&param);
            let hit = Predicate::some_of(vec![
                Predicate::not(Predicate::present(here.again())),
                glob(value(), safe),
                Predicate::all(vec![
                    is(
                        here.again(),
                        Op::Contains(Choice::of(Case::Exact)),
                        Term::text("/"),
                    ),
                    is(value(), Op::Cidr, here),
                ]),
            ]);
            fields.push(hit);
            params.push((param, there.plain()));
        }
        let some = names
            .iter()
            .map(|n| Predicate::present(Term::field(&own(n), None)))
            .collect();
        fields.insert(0, Predicate::some_of(some));
        let hits = rows.filter(Predicate::all(fields)).group(
            Keys::None,
            vec![Aggregate::new("hits", Agg::Rows)],
            OnEmpty::Row,
        );
        let params = params
            .into_iter()
            .map(|(name, term)| {
                crate::form::list(vec![
                    crate::form::text(&name),
                    crate::form::Value::json(term),
                ])
            })
            .collect();
        let hits = Term::scalar(hits, "hits").with("params", crate::form::list(params));
        is(hits, Op::Gt, whole(0))
    }

    /// A subsearch stops after a minute, and its caller reads what it had.
    pub(super) fn slow(&mut self) {
        self.note(
            "seconds of a subsearch",
            60,
            "A subsearch that runs longer is stopped, and the search goes on with the rows it had \
             (limits.conf, maxtime).",
        );
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// The rows of a `where` that a generating command takes, over a table: those of the table
    /// for which the condition holds, as it holds in a search that is not the first.
    #[verus_spec(r =>
        requires
            old(self).elements() == Map::<Text, Text>::empty(),
        ensures
            !(terms matches Some(s) && s.terms is Some) ==> r.plan == table.plan && r.columns
                == table.columns && r.closed == table.closed && r.clock == table.clock
                && r.arrival == table.arrival && r.order == table.order,
            match terms {
                Some(s) => match s.terms {
                    Some(asked) => {
                &&& r.columns == table.columns && r.closed == table.closed && r.clock
                    == table.clock && r.arrival == table.arrival && r.order == table.order
                &&& forall|w: World, at: Scope, p: means::Plan|
                    admits(w.module, w.env) && says_plan(r.plan.formal(), p) ==> {
                        &&& p matches means::Plan::Filter { input, .. } && says_plan(
                            table.plan.formal(),
                            *input,
                        )
                        &&& (p matches means::Plan::Filter { input, .. } && (plan_table(
                            w,
                            *input,
                            at.part(0),
                        ) matches Ok(rows) ==> rows_read(
                            *old(self),
                            final(self).session.cuts(),
                            table,
                            w,
                            asked,
                            rows,
                        ))) ==> keeps(w, p, at, row_holds(*old(self), table, w, asked))
                    }
                    },
                    None => true,
                },
                None => true,
            },
    )]
    pub(super) fn kept(&mut self, table: Table, terms: Option<&Search>) -> Table {
        let Some(search) = terms else {
            return table;
        };
        let Some(asked) = &search.terms else {
            return table;
        };
        proof_decl! { let ghost me = *self; }
        let test = self.search_test(asked, &table);
        proof_decl! { let ghost said = test; }
        let r = table.filtered(test);
        proof! {
            let cuts = self.session.cuts();
            assert forall|w: World, at: Scope, p: means::Plan|
                admits(w.module, w.env) && says_plan(r.plan.formal(), p) implies {
                &&& p matches means::Plan::Filter { input, .. } && says_plan(
                    table.plan.formal(),
                    *input,
                )
                &&& (p matches means::Plan::Filter { input, .. } && (plan_table(
                    w,
                    *input,
                    at.part(0),
                ) matches Ok(rows) ==> rows_read(me, cuts, table, w, *asked, rows)))
                    ==> keeps(w, p, at, row_holds(me, table, w, *asked))
            } by {
                if let means::Plan::Filter { input, condition } = p {
                    assert(says(said.formal(), condition));
                    if plan_table(w, *input, at.part(0)) matches Ok(rows) ==> rows_read(
                        me,
                        cuts,
                        table,
                        w,
                        *asked,
                        rows,
                    ) {
                        let holds = row_holds(me, table, w, *asked);
                        if let Ok(rows) = plan_table(w, *input, at.part(0)) {
                            assert forall|k: int|
                                0 <= k < rows.len() implies #[trigger] tells(
                                w,
                                condition,
                                at.part(9).on(k as nat, rows[k].row),
                                holds(rows[k].row),
                            ) by {
                                let here = at.part(9).on(k as nat, rows[k].row);
                                let on = on_row(me, table, w, rows[k].row);
                                assert(me.fits(table, on, w, here));
                                assert(true_when(w, said, here, holds(rows[k].row)));
                            }
                        }
                        lemma_filter_rows(w, p, at, holds);
                    }
                }
            }
        }
        r
    }
}

/// No order: whoever reads it takes any.
pub(super) fn any_order() -> Choice<Order> {
    Choice::of(Order::default())
}

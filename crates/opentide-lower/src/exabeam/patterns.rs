//! `RGX`, `RGXi`, `WLD`, `WLDi` and a value between slashes.
//!
//! What is proved: each test is true of a row exactly when `meaning` says that the
//! field has a match. What RE2 refuses is the crate `opentide_exabeam`'s to say.
use opentide_core::ByteSpan;
use opentide_exabeam::check::{re2_groups, re2_refusal};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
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
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

use super::column::Column;
#[cfg(verus_keep_ghost)]
use super::compared::asked;
use super::glyphs::{
    Glyph, Scalar, alike, anywhere, doubles, foreign, is, pattern, skip, starts, unescaped,
    wld_glyphs,
};
#[cfg(verus_keep_ghost)]
use super::glyphs::{proper, text_in, writes};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named, has_match, like, open_name, other, some_text};
#[cfg(verus_keep_ghost)]
use super::place::asks_so;
use super::place::{Lower, unknown};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, lemma_absent, lemma_there, open_json};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, true_when, worth};
use crate::words::{As, Case, Dialect, Span, Wildcards};

verus! {

/// What a match of one pattern that RE2 may be given is: `meaning::is_regex_match`
/// of it.
pub open spec fn regex_reading(q: Asked, of: Named, pattern: Text, case: Option<Case>) -> bool {
    if meaning::starts(pattern, "(?i)"@) {
        some_text(q, of, |s: Text| has_match(pattern.skip(4), Case::Simple, s))
    } else {
        let case = match case {
            Some(case) => case,
            None => if other(q, "slash_case"@) {
                Case::Exact
            } else {
                Case::Simple
            },
        };
        some_text(q, of, |s: Text| has_match(pattern, case, s))
    }
}

/// The case that a `WLD` ignores: `meaning::is_wld_match`'s.
pub open spec fn wld_case(q: Asked, exact: bool, foreign: bool) -> Case {
    if exact {
        Case::Exact
    } else if foreign && other(q, "folding"@) {
        Case::Ascii
    } else {
        Case::Simple
    }
}

/// A case that is one of two is read as that.
proof fn lemma_open_case(why: crate::form::Unknown, a: Case, b: Case)
    requires
        why.name().len() > 0,
    ensures
        form::option::<Case>(
            open_json(why, formal::Json::List(seq![a.formal(), b.formal()])),
        ) matches Some(c) && forall|e: Env| #[trigger]
            taken(e, c) == if (e.opened)(why.name()).nth == 1 {
                b
            } else {
                a
            },
{
    reveal_strlit("open");
    reveal_strlit("id");
    reveal_strlit("reason");
    reveal_strlit("example");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("any");
    a.lemma_reads();
    b.lemma_reads();
    let list = formal::Json::List(seq![a.formal(), b.formal()]);
    let j = open_json(why, list);
    let all = j->Object_0;
    assert("id"@[0] != "at"@[0]);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    let keys = seq!["open"@, "id"@, "reason"@, "example"@] + seq!["at"@, "via"@, "written"@];
    assert(keys[0] == "open"@ && keys[1] == "id"@ && keys[2] == "reason"@);
    assert forall|i: int| 0 <= i < all.len() implies keys.contains((#[trigger] all[i]).0) by {
        assert(all[i].0 == keys[i]);
    }
    assert(form::exactly(j, keys)) by {
        reveal(form::exactly);
    }
    assert(get(j, "at"@) is None);
    assert(get(j, "via"@) is None);
    assert(get(j, "written"@) is None);
    assert(form::only(j, seq!["open"@, "id"@, "reason"@, "example"@])) by {
        reveal(form::only);
    }
    assert(form::word_of::<Case>(a.formal()) == Some(a));
    assert(form::word_of::<Case>(b.formal()) == Some(b));
    let read = |v: formal::Json| form::word_of::<Case>(v);
    assert(form::all_of(list, read) matches Some(of) && of =~= seq![a, b]);
    assert(has_key(j, "open"@));
}

/// What has a text is a value, and is no list.
proof fn lemma_one_text(v: Value)
    ensures
        as_text(one(v)) == as_text(v),
        as_text(v) is Some ==> !(one(v) is Missing) && !(one(v) is List),
{
    opentide_semantics::value::lemma_one_is_settled(v);
}

/// A test of a regular expression of RE2, somewhere in the text.
spec fn matching() -> means::Op {
    means::Op::Regex(means::Choice::Set(Dialect::Re2), ""@, means::Choice::Set(Span::Part))
}

/// It says whether the text of a value has a match.
#[verifier::spinoff_prover]
proof fn lemma_regex_value(w: World, case: means::Choice<Case>, v: Value, pattern: Text)
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            asked(matching(), case, Some(As::Str)),
            v,
            Value::Str(pattern),
        ) is True == (as_text(v) matches Some(s) && has_match(pattern, taken(w.env, case), s)),
{
    reveal(opentide_semantics::test::on_texts);
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    lemma_one_text(v);
}

/// A test of a pattern of `*` and `?` says whether the text of a value is like
/// the characters that the pattern was written from.
#[verifier::spinoff_prover]
proof fn lemma_glob_value(
    w: World,
    case: means::Choice<Case>,
    v: Value,
    written: Text,
    of: Seq<Glyph>,
)
    requires
        writes(written, of),
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            asked(means::Op::Glob(means::Choice::Set(Wildcards::StarMark)), case, Some(As::Str)),
            v,
            Value::Str(written),
        ) is True == (as_text(v) matches Some(s) && like(taken(w.env, case), s, of)),
{
    reveal(opentide_semantics::test::on_texts);
    lemma_one_text(v);
    let folded = taken(w.env, case);
    assert(opentide_semantics::text::pieces(written, Wildcards::StarMark, folded) == of.map_values(
        |g: Glyph| meaning::piece(g, folded),
    ));
}

} // verus!

/// Whether RE2 refuses a pattern.
// unproved(library): the crate `regex_syntax` reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::refused(of@))]
pub fn refused(of: &str) -> bool {
    re2_refusal(of).is_some()
}

/// The patterns that RE2 may be given for a written one: the one that the string
/// holds, and the string as written where it has `\\`. RE2 is given none that it
/// refuses.
#[verus_spec(r =>
    ensures
        text_in(r.0) == (if meaning::refused(meaning::unescaped(written@)) {
            None
        } else {
            Some(meaning::unescaped(written@))
        }),
        text_in(r.1) == (if opentide_semantics::text::contains(written@, r"\\"@) && !meaning::refused(written@) {
            Some(written@)
        } else {
            None
        }),
)]
fn readings(written: &str) -> (Option<String>, Option<String>) {
    let read = unescaped(written);
    let first = if refused(&read) { None } else { Some(read) };
    let second = if doubles(written) && !refused(written) {
        Some(written.to_owned())
    } else {
        None
    };
    (first, second)
}

/// The patterns that RE2 may be given for one that the query writes: `readings` of what
/// is between its quotes.
#[verus_spec(r =>
    ensures
        text_in(r.0) == (if meaning::refused(meaning::unescaped(meaning::body(written@))) {
            None
        } else {
            Some(meaning::unescaped(meaning::body(written@)))
        }),
        text_in(r.1) == (if opentide_semantics::text::contains(meaning::body(written@), r"\\"@)
            && !meaning::refused(meaning::body(written@)) {
            Some(meaning::body(written@))
        } else {
            None
        }),
)]
pub fn takes(written: &str) -> (Option<String>, Option<String>) {
    let body = Scalar::read(written).body;
    readings(&body)
}

/// How many groups a pattern captures.
// unproved(library): the crate `regex_syntax` reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == super::results::group_count(pattern@))]
pub fn captures(pattern: &str) -> usize {
    re2_groups(pattern)
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Whether the text of a field has a match of one pattern, in this case.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, c: means::Choice<Case>|
                #![trigger self.fits(q, w, s), taken(q.env, c)]
                self.fits(q, w, s) && form::option::<Case>(case.formal()) == Some(c)
                    ==> true_when(w, r, s, some_text(q, of.means(), |t: Text| has_match(pattern@, taken(q.env, c), t))),
    )]
    fn matched(&self, of: &Column, pattern: &str, case: Choice<Case>, at: ByteSpan) -> Predicate {
        let value = Term::text(pattern);
        let op = Op::Regex(case, Dialect::Re2, "", Span::Part);
        proof_decl! { let ghost (made, asks) = (value, op); }
        let r = self.against(of, op, Some(As::Str), value, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, c: means::Choice<Case>|
                #![trigger self.fits(q, w, s), taken(q.env, c)]
                self.fits(q, w, s) && form::option::<Case>(case.formal()) == Some(c)
                implies true_when(w, r, s, some_text(q, of.means(), |t: Text| has_match(pattern@, taken(q.env, c), t))) by {
                lemma_text_worth(w, made, s, pattern@);
                Dialect::Re2.lemma_reads();
                Span::Part.lemma_reads();
                let p = asked(matching(), c, Some(As::Str));
                assert(asks_so(p, asks, Some(As::Str)));
                let text_is = |t: Text| has_match(pattern@, taken(q.env, c), t);
                let so = |v: Value| as_text(v) matches Some(t) && text_is(t);
                let bound = Value::Str(pattern@);
                assert forall|v: Value| (#[trigger] compare(w.env, w.module.tokenizers, p, v, bound) is True) == so(v) by {
                    lemma_regex_value(w, c, v, pattern@);
                }
                assert(true_when(w, r, s, meaning::some_value(q, of.means(), so)));
                assert(meaning::some_value(q, of.means(), so) == some_text(q, of.means(), text_is));
            }
        }
        r
    }

    /// Whether the text of a field has a match of one pattern that RE2 may be
    /// given: a `(?i)` before it ignores the case.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, regex_reading(q, of.means(), pattern@, case)),
    )]
    fn reading(&self, of: &Column, pattern: &str, case: Option<Case>, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("(?i)"); }
        if starts(pattern, "(?i)") {
            let rest = skip(pattern, 4);
            let folded = Choice::of(Case::Simple);
            proof_decl! { let ghost made = folded; }
            let r = self.matched(of, &rest, folded, at);
            proof! {
                Case::Simple.lemma_reads();
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, regex_reading(q, of.means(), pattern@, case)) by {
                    let c = means::Choice::Set(Case::Simple);
                    assert(taken(q.env, c) == Case::Simple);
                    let got = |t: Text| has_match(rest@, taken(q.env, c), t);
                    let want = |t: Text| has_match(pattern@.skip(4), Case::Simple, t);
                    assert(got =~= want);
                }
            }
            return r;
        }
        match case {
            Some(known) => {
                let folded = Choice::of(known);
                proof_decl! { let ghost made = folded; }
                let r = self.matched(of, pattern, folded, at);
                proof! {
                    known.lemma_reads();
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, regex_reading(q, of.means(), pattern@, case)) by {
                        let c = means::Choice::Set(known);
                        assert(taken(q.env, c) == known);
                        let got = |t: Text| has_match(pattern@, taken(q.env, c), t);
                        let want = |t: Text| has_match(pattern@, known, t);
                        assert(got =~= want);
                    }
                }
                r
            }
            None => {
                let why = unknown("slash_case");
                let folded = Choice::open(&why, Case::Simple, Case::Exact);
                proof_decl! { let ghost made = folded; }
                let r = self.matched(of, pattern, folded, at);
                proof! {
                    reveal_strlit("exabeam:");
                    lemma_open_case(why, Case::Simple, Case::Exact);
                    let c = form::option::<Case>(made.formal())->0;
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, regex_reading(q, of.means(), pattern@, case)) by {
                        let meant = if other(q, "slash_case"@) { Case::Exact } else { Case::Simple };
                        assert(taken(q.env, c) == meant);
                        let got = |t: Text| has_match(pattern@, taken(q.env, c), t);
                        let want = |t: Text| has_match(pattern@, meant, t);
                        assert(got =~= want);
                    }
                }
                r
            }
        }
    }

    /// Whether a field has a match of a pattern of RE2. `case` is `None` for one
    /// between slashes, whose case no page gives.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_regex_match(q, of.means(), written@, case, at)),
    )]
    pub fn regex(&self, of: &Column, written: &str, case: Option<Case>, at: ByteSpan) -> Predicate {
        match readings(written) {
            (Some(first), Some(second)) => {
                let one = self.reading(of, &first, case, at);
                let two = self.reading(of, &second, case, at);
                proof_decl! { let ghost (a, b) = (one, two); }
                let r = self.either("regex_backslash", one, two, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_regex_match(q, of.means(), written@, case, at)) by {
                        let x = regex_reading(q, of.means(), first@, case);
                        let y = regex_reading(q, of.means(), second@, case);
                        assert(true_when(w, a, s, x));
                        assert(true_when(w, b, s, y));
                    }
                }
                r
            }
            (Some(first), None) => self.reading(of, &first, case, at),
            (None, Some(second)) => self.reading(of, &second, case, at),
            (None, None) => self.boxed("RGX", Why::Unsupported, at),
        }
    }

    /// Whether the text of a field is like a pattern of `*` and `?`. `outside`
    /// says whether the written one has a character outside ASCII.
    #[verus_spec(r =>
        requires
            proper(of_pattern@),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                ==> true_when(w, r, s, some_text(q, of.means(), |t: Text| like(wld_case(q, exact, outside), t, of_pattern@))),
    )]
    fn globbed(
        &self,
        of: &Column,
        of_pattern: &[Glyph],
        exact: bool,
        outside: bool,
        at: ByteSpan,
    ) -> Predicate {
        let written = pattern(of_pattern);
        let why = unknown("folding");
        let case = if exact {
            Choice::of(Case::Exact)
        } else if outside {
            Choice::open(&why, Case::Simple, Case::Ascii)
        } else {
            Choice::of(Case::Simple)
        };
        proof_decl! { let ghost folded = case; }
        proof! {
            reveal_strlit("exabeam:");
            Case::Exact.lemma_reads();
            Case::Simple.lemma_reads();
            if !exact && outside {
                lemma_open_case(why, Case::Simple, Case::Ascii);
            }
        }
        let value = Term::text(&written);
        let op = Op::Glob(case, Wildcards::StarMark);
        proof_decl! { let ghost (made, asks) = (value, op); }
        let r = self.against(of, op, Some(As::Str), value, at);
        proof! {
            let c = form::option::<Case>(folded.formal())->0;
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                implies true_when(w, r, s, some_text(q, of.means(), |t: Text| like(wld_case(q, exact, outside), t, of_pattern@))) by {
                lemma_text_worth(w, made, s, written@);
                Wildcards::StarMark.lemma_reads();
                assert(taken(q.env, c) == wld_case(q, exact, outside));
                let p = asked(means::Op::Glob(means::Choice::Set(Wildcards::StarMark)), c, Some(As::Str));
                assert(asks_so(p, asks, Some(As::Str)));
                let text_is = |t: Text| like(wld_case(q, exact, outside), t, of_pattern@);
                let so = |v: Value| as_text(v) matches Some(t) && text_is(t);
                let bound = Value::Str(written@);
                assert forall|v: Value| (#[trigger] compare(w.env, w.module.tokenizers, p, v, bound) is True) == so(v) by {
                    lemma_glob_value(w, c, v, written@, of_pattern@);
                }
                assert(true_when(w, r, s, meaning::some_value(q, of.means(), so)));
                assert(meaning::some_value(q, of.means(), so) == some_text(q, of.means(), text_is));
            }
        }
        r
    }

    /// The same where no page says whether a backslash before `*` or `?` escapes
    /// it: `escaped` is the pattern if it does.
    #[verus_spec(r =>
        requires
            proper(escaped@),
            proper(literal@),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                ==> true_when(w, r, s, some_text(q, of.means(), |t: Text| like(
                    wld_case(q, exact, outside),
                    t,
                    if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                ))),
    )]
    fn either_escape(
        &self,
        of: &Column,
        escaped: &[Glyph],
        literal: &[Glyph],
        exact: bool,
        outside: bool,
        at: ByteSpan,
    ) -> Predicate {
        if alike(escaped, literal) {
            let r = self.globbed(of, escaped, exact, outside, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                    implies true_when(w, r, s, some_text(q, of.means(), |t: Text| like(
                        wld_case(q, exact, outside),
                        t,
                        if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                    ))) by {
                    let got = |t: Text| like(wld_case(q, exact, outside), t, escaped@);
                    let want = |t: Text| like(
                        wld_case(q, exact, outside),
                        t,
                        if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                    );
                    assert(got =~= want);
                }
            }
            return r;
        }
        let one = self.globbed(of, escaped, exact, outside, at);
        let two = self.globbed(of, literal, exact, outside, at);
        proof_decl! { let ghost (a, b) = (one, two); }
        let r = self.either("wildcard_escape", one, two, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                implies true_when(w, r, s, some_text(q, of.means(), |t: Text| like(
                    wld_case(q, exact, outside),
                    t,
                    if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                ))) by {
                let first = |t: Text| like(wld_case(q, exact, outside), t, escaped@);
                let second = |t: Text| like(wld_case(q, exact, outside), t, literal@);
                let x = some_text(q, of.means(), first);
                let y = some_text(q, of.means(), second);
                assert(true_when(w, a, s, x));
                assert(true_when(w, b, s, y));
                let want = |t: Text| like(
                    wld_case(q, exact, outside),
                    t,
                    if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                );
                if other(q, "wildcard_escape"@) {
                    assert(second =~= want);
                } else {
                    assert(first =~= want);
                }
            }
        }
        r
    }

    /// Whether it is as a pattern of `*` and `?` says, or has a part that is.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_wld_match(q, of.means(), written@, exact)),
    )]
    pub fn wld(&self, of: &Column, written: &str, exact: bool, at: ByteSpan) -> Predicate {
        let outside = foreign(written);
        let escaped = wld_glyphs(written, true);
        let literal = wld_glyphs(written, false);
        // No page says whether something may stand before and behind a match.
        let wide_escaped = anywhere(&escaped);
        let wide_literal = anywhere(&literal);
        let whole = self.either_escape(of, &escaped, &literal, exact, outside, at);
        proof_decl! { let ghost a = whole; }
        if alike(&escaped, &wide_escaped) && alike(&literal, &wide_literal) {
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, whole, s, meaning::is_wld_match(q, of.means(), written@, exact)) by {
                    let case = if exact { Case::Exact } else { meaning::folding(q, written@) };
                    assert(case == wld_case(q, exact, outside));
                    let plain = meaning::wld_glyphs(written@, !other(q, "wildcard_escape"@));
                    let meant = if other(q, "wld_anchor"@) { meaning::anywhere(plain) } else { plain };
                    assert(meant == if other(q, "wildcard_escape"@) { literal@ } else { escaped@ });
                    let got = |t: Text| like(
                        wld_case(q, exact, outside),
                        t,
                        if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                    );
                    let want = |t: Text| like(case, t, meant);
                    assert(got =~= want);
                }
            }
            return whole;
        }
        let part = self.either_escape(of, &wide_escaped, &wide_literal, exact, outside, at);
        proof_decl! { let ghost b = part; }
        let r = self.either("wld_anchor", whole, part, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_wld_match(q, of.means(), written@, exact)) by {
                let case = if exact { Case::Exact } else { meaning::folding(q, written@) };
                assert(case == wld_case(q, exact, outside));
                let plain = meaning::wld_glyphs(written@, !other(q, "wildcard_escape"@));
                let meant = if other(q, "wld_anchor"@) { meaning::anywhere(plain) } else { plain };
                let first = |t: Text| like(
                    wld_case(q, exact, outside),
                    t,
                    if other(q, "wildcard_escape"@) { literal@ } else { escaped@ },
                );
                let second = |t: Text| like(
                    wld_case(q, exact, outside),
                    t,
                    if other(q, "wildcard_escape"@) { wide_literal@ } else { wide_escaped@ },
                );
                let x = some_text(q, of.means(), first);
                let y = some_text(q, of.means(), second);
                assert(true_when(w, a, s, x));
                assert(true_when(w, b, s, y));
                let want = |t: Text| like(case, t, meant);
                if other(q, "wld_anchor"@) {
                    assert(second =~= want);
                } else {
                    assert(first =~= want);
                }
            }
        }
        r
    }

    /// `field:RGX("…")` and the other three.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_called(q, of.means(), name@, given@, at)),
    )]
    pub fn called(&self, of: &Column, name: &str, given: &[String], at: ByteSpan) -> Predicate {
        if given.len() != 1 {
            return self.boxed(name, Why::Unresolved, at);
        }
        let written = Scalar::read(&given[0]).body;
        if is(name, "rgx") {
            self.regex(of, &written, Some(Case::Exact), at)
        } else if is(name, "rgxi") {
            self.regex(of, &written, Some(Case::Simple), at)
        } else if is(name, "wld") {
            self.wld(of, &written, true, at)
        } else if is(name, "wldi") {
            self.wld(of, &written, false, at)
        } else {
            self.boxed(name, Why::Unresolved, at)
        }
    }

    /// A function that stands alone.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::call_holds(q, name@, given@, at)),
    )]
    pub fn alone(&self, name: &str, given: &[String], at: ByteSpan) -> Predicate {
        if given.len() != 1 {
            return self.boxed(name, Why::Unresolved, at);
        }
        // "Searches for records that have a raw log that matches": the fields of
        // an event need not have the raw log.
        let written = Scalar::read(&given[0]).body;
        if is(name, "rgx") {
            self.boxed_of("RGX", Why::Unsupported, &written, at)
        } else if is(name, "rgxi") {
            self.boxed_of("RGXI", Why::Unsupported, &written, at)
        } else if is(name, "wld") {
            self.boxed_of("WLD", Why::Unsupported, &written, at)
        } else if is(name, "wldi") {
            self.boxed_of("WLDI", Why::Unsupported, &written, at)
        } else {
            self.boxed(name, Why::Unresolved, at)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{captures, readings};

    #[test]
    fn the_groups_of_a_pattern_are_counted() {
        for (pattern, groups) in [
            ("a.c", 0),
            ("(?:a)b", 0),
            ("a(b)", 1),
            ("(a)(?P<n>b(c))", 3),
        ] {
            assert_eq!(captures(pattern), groups, "{pattern}");
        }
    }

    #[test]
    fn a_reading_that_re2_refuses_is_none() {
        for (written, first, second) in [
            ("a.c", Some("a.c"), None),
            (r"a\.c", Some(r"a\.c"), None),
            (r"a\\.c", Some(r"a\.c"), Some(r"a\\.c")),
            (r#"a\"c"#, Some(r#"a"c"#), None),
            // One backslash before `d`, or an escaped backslash before it.
            (r"\\d", Some(r"\d"), Some(r"\\d")),
            // Only the string as written is a pattern.
            (r"\\", None, Some(r"\\")),
            ("(", None, None),
        ] {
            let (one, two) = readings(written);
            assert_eq!(
                (one.as_deref(), two.as_deref()),
                (first, second),
                "{written}"
            );
        }
    }
}

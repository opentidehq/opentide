//! A list asked of what a script computes: `length(name) in (1, 2)`, `concat(a, b) : "x*"`.
//!
//! What is proved: the script's test tells of each value it computes what the meaning says of
//! it (`script_finds`), and the answer is the meaning's (`listing`).
#[cfg(verus_keep_ghost)]
use super::super::asked::followed;
#[cfg(verus_keep_ghost)]
use super::super::chain;
#[cfg(verus_keep_ghost)]
use super::super::computed::{carried_so, lemma_computed_signed};
#[cfg(verus_keep_ghost)]
use super::super::connected::{answers, lemma_is, turned_answer};
#[cfg(verus_keep_ghost)]
use super::super::doubles::{
    asks_so, by_op, is_zero_value, lemma_compared, lemma_meets_asked, one_zero,
};
#[cfg(verus_keep_ghost)]
use super::super::kinds::is_sound;
use super::super::kinds::{Kind, converted, is_fraction, is_large, is_past_floats, is_past_int};
#[cfg(verus_keep_ghost)]
use super::super::nulls::{
    constant_answer, lacking, lemma_gone_stops, lemma_nameless_unmapped, one_names, some_lack,
};
use super::super::nulls::{has_named_run, reads_places_only};
use super::super::script::{Number, signed, whole};
#[cfg(verus_keep_ghost)]
use super::super::script::{columns_of, comes_to, grew, runs_of, sign_value};
#[cfg(verus_keep_ghost)]
use super::super::shape::{
    any_mapped, is_sure, lemma_sure_mapped, lemma_unmapped, meant, text_views,
};
use super::super::shape::{fields_in, without_plus};
#[cfg(verus_keep_ghost)]
use super::super::{Bound, renamed};
use super::super::{
    Cond, Lower, is_condition, is_minus_zero, literal_of, reads_a_field, reads_a_sure_field,
};
use super::{
    among_literals, among_texts, any_null, by_wildcard, copied, in_java, noughts, one_text,
    text_terms, union, without_minus,
};
#[cfg(verus_keep_ghost)]
use super::{
    among_of, has_minus_nought, has_nought, is_minus_nought, is_plain_nought, lemma_among_texts,
    lemma_filtered, lemma_meets_each, lemma_no_value_meets, lemma_pair, lemma_plain_among,
    lemma_there_present, lemma_written_null, meant_values, meets, meets_in, not_minus, not_null,
    plain_one, read_from, texts_of, wild_one,
};
#[cfg(verus_keep_ghost)]
use crate::called::per_text;
use crate::called::{in_simple_lower_case, in_simple_upper_case};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    self, another_in_a_list, anywhere, bare, boxed_list, constant, false_of_null, listed_box,
    listed_literals, listed_null, listed_value, lists_null, mapped_in, number_kind, one_value,
    ored_box, rounded_to, scaled_field, script_lists, takes, text_of_how, unfollowed, unplussed,
    unsaid_number,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_stars, are_picks, computed, empty_beside, every_expression, has_in_java, has_wildcard,
    in_java as java_has, is_in_lines, is_text, java_differs, literal_in, may, minus, names_a_field,
    not_read_by_java, one_text_in, patterns_in, reads, same_letter, same_letters, script_finds,
    script_like, script_one, script_regex, signed_zero, stops, union_of, unsaid_regex, with_zero,
    worked,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked};
use crate::eql::value::Literal;
#[cfg(verus_keep_ghost)]
use crate::eql::value::is_nought;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
use crate::index::{any_of, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, itself};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_one_of_tells, lemma_regex_op, lemma_tests_tell, one_meets, plain, tells, there,
    true_when, worth,
};
use crate::unread::ask_mir;
#[cfg(verus_keep_ghost)]
use crate::unread::mir_reads;
use crate::words::{Case, Dialect, Span, Truth};
use opentide_eql::reading::{Expr, How};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Says, Sign};
use opentide_mir::spelled::{cased, characters};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Mapping, one_to_one, unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, listed, one, scaled, two_to};
use vstd::prelude::*;

verus! {

// What a script's test tells -------------------------------------------------
/// What a list is asked of: only `in` asks for the sign of a zero.
spec fn given(how: How, x: Value, minus: bool) -> Value {
    if how is In {
        with_zero(x, minus)
    } else {
        x
    }
}

/// Whether what a script has worked out, `x` with the sign it carries, is among literals.
spec fn lists(
    q: Asked,
    how: How,
    among: Seq<Written>,
    constant: bool,
    x: Value,
    minus: bool,
) -> bool {
    script_finds(q, how, given(how, x, minus), among, constant)
}

/// Whether a test tells that of each value of a term and the sign beside it. `signs`: a zero is
/// among the literals, and else no sign is asked for.
spec fn asks_list(
    last: Predicate,
    term: Term,
    zeros: Option<Term>,
    how: How,
    among: Seq<Written>,
    constant: bool,
    signs: bool,
) -> bool {
    forall|q: Asked, w: World, here: Scope, x: Value, minus: bool|
        #![trigger worth(w, term, here, x), lists(q, how, among, constant, x, minus)]
        q.env == w.env && q.own == w.module.tokenizers && worth(w, term, here, x) && carried_so(
            w,
            zeros,
            here,
            if zeros is Some {
                Some(minus)
            } else {
                None
            },
        ) && (zeros is None && signs ==> !minus) ==> true_when(
            w,
            last,
            here,
            lists(q, how, among, constant, x, minus),
        )
}

/// The literals as a list reads them beside a kind of number.
spec fn rounded_all(kind: conditions::Kind, among: Seq<Written>) -> Seq<Written> {
    among.map_values(|w: Written| rounded_to(kind, w))
}

/// What a script computes has the sign it carries where it is a zero, also a number that the
/// query writes.
proof fn lemma_given(q: Asked, how: How, of: Expr, picks: Seq<Value>)
    requires
        !stops(q, of, picks, false),
    ensures
        listed_value(q, how, of, picks) == given(
            how,
            worked(q, of, picks),
            may(q, of) && minus(q, of, picks),
        ),
{
    if how is In {
        if literal_in(of) matches Some(w) && (w is Int || w is Real) {
            let v = itself(literal_in(of)->0);
            assert(worked(q, of, picks) == v);
            assert(computed(q, of, picks) == v);
            assert(one(v) == v);
            assert(with_zero(v, may(q, of) && minus(q, of, picks)) == v);
        } else {
            if literal_in(of) == Some(Written::Null) {
                assert(worked(q, of, picks) is Missing);
                assert(with_zero(Value::Missing, may(q, of) && minus(q, of, picks))
                    == Value::Missing);
            } else {
                lemma_computed_signed(q, of, picks);
            }
        }
    }
}

/// Some picks of the fields are as the test of a script says.
#[verifier::spinoff_prover]
proof fn lemma_list_meets(
    start: Lower,
    read: Lower,
    of: Expr,
    term: Term,
    zeros: Option<Term>,
    last: Predicate,
    ran: Predicate,
    how: How,
    kind: conditions::Kind,
    among: Seq<Written>,
    constant: bool,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        start.fits(q, w, at),
        start.reads.script matches Some(before) && before@.len() == 0,
        !start.reads.places,
        grew(start, read, reads(of), runs_of(of, false), comes_to(of, term, zeros, false)),
        zeros is Some == (start.reads.signs && may(q, of)),
        number_kind(q, of) == kind,
        asks_list(last, term, zeros, how, rounded_all(kind, among), constant, start.reads.signs),
        read.reads.script matches Some(after) && chain::ended(after@, ran, last),
    ensures
        true_when(w, ran, at, script_lists(q, how, of, among, constant)),
{
    hide(script_finds);
    hide(stops);
    hide(may);
    hide(minus);
    hide(worked);
    hide(listed_value);
    hide(given);
    let after = read.reads.script->0@;
    let fields = reads(of);
    let own = rounded_all(kind, among);
    assert(conditions::all_rounded(q, of, among) =~= own);
    let hold = |p: Seq<Value>|
        !stops(q, of, p, false) && script_finds(q, how, listed_value(q, how, of, p), own, constant);
    let empty = Seq::<Bound>::empty();
    assert(start.reads.script->0@ =~= empty);
    assert(after.take(0) =~= empty);
    assert(chain::columns(empty) =~= Seq::<Text>::empty());
    assert(chain::columns(after) =~= columns_of(renamed(start.renamed), fields));
    assert(chain::of_fields(q, at, after, fields));
    assert(chain::readable(after) ==> forall|picks: Seq<Value>, here: Scope| #[trigger]
        chain::named(w, at, after, picks, here) ==> true_when(w, last, here, hold(picks))) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>, here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) implies true_when(
                w,
                last,
                here,
                hold(picks),
            ) by {
                chain::lemma_named(w, at, after, picks, here);
                assert(picks.len() == fields.len());
                assert(after.take(after.len() as int) =~= after);
                assert(picks.subrange(0, fields.len() as int) =~= picks);
                let x = worked(q, of, picks);
                assert(worth(w, term, here, x) && !stops(q, of, picks, false));
                let below = may(q, of) && minus(q, of, picks);
                assert(carried_so(
                    w,
                    zeros,
                    here,
                    if zeros is Some {
                        Some(below)
                    } else {
                        None
                    },
                ));
                lemma_given(q, how, of, picks);
                assert(lists(q, how, own, constant, x, below) == hold(picks));
            }
        }
    }
    assert(chain::readable(after) ==> forall|picks: Seq<Value>| #[trigger]
        are_picks(q, fields, picks) && hold(picks) ==> exists|here: Scope| #[trigger]
            chain::named(w, at, after, picks, here)) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>| #[trigger]
                are_picks(q, fields, picks) && hold(picks) implies exists|here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) by {
                assert(chain::named(w, at, empty, Seq::empty(), at));
                assert(runs_of(of, false)(q, picks));
                assert(Seq::<Value>::empty() + picks =~= picks);
            }
        }
    }
    assert(chain::sound(w, at, empty));
    assert(chain::answers(q, w, at, after, fields, last, hold));
    assert((exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks))
        == script_lists(q, how, of, among, constant)) by {
        if script_lists(q, how, of, among, constant) {
            let picks = choose|picks: Seq<Value>| #[trigger]
                are_picks(q, reads(of), picks) && !stops(q, of, picks, false) && script_finds(
                    q,
                    how,
                    listed_value(q, how, of, picks),
                    conditions::all_rounded(q, of, among),
                    constant,
                );
            assert(hold(picks));
        }
    }
}

// Texts ----------------------------------------------------------------------
/// A text as Java's `equalsIgnoreCase` compares it: each letter in its upper case, and that in
/// lower case.
spec fn java_case(t: Text) -> Text {
    unicode_lower(unicode_upper(t, false), false)
}

/// Two texts are one "of every letter" where they are one in that case.
proof fn lemma_java_case(s: Text, t: Text)
    ensures
        same_letters(s, t) == (java_case(s) == java_case(t)),
{
    reveal(unicode_lower);
    reveal(unicode_upper);
    let (a, b) = (java_case(s), java_case(t));
    assert(a.len() == s.len() && b.len() == t.len());
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == one_to_one(
        Mapping::Lower,
        one_to_one(Mapping::Upper, s[i]),
    ) by {}
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == one_to_one(
        Mapping::Lower,
        one_to_one(Mapping::Upper, t[i]),
    ) by {}
    if same_letters(s, t) {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
            assert(same_letter(s[i], t[i]));
        }
        assert(a =~= b);
    }
    if a == b {
        assert forall|i: int| 0 <= i < s.len() implies same_letter(#[trigger] s[i], t[i]) by {
            assert(a[i] == b[i]);
        }
    }
}

/// A text is another one where they are the same.
proof fn lemma_one_text(w: World, a: Text, b: Text)
    ensures
        meets_in(w, Case::Exact, Value::Str(a), b) == (a == b),
{
    let q = arbitrary::<Asked>();
    let q = Asked { env: w.env, own: w.module.tokenizers, ..q };
    let x = Value::Str(a);
    lemma_compared(q, means::Op::Eq, x, Value::Str(b));
    assert(listed(one(x)) =~= seq![x]);
    assert(one(listed(one(x))[0]) == x);
}

/// What the module makes of a value to compare it "of every letter".
spec fn in_java_case(v: Value) -> Value {
    per_text(
        per_text(v, |s: Text| Value::Str(unicode_upper(s, false))),
        |s: Text| Value::Str(unicode_lower(s, false)),
    )
}

/// Whether a value is one of some texts: as they are written, or "of every letter".
spec fn one_is(q: Asked, folded: bool, v: Value, texts: Seq<String>) -> bool {
    exists|k: int| 0 <= k < texts.len() && is_text(q, folded, v, (#[trigger] texts[k])@)
}

/// The definition's test of some texts, as they are written, is that.
proof fn lemma_unfolded(w: World, q: Asked, v: Value, texts: Seq<String>)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
    ensures
        among_of(w, None, v, texts) == one_is(q, false, v, texts),
{
    lemma_plain_among(w, None, v, texts);
    if one_is(q, false, v, texts) {
        let k = choose|k: int| 0 <= k < texts.len() && is_text(q, false, v, (#[trigger] texts[k])@);
        assert(meets_in(w, Case::Exact, v, texts[k]@));
    }
    if exists|k: int| 0 <= k < texts.len() && meets_in(w, Case::Exact, v, (#[trigger] texts[k])@) {
        let k = choose|k: int|
            0 <= k < texts.len() && meets_in(w, Case::Exact, v, (#[trigger] texts[k])@);
        assert(is_text(q, false, v, texts[k]@));
    }
}

/// That is one of the texts, each in the same case, where the value is one of them.
proof fn lemma_folded(w: World, q: Asked, v: Value, texts: Seq<String>, made: Seq<String>)
    requires
        made.len() == texts.len(),
        forall|i: int| 0 <= i < made.len() ==> (#[trigger] made[i])@ == java_case(texts[i]@),
    ensures
        among_of(w, None, in_java_case(v), made) == exists|k: int|
            0 <= k < texts.len() && is_text(q, true, v, (#[trigger] texts[k])@),
{
    let x = in_java_case(v);
    lemma_plain_among(w, None, x, made);
    match as_text(v) {
        Some(s) => {
            let up = unicode_upper(s, false);
            assert(as_text(Value::Str(up)) == Some(up));
            assert(x == Value::Str(java_case(s)));
            assert forall|k: int| 0 <= k < texts.len() implies #[trigger] meets_in(
                w,
                Case::Exact,
                x,
                made[k]@,
            ) == is_text(q, true, v, texts[k]@) by {
                lemma_one_text(w, java_case(s), made[k]@);
                lemma_java_case(s, texts[k]@);
            }
            if exists|k: int| 0 <= k < texts.len() && is_text(q, true, v, (#[trigger] texts[k])@) {
                let k = choose|k: int|
                    0 <= k < texts.len() && is_text(q, true, v, (#[trigger] texts[k])@);
                assert(meets_in(w, Case::Exact, x, made[k]@));
            }
            if exists|k: int|
                0 <= k < made.len() && meets_in(w, Case::Exact, x, (#[trigger] made[k])@) {
                let k = choose|k: int|
                    0 <= k < made.len() && meets_in(w, Case::Exact, x, (#[trigger] made[k])@);
                assert(is_text(q, true, v, texts[k]@));
            }
        },
        None => {
            assert(as_text(Value::Missing) is None);
            assert(x is Missing);
            assert forall|k: int| 0 <= k < made.len() implies !meets_in(
                w,
                Case::Exact,
                x,
                (#[trigger] made[k])@,
            ) by {
                lemma_no_value_meets(
                    w.env,
                    w.module.tokenizers,
                    Case::Exact,
                    x,
                    seq![Value::Str(made[k]@)],
                );
            }
        },
    }
}

} // verus!

/// Some texts as Java compares them "of every letter".
#[verus_spec(r =>
    ensures
        r@.len() == texts@.len(),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == java_case(texts@[i]@),
)]
fn each_in_java_case(texts: &[String]) -> Vec<String> {
    let mut made: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            made@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] made@[j])@ == java_case(texts@[j]@),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        let upper = cased(characters(&texts[i]).as_slice(), false, true);
        let lower = cased(upper.as_slice(), false, false);
        made.push(spelt(lower.as_slice()));
        i += 1;
    }
    made
}

/// Some characters as a text.
#[verus_spec(r => ensures r@ == of@)]
fn spelt(of: &[char]) -> String {
    let mut text = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            text@ == of@.take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        text.push(of[i]);
        proof! { assert(of@.take(i + 1) =~= of@.take(i as int).push(of@[i as int])); }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    text
}

/// Whether a value is one of some texts, "of every letter": as Java's `equalsIgnoreCase` has
/// it, to which `I`, `i`, `İ` and `ı` are one letter. Unicode's case folding, which a node may
/// name, tells `İ` and `ı` from the others.
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), one_is(q, true, v, texts@)]
            worth(w, *of, at, v) ==> true_when(
                w,
                r,
                at,
                one_is(q, true, v, texts@),
            ),
)]
fn among_folded(of: &Term, texts: &[String]) -> Predicate {
    let same = of.again();
    proof_decl! { let ghost copy = same; }
    let upper = in_simple_upper_case(same);
    proof_decl! { let ghost raised = upper; }
    let lower = in_simple_lower_case(upper);
    proof_decl! { let ghost lowered = lower; }
    let made = each_in_java_case(texts);
    let r = among_texts(lower, None, made.as_slice());
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), one_is(q, true, v, texts@)]
            worth(w, *of, at, v) implies true_when(
                w,
                r,
                at,
                one_is(q, true, v, texts@),
            ) by {
            assert(worth(w, copy, at, v));
            assert(worth(w, raised, at, per_text(v, |s: Text| Value::Str(unicode_upper(s, false)))));
            assert(worth(w, lowered, at, in_java_case(v)));
            lemma_folded(w, q, v, texts@, made@);
        }
    }
    r
}

/// Whether a value is one of some texts: as they are written, or "of every letter".
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), one_is(q, folded, v, texts@)]
            q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) ==> true_when(
                w,
                r,
                at,
                one_is(q, folded, v, texts@),
            ),
)]
fn one_of_texts(of: &Term, folded: bool, texts: &[String]) -> Predicate {
    if folded {
        return among_folded(of, texts);
    }
    let same = of.again();
    proof_decl! { let ghost copy = same; }
    let r = among_texts(same, None, texts);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), one_is(q, folded, v, texts@)]
            q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) implies true_when(
                w,
                r,
                at,
                one_is(q, folded, v, texts@),
            ) by {
            assert(worth(w, copy, at, v));
            lemma_unfolded(w, q, v, texts@);
        }
    }
    r
}

/// Whether a value is a text that one of some patterns with a wildcard has.
// unproved(vendor): that RE2 reads what `expression` writes as the pattern (`expresses`), as
// at `expression`: `Regex` of these is the pattern of each. Measured cases hold it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> true_when(
                w,
                r,
                at,
                exists|k: int|
                    0 <= k < wild@.len() && is_in_lines(v, (#[trigger] wild@[k])@, if ascii { Case::Ascii } else { Case::Exact }),
            ),
)]
fn in_lines(of: &Term, ascii: bool, wild: &[String]) -> Predicate {
    let case = if ascii { Case::Ascii } else { Case::Exact };
    let op = Op::Regex(Choice::of(case), Dialect::Re2, "", Span::Whole);
    let made = wild
        .iter()
        .map(|text| Term::text(&crate::eql::value::expression(text)))
        .collect();
    test(of.again(), op, made)
}

verus! {

/// The definition's test of one text and one expression of Java.
proof fn lemma_java_text(e: Env, own: Map<Text, Text>, case: Case, s: Text, pattern: Text)
    requires
        case is Exact || case is Ascii,
    ensures
        (on_texts(e, own, java_op(), case, s, pattern) is True) == (java_has(
            pattern,
            case is Ascii,
            s,
        ) == Some(true)),
{
    reveal(on_texts);
}

/// What the definition's test of one value and one expression of Java is.
proof fn lemma_one_java(e: Env, own: Map<Text, Text>, case: Case, a: Value, pattern: Text)
    requires
        case is Exact || case is Ascii,
    ensures
        (compare(e, own, plain(java_op(), case), a, Value::Str(pattern)) is True) == (one(
            a,
        ) matches Value::Str(s) && java_has(pattern, case is Ascii, s) == Some(true)),
{
    hide(java_has);
    if let Value::Str(s) = one(a) {
        lemma_java_text(e, own, case, s, pattern);
        assert(compare(e, own, plain(java_op(), case), a, Value::Str(pattern)) == on_texts(
            e,
            own,
            java_op(),
            case,
            s,
            pattern,
        ));
    }
}

/// The operator of an expression of Java.
spec fn java_op() -> means::Op {
    means::Op::Regex(
        means::Choice::Set(Dialect::Java),
        Seq::empty(),
        means::Choice::Set(Span::Whole),
    )
}

/// The definition's test of some expressions is that one has the value.
proof fn lemma_javas(e: Env, own: Map<Text, Text>, case: Case, v: Value, texts: Seq<String>)
    requires
        case is Exact || case is Ascii,
    ensures
        one_meets(e, own, java_op(), case, v, texts.map_values(|t: String| Value::Str(t@)))
            == exists|k: int|
            0 <= k < texts.len() && has_in_java(v, (#[trigger] texts[k])@, case is Ascii),
{
    let values = texts.map_values(|t: String| Value::Str(t@));
    let all = listed(one(v));
    if one_meets(e, own, java_op(), case, v, values) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < values.len() && #[trigger] compare(
                e,
                own,
                plain(java_op(), case),
                all[i],
                values[k],
            ) is True;
        lemma_one_java(e, own, case, all[i], texts[k]@);
        assert(has_in_java(v, texts[k]@, case is Ascii));
    }
    if exists|k: int|
        0 <= k < texts.len() && has_in_java(v, (#[trigger] texts[k])@, case is Ascii) {
        let k = choose|k: int|
            0 <= k < texts.len() && has_in_java(v, (#[trigger] texts[k])@, case is Ascii);
        let i = choose|i: int|
            0 <= i < all.len() && (one(#[trigger] all[i]) matches Value::Str(s) && java_has(
                texts[k]@,
                case is Ascii,
                s,
            ) == Some(true));
        lemma_one_java(e, own, case, all[i], texts[k]@);
        assert(compare(e, own, plain(java_op(), case), all[i], values[k]) is True);
    }
}

} // verus!

/// Whether Java finds one of some expressions to have a value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> true_when(
                w,
                r,
                at,
                exists|k: int| 0 <= k < texts@.len() && has_in_java(v, (#[trigger] texts@[k])@, ascii),
            ),
)]
fn in_javas(of: &Term, ascii: bool, texts: &[String]) -> Predicate {
    let case = if ascii { Case::Ascii } else { Case::Exact };
    let op = Op::Regex(Choice::of(case), Dialect::Java, "", Span::Whole);
    let same = of.again();
    let values = text_terms(texts);
    proof_decl! { let ghost (made, copy) = (values@, same); }
    let r = test(same, op, values);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        let said = texts@.map_values(|t: String| Value::Str(t@));
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) implies true_when(
                w,
                r,
                at,
                exists|k: int| 0 <= k < texts@.len() && has_in_java(v, (#[trigger] texts@[k])@, ascii),
            ) by {
            assert(worth(w, copy, at, v));
            let holds = exists|k: int| 0 <= k < texts@.len() && has_in_java(v, (#[trigger] texts@[k])@, ascii);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
                case.lemma_reads();
                lemma_regex_op(case, op, p->Test_0);
                assert forall|i: int| 0 <= i < made.len() implies worth(w, #[trigger] made[i], at, said[i]) && !(said[i] is List) by {
                    assert(worth(w, made[i], at, Value::Str(texts@[i]@)));
                }
                lemma_tests_tell(w, p, copy, op, made, at, v, said);
                lemma_javas(w.env, w.module.tokenizers, case, v, texts@);
            }
        }
    }
    r
}

verus! {

/// What a script finds among the texts of a list.
spec fn texts_found(q: Asked, how: How, v: Value, texts: Seq<Text>, constant: bool) -> bool {
    if how is Regex || how is RegexFold {
        script_regex(q, how is RegexFold, v, texts, constant)
    } else {
        exists|k: int| 0 <= k < texts.len() && text_found(q, how, v, #[trigger] texts[k], constant)
    }
}

/// The same of one text.
spec fn text_found(q: Asked, how: How, v: Value, t: Text, constant: bool) -> bool {
    if how is InFold {
        is_text(q, true, v, t)
    } else {
        script_like(q, how, v, t, constant)
    }
}

/// A literal is found where it is a text that is.
proof fn lemma_one_found(q: Asked, how: How, v: Value, of: Written, constant: bool)
    requires
        !(how is In),
        of is Text || of is Null,
    ensures
        script_one(q, how, v, of, constant) == (of matches Written::Text(t) && text_found(
            q,
            how,
            v,
            t,
            constant,
        )),
{
    hide(is_text);
}

/// The same of some literals, of an operator that asks of each.
proof fn lemma_each_found(
    q: Asked,
    how: How,
    v: Value,
    among: Seq<Written>,
    texts: Seq<Text>,
    constant: bool,
)
    requires
        !(how is In) && !(how is Regex) && !(how is RegexFold),
        texts_of(among, texts),
    ensures
        script_finds(q, how, v, among, constant) == texts_found(q, how, v, texts, constant),
{
    let is = |t: Text| text_found(q, how, v, t, constant);
    lemma_among_texts(among, texts, is);
    if script_finds(q, how, v, among, constant) {
        let i = choose|i: int|
            0 <= i < among.len() && script_one(q, how, v, #[trigger] among[i], constant);
        lemma_one_found(q, how, v, among[i], constant);
        assert(among[i] is Text && is(among[i]->Text_0));
        let k = choose|k: int| 0 <= k < texts.len() && is(#[trigger] texts[k]);
        assert(text_found(q, how, v, texts[k], constant));
    }
    if texts_found(q, how, v, texts, constant) {
        let k = choose|k: int|
            0 <= k < texts.len() && text_found(q, how, v, #[trigger] texts[k], constant);
        assert(is(texts[k]));
        let i = choose|i: int|
            0 <= i < among.len() && (#[trigger] among[i]) is Text && is(among[i]->Text_0);
        lemma_one_found(q, how, v, among[i], constant);
    }
}

/// A `null` among them finds nothing.
proof fn lemma_texts_found(
    q: Asked,
    how: How,
    v: Value,
    among: Seq<Written>,
    texts: Seq<Text>,
    constant: bool,
)
    requires
        !(how is In),
        texts_of(among, texts),
    ensures
        script_finds(q, how, v, among, constant) == texts_found(q, how, v, texts, constant),
{
    hide(script_regex);
    if !(how is Regex || how is RegexFold) {
        lemma_each_found(q, how, v, among, texts, constant);
    }
}

/// No value is a text, whatever is asked.
proof fn lemma_no_text(q: Asked, how: How, v: Value, t: Text, constant: bool)
    requires
        !there(v),
    ensures
        !text_found(q, how, v, t, constant),
{
    lemma_not_there(v);
    lemma_no_value_meets(q.env, q.own, Case::Exact, v, seq![Value::Str(t)]);
}

proof fn lemma_not_there(v: Value)
    requires
        !there(v),
    ensures
        v is Missing || v == Value::List(Seq::empty()),
        as_text(v) is None,
        forall|k: int|
            0 <= k < listed(one(v)).len() ==> one(#[trigger] listed(one(v))[k]) is Missing,
{
    if v is List {
        assert(v->List_0 =~= Seq::empty());
    }
}

/// A `*` alone finds each value, and nothing else is found that it does not.
proof fn lemma_every_text(q: Asked, how: How, v: Value, texts: Seq<Text>, constant: bool)
    requires
        how is Is || how is Like || how is LikeFold,
        exists|k: int| 0 <= k < texts.len() && all_stars(#[trigger] texts[k]),
    ensures
        texts_found(q, how, v, texts, constant) == there(v),
{
    let k = choose|k: int| 0 <= k < texts.len() && all_stars(#[trigger] texts[k]);
    assert(texts[k][0] == '*');
    assert(texts[k].contains('*'));
    assert(text_found(q, how, v, texts[k], constant) == there(v));
    if !there(v) {
        assert forall|j: int| 0 <= j < texts.len() implies !text_found(
            q,
            how,
            v,
            #[trigger] texts[j],
            constant,
        ) by {
            lemma_no_text(q, how, v, texts[j], constant);
        }
    }
}

/// The patterns without a wildcard are compared, and the others have the value or not.
proof fn lemma_patterns_part(q: Asked, how: How, v: Value, texts: Seq<String>, constant: bool)
    requires
        how is Is || how is Like || how is LikeFold,
        forall|k: int| 0 <= k < texts.len() ==> !all_stars((#[trigger] texts[k])@),
    ensures
        texts_found(q, how, v, text_views(texts), constant) == ({
            let plain = texts.filter(plain_one());
            let wild = texts.filter(wild_one());
            let case = if !(how is Like) && !constant {
                Case::Ascii
            } else {
                Case::Exact
            };
            ||| one_is(q, !(how is Like), v, plain)
            ||| exists|k: int| 0 <= k < wild.len() && is_in_lines(v, (#[trigger] wild[k])@, case)
        }),
{
    let case = if !(how is Like) && !constant {
        Case::Ascii
    } else {
        Case::Exact
    };
    let views = text_views(texts);
    let same = |t: String| is_text(q, !(how is Like), v, t@);
    let has = |t: String| is_in_lines(v, t@, case);
    lemma_filtered(texts, plain_one(), same);
    lemma_filtered(texts, wild_one(), has);
    let plain = texts.filter(plain_one());
    let wild = texts.filter(wild_one());
    assert((exists|k: int| 0 <= k < plain.len() && same(#[trigger] plain[k])) == (exists|k: int|
        0 <= k < plain.len() && is_text(q, !(how is Like), v, (#[trigger] plain[k])@))) by {
        if exists|k: int|
            0 <= k < plain.len() && is_text(q, !(how is Like), v, (#[trigger] plain[k])@) {
            let k = choose|k: int|
                0 <= k < plain.len() && is_text(q, !(how is Like), v, (#[trigger] plain[k])@);
            assert(same(plain[k]));
        }
    }
    assert((exists|k: int| 0 <= k < wild.len() && has(#[trigger] wild[k])) == (exists|k: int|
        0 <= k < wild.len() && is_in_lines(v, (#[trigger] wild[k])@, case))) by {
        if exists|k: int| 0 <= k < wild.len() && is_in_lines(v, (#[trigger] wild[k])@, case) {
            let k = choose|k: int|
                0 <= k < wild.len() && is_in_lines(v, (#[trigger] wild[k])@, case);
            assert(has(wild[k]));
        }
    }
    assert forall|k: int| 0 <= k < texts.len() implies text_found(
        q,
        how,
        v,
        #[trigger] views[k],
        constant,
    ) == (if plain_one()(texts[k]) {
        same(texts[k])
    } else {
        has(texts[k])
    }) by {
        assert(!all_stars(texts[k]@));
    }
    if texts_found(q, how, v, views, constant) {
        let k = choose|k: int|
            0 <= k < views.len() && text_found(q, how, v, #[trigger] views[k], constant);
        if plain_one()(texts[k]) {
            assert(same(texts[k]));
        } else {
            assert(wild_one()(texts[k]) && has(texts[k]));
        }
    }
    if exists|i: int| 0 <= i < texts.len() && plain_one()(#[trigger] texts[i]) && same(texts[i]) {
        let i = choose|i: int|
            0 <= i < texts.len() && plain_one()(#[trigger] texts[i]) && same(texts[i]);
        assert(text_found(q, how, v, views[i], constant));
    }
    if exists|i: int| 0 <= i < texts.len() && wild_one()(#[trigger] texts[i]) && has(texts[i]) {
        let i = choose|i: int|
            0 <= i < texts.len() && wild_one()(#[trigger] texts[i]) && has(texts[i]);
        assert(text_found(q, how, v, views[i], constant));
    }
}

/// What tells of a list of texts, wherever a term has a value.
spec fn tells_texts(r: Predicate, of: Term, how: How, texts: Seq<Text>, constant: bool) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger worth(w, of, at, v), texts_found(q, how, v, texts, constant)]
        q.env == w.env && q.own == w.module.tokenizers && worth(w, of, at, v) ==> true_when(
            w,
            r,
            at,
            texts_found(q, how, v, texts, constant),
        )
}

} // verus!

/// Whether a value is among the texts and patterns of `:`, `like` and `like~`, none a `*` alone.
#[verus_spec(r =>
    requires
        how is Is || how is Like || how is LikeFold,
        forall|k: int| 0 <= k < texts@.len() ==> !all_stars((#[trigger] texts@[k])@),
    ensures
        tells_texts(r, *of, how, text_views(texts@), constant),
)]
fn like_one(of: &Term, how: How, constant: bool, texts: &[String]) -> Predicate {
    let folded = !matches!(how, How::Like);
    let (wild, plain) = by_wildcard(texts);
    let mut found: Vec<Predicate> = Vec::new();
    if !plain.is_empty() {
        found.push(one_of_texts(of, folded, plain.as_slice()));
    }
    proof_decl! { let ghost first = found@; }
    // A wildcard beside a constant minds the letter case, whatever the operator.
    let ascii = folded && !constant;
    if !wild.is_empty() {
        found.push(in_lines(of, ascii, wild.as_slice()));
    }
    proof_decl! { let ghost all = found@; }
    let r = any_of(found);
    proof! {
        let views = text_views(texts@);
        let case = if ascii { Case::Ascii } else { Case::Exact };
        assert forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), texts_found(q, how, v, views, constant)]
            q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                implies true_when(w, r, at, texts_found(q, how, v, views, constant)) by {
            let a = one_is(q, folded, v, plain@);
            let b = exists|k: int| 0 <= k < wild@.len() && is_in_lines(v, (#[trigger] wild@[k])@, case);
            lemma_patterns_part(q, how, v, texts@, constant);
            let hold = (if plain@.len() > 0 { seq![a] } else { Seq::<bool>::empty() })
                + (if wild@.len() > 0 { seq![b] } else { Seq::<bool>::empty() });
            assert forall|i: int| 0 <= i < all.len() implies true_when(w, #[trigger] all[i], at, hold[i]) by {
                if plain@.len() > 0 && i == 0 {
                    assert(all[0] == first[0]);
                }
            }
            assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b)) by {
                if a { assert(hold[0]); }
                if b { assert(hold[hold.len() - 1]); }
            }
            super::lemma_one_of_holds(w, r, all, at, hold, a, b);
        }
    }
    r
}

verus! {

/// One expression that is one text finds it.
proof fn lemma_regex_alone(
    q: Asked,
    how: How,
    v: Value,
    texts: Seq<String>,
    kept: Seq<String>,
    constant: bool,
)
    requires
        how is Regex || how is RegexFold,
        texts.len() == 1,
        kept.len() == 1,
        !every_expression(text_views(texts)),
        one_text_in(union_of(text_views(texts))) == Some(kept[0]@),
    ensures
        texts_found(q, how, v, text_views(texts), constant) == one_is(q, how is RegexFold, v, kept),
{
    let said = kept[0]@;
    assert(one_is(q, how is RegexFold, v, kept) == is_text(q, how is RegexFold, v, said));
}

/// Java reads the others.
proof fn lemma_regex_java(q: Asked, how: How, v: Value, texts: Seq<String>, constant: bool)
    requires
        how is Regex || how is RegexFold,
        !every_expression(text_views(texts)),
        !empty_beside(text_views(texts)),
        texts.len() > 0 ==> one_text_in(union_of(text_views(texts))) is None,
        forall|i: int| 0 <= i < texts.len() ==> !java_differs((#[trigger] texts[i])@),
    ensures
        texts_found(q, how, v, text_views(texts), constant) == exists|k: int|
            0 <= k < texts.len() && has_in_java(
                v,
                (#[trigger] texts[k])@,
                how is RegexFold && !constant,
            ),
{
    let views = text_views(texts);
    let ascii = how is RegexFold && !constant;
    assert(views.len() == texts.len());
    assert(forall|i: int| 0 <= i < views.len() ==> #[trigger] views[i] == texts[i]@);
    if exists|k: int| 0 <= k < views.len() && has_in_java(v, #[trigger] views[k], ascii) {
        let k = choose|k: int| 0 <= k < views.len() && has_in_java(v, #[trigger] views[k], ascii);
        assert(has_in_java(v, texts[k]@, ascii));
    }
    if exists|k: int| 0 <= k < texts.len() && has_in_java(v, (#[trigger] texts[k])@, ascii) {
        let k = choose|k: int|
            0 <= k < texts.len() && has_in_java(v, (#[trigger] texts[k])@, ascii);
        assert(has_in_java(v, views[k], ascii));
    }
}

} // verus!

/// Whether each expression is one that Java reads as Lucene does.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < texts@.len() ==> !java_differs((#[trigger] texts@[i])@),
)]
fn each_in_java(texts: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|j: int| 0 <= j < i ==> !java_differs((#[trigger] texts@[j])@),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if !in_java(&texts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the module's reader reads each of some expressions of Java.
#[verus_spec(r => ensures r == !not_read_by_java(fold, text_views(texts@)))]
fn each_read_by_java(fold: bool, texts: &[String]) -> bool {
    let case = if fold { Case::Ascii } else { Case::Exact };
    proof_decl! { let ghost views = text_views(texts@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            views == text_views(texts@),
            case == if fold { Case::Ascii } else { Case::Exact },
            forall|j: int| 0 <= j < i ==> mir_reads(Dialect::Java, #[trigger] views[j], ""@, case, Asks::Whole),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        proof! {
            assert(views[i as int] == texts@[i as int]@);
        }
        if !ask_mir(Dialect::Java, &texts[i], "", case, Asks::Whole) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a value has one of the expressions of `regex` and `regex~`, which are not of every
/// text. `None` where no node says it.
#[verus_spec(r =>
    requires
        how is Regex || how is RegexFold,
        !every_expression(text_views(texts@)),
    ensures
        match r {
            None => unsaid_regex(how is RegexFold, false, text_views(texts@)),
            Some(p) => !unsaid_regex(how is RegexFold, false, text_views(texts@)) && tells_texts(
                p,
                *of,
                how,
                text_views(texts@),
                constant,
            ),
        },
)]
fn regex_one(of: &Term, how: How, constant: bool, texts: &[String]) -> Option<Predicate> {
    proof! {
        let views = text_views(texts@);
        assert(forall|i: int| 0 <= i < views.len() ==> #[trigger] views[i] == texts@[i]@);
        assert(texts@.len() == views.len());
    }
    let folded = matches!(how, How::RegexFold);
    // An empty pattern among others is read in its own way.
    if texts.len() > 1 && !super::all_filled(texts) {
        proof! {
            let k = choose|k: int| 0 <= k < texts@.len() && !((#[trigger] texts@[k])@.len() > 0);
            assert(text_views(texts@)[k].len() == 0);
        }
        return None;
    }
    proof! {
        assert(!empty_beside(text_views(texts@))) by {
            if empty_beside(text_views(texts@)) {
                let k = choose|k: int| 0 <= k < text_views(texts@).len() && (#[trigger] text_views(texts@)[k]).len() == 0;
                assert(texts@[k]@.len() == 0);
            }
        }
    }
    let alone = if texts.is_empty() {
        None
    } else {
        one_text(&union(texts))
    };
    if let Some(text) = alone {
        // Elasticsearch reads a list as one expression, and asks for the text where
        // that alone matches.
        if texts.len() > 1 {
            return None;
        }
        let only = vec![text];
        proof_decl! { let ghost (kept, said) = (only@, text@); }
        let r = one_of_texts(of, folded, only.as_slice());
        proof! {
            let views = text_views(texts@);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v), texts_found(q, how, v, views, constant)]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                    implies true_when(w, r, at, texts_found(q, how, v, views, constant)) by {
                lemma_regex_alone(q, how, v, texts@, kept, constant);
            }
        }
        return Some(r);
    }
    if !each_in_java(texts) {
        proof! {
            let k = choose|k: int| 0 <= k < texts@.len() && java_differs((#[trigger] texts@[k])@);
            assert(java_differs(text_views(texts@)[k]));
        }
        return None;
    }
    // Elasticsearch has Lucene read them first, and Java then.
    if !super::each_read(folded, super::each_collapsed(texts).as_slice())
        || !each_read_by_java(folded, texts)
    {
        return None;
    }
    let ascii = folded && !constant;
    let r = in_javas(of, ascii, texts);
    proof! {
        let views = text_views(texts@);
        assert forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), texts_found(q, how, v, views, constant)]
            q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                implies true_when(w, r, at, texts_found(q, how, v, views, constant)) by {
            lemma_regex_java(q, how, v, texts@, constant);
        }
    }
    Some(r)
}

/// Whether a value is among the texts of a list. `None` where no node says it.
#[verus_spec(r =>
    requires
        !(how is In),
        every == if how is Regex || how is RegexFold {
            every_expression(text_views(texts@))
        } else {
            !(how is InFold) && exists|i: int| 0 <= i < texts@.len() && all_stars((#[trigger] texts@[i])@)
        },
    ensures
        match r {
            None => (how is Regex || how is RegexFold) && !every_expression(text_views(texts@)) && unsaid_regex(
                how is RegexFold,
                false,
                text_views(texts@),
            ),
            Some(p) => !((how is Regex || how is RegexFold) && !every_expression(text_views(texts@)) && unsaid_regex(
                how is RegexFold,
                false,
                text_views(texts@),
            )) && tells_texts(p, *of, how, text_views(texts@), constant),
        },
)]
fn text_one(
    of: &Term,
    how: How,
    constant: bool,
    texts: &[String],
    every: bool,
) -> Option<Predicate> {
    if every {
        // It has a value, whichever.
        let same = of.again();
        proof_decl! { let ghost copy = same; }
        let r = Predicate::present(same);
        proof! {
            let views = text_views(texts@);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v), texts_found(q, how, v, views, constant)]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                    implies true_when(w, r, at, texts_found(q, how, v, views, constant)) by {
                assert(worth(w, copy, at, v));
                lemma_there_present(w, r, copy, at, v);
                if !(how is Regex || how is RegexFold) {
                    let k = choose|k: int| 0 <= k < texts@.len() && all_stars((#[trigger] texts@[k])@);
                    assert(all_stars(views[k]));
                    lemma_every_text(q, how, v, views, constant);
                }
            }
        }
        return Some(r);
    }
    match how {
        How::Regex | How::RegexFold => regex_one(of, how, constant, texts),
        How::Is | How::Like | How::LikeFold => Some(like_one(of, how, constant, texts)),
        How::In | How::InFold => {
            let r = one_of_texts(of, true, texts);
            proof! {
                let views = text_views(texts@);
                assert forall|q: Asked, w: World, at: Scope, v: Value|
                    #![trigger worth(w, *of, at, v), texts_found(q, how, v, views, constant)]
                    q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                        implies true_when(w, r, at, texts_found(q, how, v, views, constant)) by {
                    if texts_found(q, how, v, views, constant) {
                        let k = choose|k: int| 0 <= k < views.len() && text_found(q, how, v, #[trigger] views[k], constant);
                        assert(is_text(q, true, v, texts@[k]@));
                    }
                    if one_is(q, true, v, texts@) {
                        let k = choose|k: int| 0 <= k < texts@.len() && is_text(q, true, v, (#[trigger] texts@[k])@);
                        assert(text_found(q, how, v, views[k], constant));
                    }
                }
            }
            Some(r)
        }
    }
}

// Numbers --------------------------------------------------------------------
/// The literals that are not `null`, each as a list reads it beside a kind of number.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> is_sound(#[trigger] all@[i]),
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_sound(#[trigger] r@[i]),
        meant(r@) == rounded_all(kind.means(), meant(all@)).filter(not_null()),
)]
fn each_converted(all: &[Literal], kind: Kind) -> Vec<Literal> {
    let mut read: Vec<Literal> = Vec::new();
    proof_decl! { let ghost own = rounded_all(kind.means(), meant(all@)); }
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(own.take(0).filter(not_null()) =~= Seq::<Written>::empty());
        assert(meant(read@) =~= Seq::<Written>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            own == rounded_all(kind.means(), meant(all@)),
            forall|j: int| 0 <= j < all@.len() ==> is_sound(#[trigger] all@[j]),
            forall|j: int| 0 <= j < read@.len() ==> is_sound(#[trigger] read@[j]),
            meant(read@) == own.take(i as int).filter(not_null()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = read@; }
        proof! {
            reveal(Seq::filter);
            assert(own.take(i + 1).drop_last() =~= own.take(i as int));
            assert(own.take(i + 1).last() == rounded_to(kind.means(), all@[i as int].means()));
        }
        if !matches!(all[i], Literal::Null) {
            read.push(converted(kind, copied(&all[i])));
            proof! {
                assert(meant(read@) =~= meant(before).push(rounded_to(kind.means(), all@[i as int].means())));
            }
        }
        i += 1;
    }
    proof! { assert(own.take(all@.len() as int) =~= own); }
    read
}

/// Whether a mapping that nobody gave says what some literal of a list is: a fraction, -0.0, or
/// a number that a `float` may not hold.
#[verus_spec(r => ensures r == exists|i: int| 0 <= i < all@.len() && is_open((#[trigger] all@[i]).means()))]
fn any_open(all: &[Literal]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> !is_open((#[trigger] all@[j]).means()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if is_fraction(&all[i]) || is_minus_zero(&all[i]) || is_past_floats(&all[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some number of a list is none of 32 bits.
#[verus_spec(r => ensures r == exists|i: int| 0 <= i < all@.len() && conditions::past_int((#[trigger] all@[i]).means()))]
fn any_past_int(all: &[Literal]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> !conditions::past_int((#[trigger] all@[j]).means()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if is_past_int(&all[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some number of a list is so large that no node says it.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < all@.len() && conditions::past_doubles(itself((#[trigger] all@[i]).means())),
)]
fn any_large(all: &[Literal]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> !conditions::past_doubles(itself((#[trigger] all@[j]).means())),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if is_large(&all[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// The literals but both zeros.
#[verus_spec(r =>
    ensures
        meant(r@) == meant(all@).filter(not_zero()),
)]
fn without_zeros(all: &[Literal]) -> Vec<Literal> {
    let mut kept: Vec<Literal> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(meant(all@).take(0).filter(not_zero()) =~= Seq::<Written>::empty());
        assert(meant(kept@) =~= Seq::<Written>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            meant(kept@) == meant(all@).take(i as int).filter(not_zero()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = kept@; }
        proof! {
            reveal(Seq::filter);
            assert(meant(all@).take(i + 1).drop_last() =~= meant(all@).take(i as int));
            assert(meant(all@).take(i + 1).last() == all@[i as int].means());
        }
        if !all[i].is_zero() {
            kept.push(copied(&all[i]));
            proof! { assert(meant(kept@) =~= meant(before).push(all@[i as int].means())); }
        }
        i += 1;
    }
    proof! { assert(meant(all@).take(all@.len() as int) =~= meant(all@)); }
    kept
}

verus! {

spec fn not_zero() -> spec_fn(Written) -> bool {
    |w: Written| !is_nought(w)
}

/// Whether a value is 0, with either sign.
spec fn is_zero_in(w: World, x: Value) -> bool {
    meets(w, x, seq![Value::Int(0)])
}

/// What the module asks of a value for one literal of `in`: `under` is the sign it carries.
spec fn asks_one(w: World, x: Value, of: Written, under: Option<bool>) -> bool {
    if is_nought(of) {
        is_zero_in(w, x) && match under {
            Some(below) => below == written_below(of),
            None => !written_below(of),
        }
    } else {
        meets(w, x, seq![itself(of)])
    }
}

/// Whether a literal is minus zero.
spec fn written_below(of: Written) -> bool {
    conditions::written_minus(of)
}

/// Both zeros are one number to the module.
proof fn lemma_zero_is(q: Asked, w: World, x: Value, v: Value)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        is_zero_value(v),
    ensures
        meets(w, x, seq![v]) == is_zero_in(w, x),
{
    reveal(meets);
    lemma_compared(q, means::Op::Eq, x, v);
    lemma_compared(q, means::Op::Eq, x, Value::Int(0));
    assert(scaled(0u64) == 0 && scaled(0x8000_0000_0000_0000u64) == 0) by (compute);
    assert(0 * two_to(1074) == 0) by (nonlinear_arith);
}

/// One literal that a script's value is compared with exactly is as the module asks.
proof fn lemma_one_number(
    q: Asked,
    w: World,
    x: Value,
    minus: bool,
    under: Option<bool>,
    of: Literal,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        !(of.means() is Null),
        !conditions::past_doubles(itself(of.means())),
        under matches Some(below) ==> below == minus,
        under is None && is_nought(of.means()) ==> !minus,
    ensures
        conditions::meets(q, with_zero(x, minus), Sign::Eq, itself(of.means())) == asks_one(
            w,
            x,
            of.means(),
            under,
        ),
{
    let v = itself(of.means());
    let zeros = if is_nought(of.means()) {
        under
    } else {
        None
    };
    assert(is_zero_value(v) == is_nought(of.means()));
    lemma_meets_asked(q, x, minus, zeros, Sign::Eq, v);
    reveal(meets);
    if is_nought(of.means()) {
        lemma_zero_is(q, w, x, one_zero(v));
    }
}

/// Whether one of some literals is asked so.
spec fn asks_some(w: World, x: Value, read: Seq<Literal>, under: Option<bool>) -> bool {
    exists|k: int| 0 <= k < read.len() && asks_one(w, x, (#[trigger] read[k]).means(), under)
}

/// Whether what a script computes is equal to a literal.
spec fn is_met(q: Asked, y: Value, of: Written) -> bool {
    conditions::meets(q, y, Sign::Eq, itself(of))
}

proof fn lemma_one_in(q: Asked, y: Value, of: Written, constant: bool)
    ensures
        script_one(q, How::In, y, of, constant) == (not_null()(of) && is_met(q, y, of)),
{
}

/// `in` finds what is equal to a literal that is not `null`.
proof fn lemma_in_kept(q: Asked, y: Value, own: Seq<Written>, constant: bool)
    ensures
        script_finds(q, How::In, y, own, constant) == exists|k: int|
            0 <= k < own.filter(not_null()).len() && is_met(
                q,
                y,
                #[trigger] own.filter(not_null())[k],
            ),
{
    let is = |of: Written| is_met(q, y, of);
    let kept = own.filter(not_null());
    lemma_filtered(own, not_null(), is);
    if script_finds(q, How::In, y, own, constant) {
        let i = choose|i: int|
            0 <= i < own.len() && script_one(q, How::In, y, #[trigger] own[i], constant);
        lemma_one_in(q, y, own[i], constant);
        assert(not_null()(own[i]) && is(own[i]));
        let k = choose|k: int| 0 <= k < kept.len() && is(#[trigger] kept[k]);
        assert(is_met(q, y, kept[k]));
    }
    if exists|k: int| 0 <= k < kept.len() && is_met(q, y, #[trigger] kept[k]) {
        let k = choose|k: int| 0 <= k < kept.len() && is_met(q, y, #[trigger] kept[k]);
        assert(is(kept[k]));
        let i = choose|i: int| 0 <= i < own.len() && not_null()(#[trigger] own[i]) && is(own[i]);
        lemma_one_in(q, y, own[i], constant);
    }
}

/// `in` finds what is equal to one of the literals.
proof fn lemma_in_script(
    q: Asked,
    w: World,
    x: Value,
    minus: bool,
    under: Option<bool>,
    own: Seq<Written>,
    read: Seq<Literal>,
    constant: bool,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        meant(read) == own.filter(not_null()),
        forall|i: int|
            0 <= i < read.len() ==> !conditions::past_doubles(itself((#[trigger] read[i]).means())),
        under matches Some(below) ==> below == minus,
        under is None && (exists|i: int|
            0 <= i < read.len() && is_nought((#[trigger] read[i]).means())) ==> !minus,
    ensures
        lists(q, How::In, own, constant, x, minus) == asks_some(w, x, read, under),
{
    let y = with_zero(x, minus);
    let kept = own.filter(not_null());
    lemma_in_kept(q, y, own, constant);
    assert(kept.len() == read.len());
    assert forall|k: int| 0 <= k < read.len() implies is_met(q, y, #[trigger] kept[k]) == asks_one(
        w,
        x,
        read[k].means(),
        under,
    ) by {
        assert(meant(read)[k] == read[k].means());
        assert(not_null()(kept[k])) by {
            own.lemma_filter_pred(not_null(), k);
        }
        lemma_one_number(q, w, x, minus, under, read[k]);
    }
    if exists|k: int| 0 <= k < kept.len() && is_met(q, y, #[trigger] kept[k]) {
        let k = choose|k: int| 0 <= k < kept.len() && is_met(q, y, #[trigger] kept[k]);
        assert(asks_one(w, x, read[k].means(), under));
    }
    if asks_some(w, x, read, under) {
        let k = choose|k: int|
            0 <= k < read.len() && asks_one(w, x, (#[trigger] read[k]).means(), under);
        assert(is_met(q, y, kept[k]));
    }
}

/// What some literals find that are among others.
spec fn some_meet(w: World, x: Value, read: Seq<Literal>, keep: spec_fn(Written) -> bool) -> bool {
    exists|k: int|
        0 <= k < read.len() && keep((#[trigger] read[k]).means()) && meets(
            w,
            x,
            seq![itself(read[k].means())],
        )
}

/// The kept literals find that.
proof fn lemma_kept_meet(
    w: World,
    x: Value,
    read: Seq<Literal>,
    kept: Seq<Literal>,
    keep: spec_fn(Written) -> bool,
)
    requires
        meant(kept) == meant(read).filter(keep),
    ensures
        meets(w, x, meant_values(kept)) == some_meet(w, x, read, keep),
{
    let is = |of: Written| meets(w, x, seq![itself(of)]);
    let values = meant_values(kept);
    lemma_filtered(meant(read), keep, is);
    reveal(meets);
    lemma_meets_each(w, Case::Exact, x, values);
    assert forall|k: int| 0 <= k < kept.len() implies #[trigger] values[k] == itself(
        meant(kept)[k],
    ) by {}
    let all = meant(kept);
    assert(all.len() == kept.len());
    if meets(w, x, values) {
        let k = choose|k: int|
            0 <= k < values.len() && one_meets(
                w.env,
                w.module.tokenizers,
                means::Op::Eq,
                Case::Exact,
                x,
                seq![#[trigger] values[k]],
            );
        assert(is(all[k]));
        let j = choose|j: int|
            0 <= j < meant(read).len() && keep(#[trigger] meant(read)[j]) && is(meant(read)[j]);
        assert(meant(read)[j] == read[j].means());
        assert(keep(read[j].means()));
    }
    if some_meet(w, x, read, keep) {
        let j = choose|j: int|
            0 <= j < read.len() && keep((#[trigger] read[j]).means()) && meets(
                w,
                x,
                seq![itself(read[j].means())],
            );
        assert(meant(read)[j] == read[j].means());
        assert(keep(meant(read)[j]) && is(meant(read)[j]));
        let k = choose|k: int| 0 <= k < all.len() && is(#[trigger] all[k]);
        assert(values[k] == itself(all[k]));
        assert(one_meets(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            Case::Exact,
            x,
            seq![values[k]],
        ));
    }
}

/// A list with one of the two zeros asks for its sign, apart from the other literals.
proof fn lemma_zero_apart(q: Asked, w: World, x: Value, read: Seq<Literal>, below: bool)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        has_minus_nought(read) != has_nought(read),
    ensures
        asks_some(w, x, read, Some(below)) == (some_meet(w, x, read, not_zero()) || is_zero_in(w, x)
            && below == has_minus_nought(read)),
{
    reveal(has_minus_nought);
    reveal(has_nought);
    let k = choose|k: int|
        0 <= k < read.len() && (is_minus_nought(#[trigger] read[k]) || is_plain_nought(read[k]));
    assert(is_nought(read[k].means()));
    assert forall|i: int|
        0 <= i < read.len() && is_nought((#[trigger] read[i]).means()) implies written_below(
        read[i].means(),
    ) == has_minus_nought(read) by {
        assert(is_minus_nought(read[i]) || is_plain_nought(read[i]));
    }
    if is_zero_in(w, x) && below == has_minus_nought(read) {
        assert(asks_one(w, x, read[k].means(), Some(below)));
    }
    if some_meet(w, x, read, not_zero()) {
        let j = choose|j: int|
            0 <= j < read.len() && not_zero()((#[trigger] read[j]).means()) && meets(
                w,
                x,
                seq![itself(read[j].means())],
            );
        assert(asks_one(w, x, read[j].means(), Some(below)));
    }
    if asks_some(w, x, read, Some(below)) {
        let j = choose|j: int|
            0 <= j < read.len() && asks_one(w, x, (#[trigger] read[j]).means(), Some(below));
        if !is_nought(read[j].means()) {
            assert(not_zero()(read[j].means()));
        }
    }
}

/// Else no sign is asked for: minus zero is found with the other one, or by nothing.
proof fn lemma_zero_together(q: Asked, w: World, x: Value, read: Seq<Literal>, under: Option<bool>)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        under is Some ==> has_minus_nought(read) == has_nought(read),
    ensures
        asks_some(w, x, read, under) == some_meet(w, x, read, not_minus()),
{
    reveal(has_minus_nought);
    reveal(has_nought);
    assert forall|i: int|
        0 <= i < read.len() && is_nought((#[trigger] read[i]).means()) implies meets(
        w,
        x,
        seq![itself(read[i].means())],
    ) == is_zero_in(w, x) by {
        lemma_zero_is(q, w, x, itself(read[i].means()));
    }
    if asks_some(w, x, read, under) {
        let j = choose|j: int|
            0 <= j < read.len() && asks_one(w, x, (#[trigger] read[j]).means(), under);
        if written_below(read[j].means()) {
            assert(is_minus_nought(read[j]));
            assert(under is Some);
            let k = choose|k: int| 0 <= k < read.len() && is_plain_nought(#[trigger] read[k]);
            assert(not_minus()(read[k].means()));
        } else {
            assert(not_minus()(read[j].means()));
        }
    }
    if some_meet(w, x, read, not_minus()) {
        let j = choose|j: int|
            0 <= j < read.len() && not_minus()((#[trigger] read[j]).means()) && meets(
                w,
                x,
                seq![itself(read[j].means())],
            );
        if is_nought(read[j].means()) {
            assert(is_plain_nought(read[j]));
            if under == Some(true) {
                let k = choose|k: int| 0 <= k < read.len() && is_minus_nought(#[trigger] read[k]);
                assert(asks_one(w, x, read[k].means(), under));
            } else {
                assert(asks_one(w, x, read[j].means(), under));
            }
        } else {
            assert(asks_one(w, x, read[j].means(), under));
        }
    }
}

/// What tells of a list of `in`, given what is worked out and the sign it carries.
spec fn tells_numbers(r: Predicate, of: Term, zeros: Option<Term>, read: Seq<Literal>) -> bool {
    forall|q: Asked, w: World, at: Scope, x: Value, under: Option<bool>|
        #![trigger worth(w, of, at, x), carried_so(w, zeros, at, under), q.env]
        q.env == w.env && q.own == w.module.tokenizers && worth(w, of, at, x) && carried_so(
            w,
            zeros,
            at,
            under,
        ) ==> true_when(w, r, at, asks_some(w, x, read, under))
}

/// So it asks what the meaning does.
#[verifier::spinoff_prover]
proof fn lemma_asks_numbers(
    r: Predicate,
    of: Term,
    zeros: Option<Term>,
    own: Seq<Written>,
    read: Seq<Literal>,
    constant: bool,
    signs: bool,
)
    requires
        tells_numbers(r, of, zeros, read),
        meant(read) == own.filter(not_null()),
        forall|i: int|
            0 <= i < read.len() ==> !conditions::past_doubles(itself((#[trigger] read[i]).means())),
        signs == (exists|i: int| 0 <= i < read.len() && is_nought((#[trigger] read[i]).means())),
    ensures
        asks_list(r, of, zeros, How::In, own, constant, signs),
{
    hide(lists);
    hide(asks_some);
    hide(conditions::past_doubles);
    assert forall|q: Asked, w: World, here: Scope, x: Value, minus: bool|
        #![trigger worth(w, of, here, x), lists(q, How::In, own, constant, x, minus)]
        q.env == w.env && q.own == w.module.tokenizers && worth(w, of, here, x) && carried_so(
            w,
            zeros,
            here,
            if zeros is Some {
                Some(minus)
            } else {
                None
            },
        ) && (zeros is None && signs ==> !minus) implies true_when(
        w,
        r,
        here,
        lists(q, How::In, own, constant, x, minus),
    ) by {
        let under = if zeros is Some {
            Some(minus)
        } else {
            None
        };
        lemma_in_script(q, w, x, minus, under, own, read, constant);
        assert(carried_so(w, zeros, here, under));
    }
}

} // verus!

/// Whether some literal is 0, so that the sign of what a script computes matters.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < all@.len() && is_nought((#[trigger] all@[i]).means()),
)]
fn some_zero(all: &[Literal]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> !is_nought((#[trigger] all@[j]).means()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].is_zero() {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a value is 0 with the sign of a list's zero.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, *of, at, v), sign_value(below)]
            worth(w, *of, at, v) && worth(w, sign, at, sign_value(below)) ==> true_when(
                w,
                r,
                at,
                is_zero_in(w, v) && below == minus,
            ),
)]
fn that_zero(of: &Term, sign: Term, minus: bool) -> Predicate {
    proof_decl! { let ghost carried = sign; }
    let same = of.again();
    let nought = vec![whole(0)];
    proof_decl! { let ghost (tested, given) = (same, nought@); }
    let zero = test(same, Op::Eq(None), nought);
    let signed = signed(sign, minus);
    let both = vec![zero, signed];
    proof_decl! { let ghost (is_zero, is_signed, parts) = (zero, signed, both@); }
    let r = Predicate::all(both);
    proof! {
        assert forall|w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, *of, at, v), sign_value(below)]
            worth(w, *of, at, v) && worth(w, carried, at, sign_value(below)) implies true_when(
                w,
                r,
                at,
                is_zero_in(w, v) && below == minus,
            ) by {
            reveal(meets);
            assert(worth(w, tested, at, v));
            let nil = is_zero_in(w, v);
            assert(true_when(w, is_zero, at, nil)) by {
                assert forall|p: means::Predicate| #[trigger] says(is_zero.formal(), p) implies
                    tells(w, p, at, nil) by {
                    assert(worth(w, given[0], at, Value::Int(0)));
                    lemma_tests_tell(w, p, tested, Op::Eq(None), given, at, v, seq![Value::Int(0)]);
                }
            }
            lemma_pair(w, r, parts, at, nil, below == minus);
        }
    }
    r
}

verus! {

// The answer -----------------------------------------------------------------
/// What a list answers of a script that finds `t`: `null` says that it has one.
spec fn list_answer(q: Asked, of: Expr, null: bool, falsy: bool, t: bool) -> Option<bool> {
    if falsy {
        Some(t)
    } else if names_a_field(of) {
        if mapped_in(q, of) {
            Some(t)
        } else {
            None
        }
    } else if constant(q, of) is Missing || null && !t {
        None
    } else {
        Some(t)
    }
}

/// What it answers where a box says it and it has none of a missing value.
spec fn box_answer(q: Asked, of: Expr, says: bool) -> Option<bool> {
    if mapped_in(q, of) || !(constant(q, of) is Missing) {
        Some(says)
    } else {
        None
    }
}

/// Whether every value of a list is `null`.
pub(super) open(super) spec fn only_null(values: Seq<Expr>) -> bool {
    lists_null(values) && forall|i: int| 0 <= i < values.len() ==> listed_null(#[trigger] values[i])
}

/// Whether the operator takes the `null` that is in a list.
pub(super) open(super) spec fn takes_null(how: How, left: Expr, values: Seq<Expr>) -> bool {
    lists_null(values) && !(how is In) ==> (how is Is || how is InFold)
        && !conditions::is_condition(left) && !meaning::values::is_field(left)
}

/// What the meaning says of a node is what is said of its parts.
pub(super) open(super) spec fn is_node(
    node: Expr,
    left: Expr,
    negate: bool,
    how: How,
    values: Seq<Expr>,
) -> bool {
    node.says matches Says::Among { of, negated, how: h, values: v } && *of == left && negated
        == negate && h == how && v@ == values
}

/// What the meaning says of a list is what `listing` does.
proof fn lemma_answer_listing(q: Asked, whole: Expr, node: Expr)
    requires
        node.says is Among,
    ensures
        conditions::answer(q, whole, node) == conditions::listing(q, whole, node),
{
}

/// A list that is a box, also in an `or`.
proof fn lemma_answer_boxed(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    negate: bool,
    how: How,
    values: Seq<Expr>,
)
    requires
        is_node(node, left, negate, how, values),
        !(bare(q, left).says is Field),
        !only_null(values),
        takes(how, values) ==> !conditions::is_condition(left),
        !takes(how, values) || listed_box(q, how, left, values) && !ored_box(
            q,
            whole,
            how,
            left,
            values,
        ) || unfollowed(left),
    ensures
        conditions::answer(q, whole, node) == turned_answer(
            Some(asked(q, text_of_how(how), node.at)),
            negate,
        ),
{
    lemma_answer_listing(q, whole, node);
}

/// What a list answers of a condition that has an answer of its `own` or not, where a box `says`
/// whether it is found.
spec fn truth_answer(q: Asked, of: Expr, null: bool, own: bool, says: bool) -> Option<bool> {
    if !own || null && !mapped_in(q, of) && !says {
        None
    } else {
        Some(says)
    }
}

/// A list asked of a condition.
proof fn lemma_answer_truth(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    negate: bool,
    how: How,
    values: Seq<Expr>,
)
    requires
        is_node(node, left, negate, how, values),
        !(bare(q, left).says is Field),
        !only_null(values),
        takes(how, values),
        takes_null(how, left, values),
        conditions::is_condition(left),
        how is In ==> !anywhere(left, scaled_field(q)),
    ensures
        conditions::answer(q, whole, node) == turned_answer(
            truth_answer(
                q,
                left,
                lists_null(values),
                conditions::answer(q, whole, left) is Some,
                asked(q, text_of_how(how), node.at),
            ),
            negate,
        ),
{
    lemma_answer_listing(q, whole, node);
}

/// A list of one value in an `or`, of which Elasticsearch makes `==`.
proof fn lemma_answer_ored(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    negate: bool,
    how: How,
    values: Seq<Expr>,
)
    requires
        is_node(node, left, negate, how, values),
        !(bare(q, left).says is Field),
        !only_null(values),
        takes(how, values),
        ored_box(q, whole, how, left, values),
        !conditions::is_condition(left),
        !anywhere(left, scaled_field(q)),
        !unfollowed(left),
    ensures
        conditions::answer(q, whole, node) == turned_answer(
            box_answer(q, left, asked(q, text_of_how(how), node.at)),
            negate,
        ),
{
    hide(constant);
    assert(how is In) by {
        reveal(ored_box);
    }
    lemma_answer_listing(q, whole, node);
}

/// What always has an answer says it.
proof fn lemma_sure_answers(w: World, cond: Cond, at: Scope, t: bool)
    requires
        cond.has is None,
        true_when(w, cond.holds, at, t),
    ensures
        answers(w, cond, at, Some(t)),
{
}

/// What has one where an index has a field of it says it there.
proof fn lemma_mapped_answers(w: World, cond: Cond, at: Scope, mapped: bool, t: bool)
    requires
        cond.has is None ==> mapped,
        cond.has matches Some(has) ==> true_when(w, has, at, mapped),
        true_when(w, cond.holds, at, t),
        cond.safe && !mapped ==> !t,
    ensures
        answers(
            w,
            cond,
            at,
            if mapped {
                Some(t)
            } else {
                None
            },
        ),
{
}

/// A box answers as a list without `null` does.
proof fn lemma_box_lists(q: Asked, of: Expr, t: bool)
    requires
        names_a_field(of) && !mapped_in(q, of) ==> constant(q, of) is Missing,
    ensures
        box_answer(q, of, t) == list_answer(q, of, false, false, t),
{
    hide(constant);
    if !names_a_field(of) {
        lemma_nameless_unmapped(q, of);
    }
}

/// Nothing is found where there is no value.
proof fn lemma_nothing_lists(q: Asked, how: How, v: Value, among: Seq<Written>, constant: bool)
    requires
        !there(v),
        how is Regex || how is RegexFold ==> every_expression(patterns_in(among)) || !unsaid_regex(
            how is RegexFold,
            false,
            patterns_in(among),
        ),
    ensures
        !script_finds(q, how, v, among, constant),
{
    lemma_not_there(v);
    if how is Regex || how is RegexFold {
        let patterns = patterns_in(among);
        if patterns.len() > 0 && !every_expression(patterns) {
            let t = one_text_in(union_of(patterns));
            if t is Some {
                lemma_no_value_meets(q.env, q.own, Case::Exact, v, seq![Value::Str(t->0)]);
            }
        }
    } else {
        assert forall|i: int| 0 <= i < among.len() implies !script_one(
            q,
            how,
            v,
            #[trigger] among[i],
            constant,
        ) by {
            if let Written::Text(t) = among[i] {
                lemma_no_text(q, how, v, t, constant);
            }
        }
    }
}

/// `null` is written and is no text of a list of texts alone.
proof fn lemma_rounded_texts(q: Asked, how: How, of: Expr, values: Seq<Expr>)
    requires
        takes(how, values),
        !(how is In),
    ensures
        conditions::all_rounded(q, of, listed_literals(values)) == listed_literals(values),
{
    let among = listed_literals(values);
    assert forall|i: int| 0 <= i < among.len() implies rounded_to(number_kind(q, of), among[i])
        == #[trigger] among[i] by {
        assert(literal_in(values[i]) matches Some(w) ==> among[i] == w);
        assert(listed_null(values[i]) || (literal_in(values[i]) matches Some(w) && (w is Text
            || w is Null)));
        if listed_null(values[i]) {
            assert(among[i] is Null);
        }
    }
    assert(conditions::all_rounded(q, of, among) =~= among);
}

/// What a script computes of a constant is there where the constant is.
proof fn lemma_constant_given(q: Asked, how: How, of: Expr, picks: Seq<Value>)
    requires
        !names_a_field(of),
        !unfollowed(of),
        are_picks(q, reads(of), picks),
        !stops(q, of, picks, false),
    ensures
        there(listed_value(q, how, of, picks)) == !(constant(q, of) is Missing),
{
    super::super::script::lemma_no_reads(of);
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    assert(picks =~= none);
    lemma_given(q, How::In, of, picks);
    let (x, m) = (worked(q, of, picks), may(q, of) && minus(q, of, picks));
    lemma_zero_there(x, m);
    if of.says is Null {
        assert(literal_in(of) == Some(Written::Null));
    }
}

proof fn lemma_zero_there(x: Value, m: bool)
    ensures
        there(with_zero(x, m)) == there(x),
{
    if let Value::List(items) = one(x) {
        if items.len() > 0 {
            let all = items.map_values(|y: Value| signed_zero(one(y), m));
            assert(with_zero(x, m) == Value::List(all)) by {
                assert(all =~= items.map_values(|y: Value| signed_zero(one(y), m)));
            }
            assert(all.len() > 0 && Seq::<Value>::empty().len() == 0);
        }
    }
    if let Value::List(items) = x {
        if items.len() > 0 {
            assert(Seq::<Value>::empty().len() == 0);
        }
    }
}

/// What names a field that no index has comes to nothing.
proof fn lemma_gone_constant(q: Asked, of: Expr)
    requires
        names_a_field(of),
        !mapped_in(q, of),
        !conditions::only_places(of),
    ensures
        constant(q, of) is Missing,
{
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    lemma_gone_stops(q, of, none);
    lemma_no_literal(of);
    assert(computed(q, of, none) is Missing);
}

/// A script does not run where no index has a field of it.
proof fn lemma_gone_lists(q: Asked, how: How, of: Expr, among: Seq<Written>, constant_of: bool)
    requires
        names_a_field(of),
        !mapped_in(q, of),
        !conditions::only_places(of),
    ensures
        !script_lists(q, how, of, among, constant_of),
{
    hide(stops);
    assert forall|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks) implies stops(
        q,
        of,
        picks,
        false,
    ) by {
        lemma_gone_stops(q, of, picks);
    }
}

/// The expressions of a list that is no box are ones that a node says.
proof fn lemma_said_regex(q: Asked, how: How, of: Expr, values: Seq<Expr>)
    requires
        how is Regex || how is RegexFold,
        !(bare(q, of).says is Field),
        !(of.says is Field),
        !listed_box(q, how, of, values),
    ensures
        every_expression(patterns_in(listed_literals(values))) || !unsaid_regex(
            how is RegexFold,
            false,
            patterns_in(listed_literals(values)),
        ),
{
}

/// A script finds nothing of a constant without a value.
proof fn lemma_none_lists(q: Asked, how: How, of: Expr, values: Seq<Expr>, constant_of: bool)
    requires
        !unfollowed(of),
        !names_a_field(of),
        takes(how, values),
        !(bare(q, of).says is Field),
        !listed_box(q, how, of, values) || how is In,
        constant(q, of) is Missing,
    ensures
        !script_lists(q, how, of, listed_literals(values), constant_of),
{
    let among = conditions::all_rounded(q, of, listed_literals(values));
    if !(how is In) {
        lemma_rounded_texts(q, how, of, values);
    }
    if how is Regex || how is RegexFold {
        lemma_said_regex(q, how, of, values);
    }
    assert forall|picks: Seq<Value>| #[trigger]
        are_picks(q, reads(of), picks) && !stops(q, of, picks, false) implies !script_finds(
        q,
        how,
        listed_value(q, how, of, picks),
        among,
        constant_of,
    ) by {
        lemma_constant_given(q, how, of, picks);
        lemma_nothing_lists(q, how, listed_value(q, how, of, picks), among, constant_of);
    }
}

/// Where no index has a field of it, or it is a constant without a value, a script finds nothing.
proof fn lemma_missing_lists(q: Asked, how: How, of: Expr, values: Seq<Expr>, constant_of: bool)
    requires
        !unfollowed(of),
        takes(how, values),
        !(bare(q, of).says is Field),
        !listed_box(q, how, of, values) || how is In,
        if names_a_field(of) {
            !mapped_in(q, of)
        } else {
            constant(q, of) is Missing
        },
    ensures
        !script_lists(q, how, of, listed_literals(values), constant_of),
        constant(q, of) is Missing,
{
    if names_a_field(of) {
        lemma_gone_lists(q, how, of, listed_literals(values), constant_of);
        lemma_gone_constant(q, of);
    } else {
        lemma_none_lists(q, how, of, values, constant_of);
    }
}

/// What names a field is no literal.
proof fn lemma_no_literal(of: Expr)
    requires
        names_a_field(of),
    ensures
        literal_in(of) is None,
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_no_literal(*x);
    }
}

/// What a script finds is what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_answer_listed(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    negate: bool,
    how: How,
    values: Seq<Expr>,
    falsy: bool,
)
    requires
        is_node(node, left, negate, how, values),
        !(bare(q, left).says is Field),
        !only_null(values),
        takes(how, values),
        takes_null(how, left, values),
        !listed_box(q, how, left, values),
        !ored_box(q, whole, how, left, values),
        !conditions::is_condition(left),
        !unfollowed(left),
        falsy == false_of_null(how, listed_literals(values)),
    ensures
        ({
            let t = script_lists(q, how, left, listed_literals(values), !names_a_field(left));
            &&& conditions::answer(q, whole, node) == turned_answer(
                list_answer(q, left, lists_null(values), falsy, t),
                negate,
            )
            &&& names_a_field(left) && !mapped_in(q, left) || constant(q, left) is Missing
                && !names_a_field(left) ==> !t
        }),
{
    let among = listed_literals(values);
    lemma_answer_listing(q, whole, node);
    assert(!anywhere(left, scaled_field(q)) || !(how is In)) by {
        reveal(listed_box);
    }
    if !names_a_field(left) {
        lemma_nameless_unmapped(q, left);
    }
    if names_a_field(left) && !mapped_in(q, left) || constant(q, left) is Missing && !names_a_field(
        left,
    ) {
        lemma_missing_lists(q, how, left, values, true);
        lemma_missing_lists(q, how, left, values, false);
    }
    assert(falsy ==> !lists_null(values)) by {
        reveal(false_of_null);
        if falsy && lists_null(values) {
            let i = choose|i: int| 0 <= i < values.len() && listed_null(#[trigger] values[i]);
            assert(among[i] is Null);
            assert(how is Is);
        }
    }
    if mapped_in(q, left) {
        assert(names_a_field(left));
        assert(conditions::finds(q, how, left, among) == script_lists(q, how, left, among, false));
    }
}

} // verus!

/// Whether the left side of a list is a box, whatever the list.
#[verus_spec(r => ensures r == unfollowed(*left))]
fn is_unfollowed(left: &Expr) -> bool {
    reads_places_only(left)
        || literal_of(left).is_none() && !reads_a_field(left) && has_named_run(left)
}

/// Whether two literals are the same.
#[verus_spec(r => ensures r == (a.means() == b.means()))]
fn is_same(a: &Literal, b: &Literal) -> bool {
    match (a, b) {
        (Literal::Null, Literal::Null) => true,
        (Literal::Text(x), Literal::Text(y)) => x.as_str() == y.as_str(),
        (Literal::Int(x), Literal::Int(y)) => *x == *y,
        (Literal::Real(x, java), Literal::Real(y, other)) => {
            x.to_bits() == y.to_bits() && java.as_str() == other.as_str()
        }
        (Literal::Bool(x), Literal::Bool(y)) => *x == *y,
        _ => false,
    }
}

/// Whether the literals of a list are one value.
#[verus_spec(r =>
    ensures
        r == (all@.len() > 0 && forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).means() == all@[0].means()),
)]
fn is_one_value(all: &[Literal]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] all@[j]).means() == all@[0].means(),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !is_same(&all[i], &all[0]) {
            return false;
        }
        i += 1;
    }
    !all.is_empty()
}

verus! {

/// That is what the meaning says of the values, but of a list of nothing but `null`.
proof fn lemma_one_value(values: Seq<Expr>, all: Seq<Literal>)
    requires
        all.len() == values.len(),
        meant(all) == listed_literals(values),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !only_null(values),
    ensures
        one_value(values) == (all.len() > 0 && forall|i: int|
            0 <= i < all.len() ==> (#[trigger] all[i]).means() == all[0].means()),
{
    let among = listed_literals(values);
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).means() == among[i] by {
        assert(meant(all)[i] == all[i].means());
    }
    if one_value(values) {
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).means()
            == all[0].means() by {
            assert(literal_in(values[i]) == literal_in(values[0]));
        }
    }
    if all.len() > 0 && forall|i: int|
        0 <= i < all.len() ==> (#[trigger] all[i]).means() == all[0].means() {
        if exists|k: int| 0 <= k < values.len() && listed_null(#[trigger] values[k]) {
            let k = choose|k: int| 0 <= k < values.len() && listed_null(#[trigger] values[k]);
            assert(among[k] is Null);
            assert forall|i: int| 0 <= i < values.len() implies listed_null(
                #[trigger] values[i],
            ) by {
                assert(all[i].means() == all[0].means() && all[k].means() == all[0].means());
                if literal_in(values[i]) is Some {
                    lemma_written_null(values[i]);
                }
            }
            assert(false);
        }
        assert forall|i: int| 0 <= i < values.len() implies literal_in(#[trigger] values[i]) is Some
            && literal_in(values[i]) == literal_in(values[0]) by {
            assert(all[i].means() == all[0].means());
            assert(!listed_null(values[i]) && !listed_null(values[0]));
        }
    }
}

/// Whether the mapping would say what a literal is.
spec fn is_open(of: Written) -> bool {
    ||| of matches Written::Real(bits, _) && scaled(bits) % (two_to(1074) as int) != 0
    ||| conditions::written_minus(of)
    ||| conditions::past_floats(itself(of))
}

/// What a list needs of the literals that are read, to be asked of a script.
spec fn unsaid_in(kind: conditions::Kind, among: Seq<Written>) -> bool {
    exists|i: int| 0 <= i < among.len() && unsaid_number(kind, false, #[trigger] among[i])
}

/// It is a box where the kind is not known and a literal is open, or one is too large.
proof fn lemma_unsaid_in(kind: Kind, all: Seq<Literal>, read: Seq<Literal>)
    requires
        meant(read) == rounded_all(kind.means(), meant(all)).filter(not_null()),
    ensures
        unsaid_in(kind.means(), meant(all)) == (kind is Unknown && (exists|i: int|
            0 <= i < all.len() && is_open((#[trigger] all[i]).means())) || exists|i: int|
            0 <= i < read.len() && conditions::past_doubles(itself((#[trigger] read[i]).means()))),
{
    let own = rounded_all(kind.means(), meant(all));
    let large = |of: Written| conditions::past_doubles(itself(of));
    lemma_filtered(own, not_null(), large);
    let kept = own.filter(not_null());
    assert(kept.len() == read.len());
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] own[i] == rounded_to(
        kind.means(),
        all[i].means(),
    ) && meant(all)[i] == all[i].means() by {}
    assert forall|i: int| 0 <= i < read.len() implies kept[i] == (#[trigger] read[i]).means() by {
        assert(meant(read)[i] == read[i].means());
    }
    if unsaid_in(kind.means(), meant(all)) {
        let i = choose|i: int|
            0 <= i < all.len() && unsaid_number(kind.means(), false, #[trigger] meant(all)[i]);
        if !(kind is Unknown && is_open(all[i].means())) {
            assert(not_null()(own[i]) && large(own[i]));
            let k = choose|k: int| 0 <= k < kept.len() && large(#[trigger] kept[k]);
            assert(conditions::past_doubles(itself(read[k].means())));
        }
    }
    if kind is Unknown && exists|i: int|
        0 <= i < all.len() && is_open((#[trigger] all[i]).means()) {
        let i = choose|i: int| 0 <= i < all.len() && is_open((#[trigger] all[i]).means());
        assert(unsaid_number(kind.means(), false, meant(all)[i]));
    }
    if exists|i: int|
        0 <= i < read.len() && conditions::past_doubles(itself((#[trigger] read[i]).means())) {
        let k = choose|k: int|
            0 <= k < read.len() && conditions::past_doubles(itself((#[trigger] read[k]).means()));
        assert(large(kept[k]));
        let i = choose|i: int| 0 <= i < own.len() && not_null()(#[trigger] own[i]) && large(own[i]);
        assert(unsaid_number(kind.means(), false, meant(all)[i]));
    }
}

/// A number that is refused beside an `integer` is among those that are read.
proof fn lemma_refused_int(q: Asked, left: Expr, kind: Kind, all: Seq<Literal>, read: Seq<Literal>)
    requires
        number_kind(q, left) == kind.means(),
        meant(read) == rounded_all(kind.means(), meant(all)).filter(not_null()),
    ensures
        conditions::refused_int(q, left, meant(all)) == (conditions::int_typed(q, left) && exists|
            i: int,
        |
            0 <= i < read.len() && conditions::past_int((#[trigger] read[i]).means())),
{
    let own = rounded_all(kind.means(), meant(all));
    let past = |of: Written| conditions::past_int(of);
    lemma_filtered(own, not_null(), past);
    let kept = own.filter(not_null());
    assert(kept.len() == read.len());
    assert forall|i: int| 0 <= i < read.len() implies kept[i] == (#[trigger] read[i]).means() by {
        assert(meant(read)[i] == read[i].means());
    }
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] own[i] == rounded_to(
        kind.means(),
        meant(all)[i],
    ) by {}
    if exists|i: int| 0 <= i < read.len() && conditions::past_int((#[trigger] read[i]).means()) {
        let k = choose|k: int|
            0 <= k < read.len() && conditions::past_int((#[trigger] read[k]).means());
        assert(past(kept[k]));
        let i = choose|i: int| 0 <= i < own.len() && not_null()(#[trigger] own[i]) && past(own[i]);
        assert(conditions::past_int(rounded_to(kind.means(), meant(all)[i])));
    }
    if exists|i: int|
        0 <= i < all.len() && conditions::past_int(
            rounded_to(kind.means(), #[trigger] meant(all)[i]),
        ) {
        let i = choose|i: int|
            0 <= i < all.len() && conditions::past_int(
                rounded_to(kind.means(), #[trigger] meant(all)[i]),
            );
        assert(not_null()(own[i]) && past(own[i]));
        let k = choose|k: int| 0 <= k < kept.len() && past(#[trigger] kept[k]);
        assert(conditions::past_int(read[k].means()));
    }
}

/// A list that no operator takes, or that a box says beside what is no field.
spec fn is_boxed(q: Asked, how: How, left: Expr, values: Seq<Expr>) -> bool {
    !takes(how, values) || listed_box(q, how, left, values)
}

/// Whether the texts of a list say what the meaning has of it as a box.
proof fn lemma_boxed_texts(q: Asked, how: How, left: Expr, values: Seq<Expr>, texts: Seq<String>)
    requires
        !(how is In),
        !(bare(q, left).says is Field),
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
    ensures
        is_boxed(q, how, left, values) == ((how is Regex || how is RegexFold) && !every_expression(
            text_views(texts),
        ) && unsaid_regex(how is RegexFold, false, text_views(texts))),
{
    super::lemma_takes_texts(how, values, texts);
}

/// The same of `in`.
proof fn lemma_boxed_numbers(q: Asked, left: Expr, values: Seq<Expr>, all: Seq<Literal>)
    requires
        !(bare(q, left).says is Field),
        !(left.says is Field),
        !anywhere(left, scaled_field(q)),
        meant(all) == listed_literals(values),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
    ensures
        is_boxed(q, How::In, left, values) == (unsaid_in(number_kind(q, left), meant(all))
            || conditions::refused_int(q, left, meant(all))),
{
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// Whether an index has a field that a side names, where that is not known.
    #[verus_spec(r =>
        requires
            names_a_field(*of),
        ensures
            r is None ==> forall|q: Asked| #[trigger] mapped_in(q, *of),
            r matches Some(has) ==> forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> true_when(w, has, at, mapped_in(q, *of)),
    )]
    fn mapping_of(&self, of: &Expr) -> Option<Predicate> {
        proof! {
            if anywhere(*of, is_sure()) {
                assert forall|q: Asked| #[trigger] mapped_in(q, *of) by {
                    lemma_sure_mapped(q, *of);
                }
            }
        }
        if reads_a_sure_field(of) {
            return None;
        }
        let fields = fields_in(of);
        let mut names: Vec<String> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= fields@.len(),
                names@.len() == n,
                forall|i: int| 0 <= i < n ==> (#[trigger] names@[i])@ == fields@[i].0@,
            decreases fields@.len() - n,
        ))]
        while n < fields.len() {
            names.push(fields[n].0.clone());
            n += 1;
        }
        proof! {
            assert forall|q: Asked| mapped_in(q, *of) == #[trigger] any_mapped(q, names@) by {
                lemma_unmapped(q, *of, fields@, names@);
            }
        }
        Some(self.mapped(names.as_slice()))
    }

    /// A list of nothing but `null` that `:` or `in~` asks of a computed text. Nothing is found,
    /// and of what the query computes, or of fields that no index has, it has no answer.
    #[verus_spec(r =>
        requires
            !conditions::is_condition(*left),
            !meaning::values::is_field(*left),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Among { of, negated, how, values } && *of == *left && negated == negate
                    && (how is Is || how is InFold) && lists_null(values@) && forall|i: int|
                    0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]))
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole) && !(bare(q, *left).says is Field)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    pub(super) fn of_computed_nothing(&mut self, left: &Expr, negate: bool) -> Cond {
        let r = if reads_a_field(left) {
            if !reads_a_sure_field(left) {
                // This notes each column that the event has.
                self.start(true);
                self.value(left);
                self.start(false);
            }
            let found = Cond {
                holds: Predicate::literal(Truth::False),
                has: self.mapping_of(left),
                safe: true,
            };
            proof_decl! { let ghost was = found; }
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(w, was, at, no_answer(q, *left)) by {
                    assert(self.fits(q, w, at));
                    lemma_is(w, was.holds, at, false);
                }
            }
            Self::turned(found, negate)
        } else {
            Cond::none()
        };
        proof! {
            assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Among { of, negated, how, values } && *of == *left && negated == negate
                    && (how is Is || how is InFold) && lists_null(values@) && forall|i: int|
                    0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]))
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole) && !(bare(q, *left).says is Field)
                    implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                lemma_answer_nothing(q, whole, node);
                if !names_a_field(*left) {
                    lemma_nameless_unmapped(q, *left);
                }
            }
        }
        r
    }

    /// Whether what is worked out is one of some literals: where a zero may be minus zero, a list
    /// with one of the two does not find the other.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < read@.len() ==> is_sound(#[trigger] read@[i]),
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads == old(self).reads,
            tells_numbers(r, *of, zeros, read@),
    )]
    fn number_one(
        &mut self,
        left: &Expr,
        of: &Term,
        zeros: Option<Term>,
        read: &[Literal],
    ) -> Predicate {
        let (minus, plus) = noughts(read);
        proof_decl! { let ghost carried = zeros; }
        let apart = if minus == plus { None } else { zeros };
        if let Some(sign) = apart {
            proof_decl! { let ghost own = sign; }
            let zero = that_zero(of, sign, minus);
            let others = without_zeros(read);
            if others.is_empty() {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, x: Value, under: Option<bool>|
                        #![trigger worth(w, *of, at, x), carried_so(w, carried, at, under), q.env]
                        q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, x) && carried_so(w, carried, at, under)
                            implies true_when(w, zero, at, asks_some(w, x, read@, under)) by {
                        let below = under->0;
                        assert(worth(w, own, at, sign_value(below)));
                        lemma_zero_apart(q, w, x, read@, below);
                        lemma_kept_meet(w, x, read@, others@, not_zero());
                        super::lemma_meets_nothing(w, x, meant_values(others@));
                    }
                }
                return zero;
            }
            let same = of.again();
            proof_decl! { let ghost copy = same; }
            let rest = among_literals(same, others.as_slice());
            let parts = vec![rest, zero];
            proof_decl! { let ghost all = parts@; }
            let r = any_of(parts);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, x: Value, under: Option<bool>|
                    #![trigger worth(w, *of, at, x), carried_so(w, carried, at, under), q.env]
                    q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, x) && carried_so(w, carried, at, under)
                        implies true_when(w, r, at, asks_some(w, x, read@, under)) by {
                    let below = under->0;
                    assert(worth(w, own, at, sign_value(below)));
                    assert(worth(w, copy, at, x));
                    lemma_zero_apart(q, w, x, read@, below);
                    lemma_kept_meet(w, x, read@, others@, not_zero());
                    let a = meets(w, x, meant_values(others@));
                    let b = is_zero_in(w, x) && below == minus;
                    let hold = seq![a, b];
                    assert(true_when(w, all[0], at, hold[0]));
                    assert(true_when(w, all[1], at, hold[1]));
                    assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b)) by {
                        if a { assert(hold[0]); }
                        if b { assert(hold[1]); }
                    }
                    super::lemma_one_of_holds(w, r, all, at, hold, a, b);
                }
            }
            return r;
        }
        // Only what carries a sign can be minus zero.
        let kept = without_minus(read);
        let same = of.again();
        proof_decl! { let ghost copy = same; }
        let r = if kept.is_empty() {
            self.never(left)
        } else {
            among_literals(same, kept.as_slice())
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope, x: Value, under: Option<bool>|
                #![trigger worth(w, *of, at, x), carried_so(w, carried, at, under), q.env]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, x) && carried_so(w, carried, at, under)
                    implies true_when(w, r, at, asks_some(w, x, read@, under)) by {
                assert(worth(w, copy, at, x));
                lemma_zero_together(q, w, x, read@, under);
                lemma_kept_meet(w, x, read@, kept@, not_minus());
                if kept@.len() == 0 {
                    super::lemma_meets_nothing(w, x, meant_values(kept@));
                }
            }
        }
        r
    }

    /// Begins a script of a side, whose zeros carry a sign where `signs` says that it matters.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads.script is Some,
            forall|kind: conditions::Kind, how: How, among: Seq<Written>, constant: bool, last: Predicate, ran: Predicate, q: Asked, w: World, at: Scope|
                #![trigger asks_list(last, r.val.term, r.sign, how, rounded_all(kind, among), constant, signs), chain::ended(final(self).reads.script->0@, ran, last), old(self).fits(q, w, at)]
                old(self).fits(q, w, at) && number_kind(q, *left) == kind && asks_list(last, r.val.term, r.sign, how, rounded_all(kind, among), constant, signs)
                    && chain::ended(final(self).reads.script->0@, ran, last)
                    ==> true_when(w, ran, at, script_lists(q, how, *left, among, constant)),
    )]
    fn script_of(&mut self, left: &Expr, signs: bool) -> Number {
        self.start(true);
        self.reads.signs = signs;
        proof_decl! { let ghost start = *self; }
        let r = self.number(left);
        proof! {
            let read = *self;
            assert forall|kind: conditions::Kind, how: How, among: Seq<Written>, constant: bool, last: Predicate, ran: Predicate, q: Asked, w: World, at: Scope|
                #![trigger asks_list(last, r.val.term, r.sign, how, rounded_all(kind, among), constant, signs), chain::ended(read.reads.script->0@, ran, last), old(self).fits(q, w, at)]
                old(self).fits(q, w, at) && number_kind(q, *left) == kind && asks_list(last, r.val.term, r.sign, how, rounded_all(kind, among), constant, signs)
                    && chain::ended(read.reads.script->0@, ran, last)
                    implies true_when(w, ran, at, script_lists(q, how, *left, among, constant)) by {
                assert(start.fits(q, w, at));
                lemma_list_meets(start, read, *left, r.val.term, r.sign, last, ran, how, kind, among, constant, q, w, at);
            }
        }
        r
    }

    /// What tells, of what a script computes, whether it is one of the literals of `in`. `None`
    /// where no node says it.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < all@.len() ==> is_sound(#[trigger] all@[i]),
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> match r {
                    None => unsaid_in(number_kind(q, *left), meant(all@)) || conditions::refused_int(q, *left, meant(all@)),
                    Some(ran) => !unsaid_in(number_kind(q, *left), meant(all@)) && !conditions::refused_int(q, *left, meant(all@)) && true_when(
                        w,
                        ran,
                        at,
                        script_lists(q, How::In, *left, meant(all@), !names_a_field(*left)),
                    ),
                },
    )]
    fn numbers_of_script(&mut self, left: &Expr, all: &[Literal]) -> Option<Predicate> {
        // A list is read as the type of the value, which rounds a fraction.
        let kind = self.kind(left);
        let read = each_converted(all, kind);
        proof! {
            lemma_unsaid_in(kind, all@, read@);
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies conditions::refused_int(q, *left, meant(all@)) == (conditions::int_typed(q, *left)
                    && exists|i: int| 0 <= i < read@.len() && conditions::past_int((#[trigger] read@[i]).means())) by {
                lemma_refused_int(q, *left, kind, all@, read@);
            }
        }
        if matches!(kind, Kind::Unknown) && any_open(all) || any_large(read.as_slice()) {
            return None;
        }
        // Elasticsearch refuses a number that is no `integer` beside one.
        if any_past_int(read.as_slice()) && self.int_typed(left) {
            return None;
        }
        let signs = some_zero(read.as_slice());
        let Number { val, sign } = self.script_of(left, signs);
        proof_decl! { let ghost (carried, begun) = (sign, *self); }
        let last = self.number_one(left, &val.term, sign, read.as_slice());
        proof_decl! { let ghost (tested, constant) = (last, !names_a_field(*left)); }
        proof! {
            lemma_asks_numbers(last, val.term, carried, rounded_all(kind.means(), meant(all@)), read@, constant, signs);
        }
        let ran = self.answered(last, false).holds;
        proof! {
            assert(chain::ended(begun.reads.script->0@, ran, tested));
        }
        Some(ran)
    }

    /// The same of the texts of the other operators.
    #[verus_spec(r =>
        requires
            !(how is In),
            takes(how, values@),
            texts_of(listed_literals(values@), text_views(texts@)),
            every == if how is Regex || how is RegexFold {
                every_expression(text_views(texts@))
            } else {
                !(how is InFold) && exists|i: int| 0 <= i < texts@.len() && all_stars((#[trigger] texts@[i])@)
            },
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            r is None == ((how is Regex || how is RegexFold) && !every_expression(text_views(texts@)) && unsaid_regex(
                how is RegexFold,
                false,
                text_views(texts@),
            )),
            r matches Some(ran) ==> forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    ran,
                    at,
                    script_lists(q, how, *left, listed_literals(values@), !names_a_field(*left)),
                ),
    )]
    fn texts_of_script(
        &mut self,
        left: &Expr,
        how: How,
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(unused_variables, reason = "its proof names them")
        )]
        values: &[Expr],
        texts: &[String],
        every: bool,
    ) -> Option<Predicate> {
        let Number { val, sign: _none } = self.script_of(left, false);
        proof_decl! { let ghost begun = *self; }
        let constant = !reads_a_field(left);
        let last = text_one(&val.term, how, constant, texts, every)?;
        proof_decl! { let ghost tested = last; }
        proof! {
            lemma_asks_texts(last, val.term, _none, how, values@, texts@, constant);
        }
        let ran = self.answered(last, false).holds;
        proof! {
            assert(chain::ended(begun.reads.script->0@, ran, tested));
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(
                    w,
                    ran,
                    at,
                    script_lists(q, how, *left, listed_literals(values@), constant),
                ) by {
                assert(asks_list(tested, val.term, _none, how, rounded_all(number_kind(q, *left), listed_literals(values@)), constant, false));
            }
        }
        Some(ran)
    }

    /// The answer of a list of which a script finds what `ran` holds. `safe`: that is not so where
    /// no index has a field of it.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, ran, at, t)]
                old(self).fits(q, w, at) && true_when(w, ran, at, t) && (safe && names_a_field(*left)
                    && !mapped_in(q, *left) ==> !t) ==> answers(
                    w,
                    r,
                    at,
                    turned_answer(list_answer(q, *left, null, falsy, t), negate),
                ),
    )]
    #[expect(
        clippy::fn_params_excessive_bools,
        reason = "each says one thing of the list, and its contract names them"
    )]
    fn listed_answer(
        &mut self,
        left: &Expr,
        negate: bool,
        ran: Predicate,
        null: bool,
        falsy: bool,
        safe: bool,
    ) -> Cond {
        verus_exec_expr! { { hide(answers); } };
        proof_decl! { let ghost found = ran; }
        let of = if falsy {
            Cond::sure(ran)
        } else if reads_a_field(left) {
            self.field_answer(left, ran, safe, null)
        } else {
            self.constant_listed(left, ran, null)
        };
        proof_decl! { let ghost was = of; }
        let r = Self::turned(of, negate);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, found, at, t)]
                old(self).fits(q, w, at) && true_when(w, found, at, t) && (safe && names_a_field(*left)
                    && !mapped_in(q, *left) ==> !t) implies answers(
                    w, r, at, turned_answer(list_answer(q, *left, null, falsy, t), negate)) by {
                if falsy {
                    lemma_sure_answers(w, was, at, t);
                }
                assert(answers(w, was, at, list_answer(q, *left, null, falsy, t)));
            }
        }
        r
    }

    /// The same of what names a field.
    #[verus_spec(r =>
        requires
            names_a_field(*left),
        ensures
            forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger self.fits(q, w, at), true_when(w, ran, at, t)]
                self.fits(q, w, at) && true_when(w, ran, at, t) && (safe && !mapped_in(q, *left) ==> !t)
                    ==> answers(w, r, at, list_answer(q, *left, null, false, t)),
    )]
    fn field_answer(
        &self,
        left: &Expr,
        ran: Predicate,
        safe: bool,
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(unused_variables, reason = "its contract names it")
        )]
        null: bool,
    ) -> Cond {
        verus_exec_expr! { { hide(answers); } };
        let r = Cond {
            holds: ran,
            has: self.mapping_of(left),
            safe,
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger self.fits(q, w, at), true_when(w, ran, at, t)]
                self.fits(q, w, at) && true_when(w, ran, at, t) && (safe && !mapped_in(q, *left) ==> !t)
                    implies answers(w, r, at, list_answer(q, *left, null, false, t)) by {
                lemma_mapped_answers(w, r, at, mapped_in(q, *left), t);
            }
        }
        r
    }

    /// The same of what names none.
    #[verus_spec(r =>
        requires
            !names_a_field(*left),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, ran, at, t)]
                old(self).fits(q, w, at) && true_when(w, ran, at, t)
                    ==> answers(w, r, at, list_answer(q, *left, null, false, t)),
    )]
    fn constant_listed(&mut self, left: &Expr, ran: Predicate, null: bool) -> Cond {
        proof_decl! { let ghost found = ran; }
        let one = [left];
        proof! {
            assert(one@[0] == left);
            assert(!one_names(one@));
        }
        let r = self.of_constants(Cond::sure(ran), one.as_slice(), null);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, found, at, t)]
                old(self).fits(q, w, at) && true_when(w, found, at, t)
                    implies answers(w, r, at, list_answer(q, *left, null, false, t)) by {
                lemma_one_constant(q, one@, left, null, t);
            }
        }
        r
    }

    /// A list of one value in an `or`, as a box: it has no answer where what it is asked of has
    /// no value for any event.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) && (names_a_field(*left) && !mapped_in(q, *left) ==> constant(q, *left) is Missing)
                    ==> answers(
                    w,
                    r,
                    at,
                    turned_answer(box_answer(q, *left, asked(q, text_of_how(how), old(self).asking)), negate),
                ),
    )]
    fn boxed_alone(&mut self, left: &Expr, negate: bool, how: How, values: &[Expr]) -> Cond {
        let holds = self.boxed_test(left, how, values);
        proof_decl! { let ghost (boxed, asker) = (holds, *self); }
        let r = self.listed_answer(left, negate, holds, false, false, false);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) && (names_a_field(*left) && !mapped_in(q, *left) ==> constant(q, *left) is Missing) implies answers(
                    w, r, at, turned_answer(box_answer(q, *left, asked(q, text_of_how(how), old(self).asking)), negate)) by {
                assert(asker.fits(q, w, at));
                let t = asked(q, text_of_how(how), old(self).asking);
                assert(true_when(w, boxed, at, t));
                lemma_box_lists(q, *left, t);
            }
        }
        r
    }

    /// What a box says of a list.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(w, r, at, asked(q, text_of_how(how), old(self).asking)),
    )]
    fn boxed_test(&mut self, left: &Expr, how: How, values: &[Expr]) -> Predicate {
        self.start(false);
        // What they read is not in the box: this notes each column that the event has.
        self.value(left);
        proof_decl! { let ghost read = *self; }
        let says = self.boxed_lookup(how, values);
        proof_decl! { let ghost boxed = says; }
        let r = self.answered(says, false).holds;
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, r, at, asked(q, text_of_how(how), old(self).asking)) by {
                assert(read.fits(q, w, at));
                assert(true_when(w, boxed, at, asked(q, text_of_how(how), old(self).asking)));
            }
        }
        r
    }

    /// A list asked of a condition: a box says whether its truth value is in it, where it has an
    /// answer.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) ==> answers(
                    w,
                    r,
                    at,
                    turned_answer(
                        truth_answer(
                            q,
                            *left,
                            lists_null(values@),
                            meaning::conditions::answer(q, whole, *left) is Some,
                            asked(q, text_of_how(how), old(self).asking),
                        ),
                        negate,
                    ),
                ),
        decreases left, 5nat,
    )]
    fn of_truth(&mut self, left: &Expr, negate: bool, how: How, values: &[Expr]) -> Cond {
        let asking = self.asking;
        let of = self.condition(left);
        self.asking = asking;
        proof_decl! { let ghost (had, kept) = (of, *self); }
        let holds = self.boxed_test(left, how, values);
        let null = any_null(values);
        let has = self.truth_has(left, of.has, &holds, null);
        let r = Cond {
            holds,
            has,
            safe: false,
        };
        proof_decl! { let ghost was = r; }
        let r = Self::turned(r, negate);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies answers(
                    w,
                    r,
                    at,
                    turned_answer(
                        truth_answer(
                            q,
                            *left,
                            lists_null(values@),
                            meaning::conditions::answer(q, whole, *left) is Some,
                            asked(q, text_of_how(how), old(self).asking),
                        ),
                        negate,
                    ),
                ) by {
                let a = meaning::conditions::answer(q, whole, *left);
                let says = asked(q, text_of_how(how), old(self).asking);
                assert(answers(w, had, at, a));
                assert(kept.fits(q, w, at));
                assert(self.fits(q, w, at));
                assert(true_when(w, was.holds, at, says));
                assert(answers(w, was, at, truth_answer(q, *left, null, a is Some, says)));
            }
        }
        r
    }

    /// Whether a list of a condition has an answer: where the condition has one, `has`, and beside
    /// a `null` where an index has a field of it or it is found.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope, own: bool, says: bool|
                #![trigger self.fits(q, w, at), true_when(w, *holds, at, says), truth_answer(q, *left, null, own, says)]
                self.fits(q, w, at) && true_when(w, *holds, at, says) && match has {
                    None => own,
                    Some(has) => true_when(w, has, at, own),
                } ==> match r {
                    None => truth_answer(q, *left, null, own, says) is Some,
                    Some(r) => true_when(w, r, at, truth_answer(q, *left, null, own, says) is Some),
                },
    )]
    fn truth_has(
        &self,
        left: &Expr,
        has: Option<Predicate>,
        holds: &Predicate,
        null: bool,
    ) -> Option<Predicate> {
        if !null {
            return has;
        }
        let mapped = if reads_a_field(left) {
            self.mapping_of(left)
        } else {
            proof! {
                assert forall|q: Asked| !#[trigger] mapped_in(q, *left) by {
                    lemma_nameless_unmapped(q, *left);
                }
            }
            Some(Predicate::literal(Truth::False))
        };
        let Some(mapped) = mapped else {
            return has;
        };
        proof_decl! { let ghost index = mapped; }
        let either = vec![mapped, holds.again()];
        proof_decl! { let ghost ends = either@; }
        let found = any_of(either);
        proof_decl! { let ghost planned = found; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope, says: bool|
                #![trigger self.fits(q, w, at), true_when(w, *holds, at, says)]
                self.fits(q, w, at) && true_when(w, *holds, at, says)
                    implies true_when(w, planned, at, mapped_in(q, *left) || says) by {
                let a = mapped_in(q, *left);
                if !names_a_field(*left) {
                    lemma_is(w, index, at, false);
                }
                let hold = seq![a, says];
                assert(true_when(w, ends[0], at, hold[0]));
                assert(true_when(w, ends[1], at, hold[1]));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || says)) by {
                    if a { assert(hold[0]); }
                    if says { assert(hold[1]); }
                }
                super::lemma_one_of_holds(w, planned, ends, at, hold, a, says);
            }
        }
        let Some(has) = has else {
            return Some(found);
        };
        proof_decl! { let ghost own_has = has; }
        let both = vec![has, found];
        proof_decl! { let ghost parts = both@; }
        let r = Predicate::all(both);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, own: bool, says: bool|
                #![trigger self.fits(q, w, at), true_when(w, *holds, at, says), truth_answer(q, *left, null, own, says)]
                self.fits(q, w, at) && true_when(w, *holds, at, says) && true_when(w, own_has, at, own)
                    implies true_when(w, r, at, truth_answer(q, *left, null, own, says) is Some) by {
                lemma_pair(w, r, parts, at, own, mapped_in(q, *left) || says);
            }
        }
        Some(r)
    }

    /// Whether Elasticsearch makes `==` of a list in an `or`, which finds another number.
    #[verus_spec(r =>
        requires
            how is In ==> (literals matches Some(all) && all@.len() == values@.len() && meant(all@) == listed_literals(values@)),
            forall|i: int|
                0 <= i < values@.len() ==> literal_in(#[trigger] values@[i]) is Some || listed_null(values@[i]),
            !only_null(values@),
        ensures
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger self.fits(q, w, at), self.merged.is_of(whole)]
                self.fits(q, w, at) && self.merged.is_of(whole) && !(bare(q, *left).says is Field)
                    ==> r == ored_box(q, whole, how, *left, values@),
    )]
    fn is_ored_alone(
        &self,
        left: &Expr,
        how: How,
        values: &[Expr],
        literals: Option<&Vec<Literal>>,
    ) -> bool {
        let (How::In, Some(all)) = (how, literals) else {
            return false;
        };
        proof! { lemma_one_value(values@, all@); }
        let another = self.another_among(without_plus(left), values);
        let one = is_one_value(all.as_slice());
        let ored = self.merged.is_ored();
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger self.fits(q, w, at), self.merged.is_of(whole)]
                self.fits(q, w, at) && self.merged.is_of(whole) && !(bare(q, *left).says is Field)
                    implies (ored && one && another) == ored_box(q, whole, how, *left, values@) by {
                assert(ored == conditions::is_ored(whole));
                assert(one == one_value(values@));
                assert(another == exists|i: int|
                    0 <= i < values@.len() && another_in_a_list(q, unplussed(*left), #[trigger] values@[i]));
            }
        }
        ored && one && another
    }

    /// A list asked of what a script or the planner computes.
    #[verus_spec(r =>
        requires
            read_from(values@, literals, texts),
            !(left.says is Field),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !(bare(q, *left).says is Field) && (how is In ==> !anywhere(*left, scaled_field(q))),
            !only_null(values@),
            takes_null(how, *left, values@),
            every == match texts {
                Some(texts) => if how is Regex || how is RegexFold {
                    every_expression(text_views(texts@))
                } else {
                    (how is Is || how is Like || how is LikeFold) && exists|i: int|
                        0 <= i < texts@.len() && all_stars((#[trigger] texts@[i])@)
                },
                None => false,
            },
            takes(how, values@) ==> falsy == false_of_null(how, listed_literals(values@)),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                is_node(node, *left, negate, how, values@) && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
        decreases left, 6nat,
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "what `predicate` found of the list"
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    pub(super) fn listed_computed(
        &mut self,
        left: &Expr,
        negate: bool,
        how: How,
        values: &[Expr],
        literals: Option<Vec<Literal>>,
        texts: Option<Vec<String>>,
        every: bool,
        falsy: bool,
    ) -> Cond {
        proof! { lemma_all_read(how, values@, literals, texts); }
        let taken = literals.is_some() && (matches!(how, How::In) || texts.is_some());
        proof! {
            if literals is None || (texts is None && !(how is In)) {
                super::lemma_takes_not(how, values@, literals, texts);
            } else if texts is Some {
                super::lemma_takes_texts(how, values@, texts->0@);
            }
        }
        if taken && is_condition(left) {
            let r = self.of_truth(left, negate, how, values);
            proof! {
                assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                    is_node(node, *left, negate, how, values@) && node.at == old(self).asking && old(self).fits(q, w, at)
                        && old(self).merged.is_of(whole)
                        implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                    lemma_answer_truth(q, whole, node, *left, negate, how, values@);
                    assert(old(self).merged.is_of(whole));
                }
            }
            return r;
        }
        if is_unfollowed(left) {
            let r = self.boxed_list(left, negate, how, values);
            proof! {
                assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                    is_node(node, *left, negate, how, values@) && node.at == old(self).asking && old(self).fits(q, w, at)
                        implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                    lemma_answer_boxed(q, whole, node, *left, negate, how, values@);
                }
            }
            return r;
        }
        let found = match (how, literals.as_ref(), texts.as_ref()) {
            (How::In, Some(all), _) => {
                if self.is_ored_alone(left, how, values, literals.as_ref()) {
                    let r = self.boxed_alone(left, negate, how, values);
                    proof! {
                        assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                            #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                            is_node(node, *left, negate, how, values@) && node.at == old(self).asking && old(self).fits(q, w, at)
                                && old(self).merged.is_of(whole)
                                implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                            lemma_answer_ored(q, whole, node, *left, negate, how, values@);
                            if names_a_field(*left) && !mapped_in(q, *left) {
                                lemma_missing_lists(q, how, *left, values@, true);
                            }
                        }
                    }
                    return r;
                }
                self.numbers_of_script(left, all.as_slice())
            }
            (How::In, None, _) | (_, _, None) => None,
            (_, _, Some(texts)) => {
                proof! { super::lemma_takes_texts(how, values@, texts@); }
                self.texts_of_script(left, how, values, texts.as_slice(), every)
            }
        };
        proof_decl! { let ghost asker = *self; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies match found {
                    None => is_boxed(q, how, *left, values@),
                    Some(ran) => !is_boxed(q, how, *left, values@) && true_when(
                        w,
                        ran,
                        at,
                        script_lists(q, how, *left, listed_literals(values@), !names_a_field(*left)),
                    ),
                } by {
                if how is In {
                    if let Some(all) = literals {
                        lemma_boxed_numbers(q, *left, values@, all@);
                    }
                } else if let Some(texts) = texts {
                    lemma_boxed_texts(q, how, *left, values@, texts@);
                }
                if literals is None || (texts is None && !(how is In)) {
                    super::lemma_takes_not(how, values@, literals, texts);
                }
            }
        }
        let Some(ran) = found else {
            let r = self.boxed_list(left, negate, how, values);
            proof! {
                assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                    is_node(node, *left, negate, how, values@) && node.at == old(self).asking && old(self).fits(q, w, at)
                        && old(self).merged.is_of(whole)
                        implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                    assert(asker.fits(q, w, at));
                    assert(takes(how, values@) ==> !ored_box(q, whole, how, *left, values@));
                    lemma_answer_boxed(q, whole, node, *left, negate, how, values@);
                }
            }
            return r;
        };
        let null = any_null(values);
        let r = self.listed_answer(left, negate, ran, null, falsy, true);
        proof! {
            assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                is_node(node, *left, negate, how, values@) && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                assert(asker.fits(q, w, at));
                lemma_answer_listed(q, whole, node, *left, negate, how, values@, falsy);
            }
        }
        r
    }
}

verus! {

/// What a list of nothing but `null` answers of a computed text.
spec fn no_answer(q: Asked, of: Expr) -> Option<bool> {
    if mapped_in(q, of) {
        Some(false)
    } else {
        None
    }
}

/// That is what the meaning says.
proof fn lemma_answer_nothing(q: Asked, whole: Expr, node: Expr)
    requires
        node.says matches Says::Among { of, how, values, .. } && (how is Is || how is InFold)
            && lists_null(values@) && (forall|i: int|
            0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]))
            && !conditions::is_condition(*of) && !meaning::values::is_field(*of) && !(bare(
            q,
            *of,
        ).says is Field),
    ensures
        node.says matches Says::Among { of, negated, .. } && conditions::answer(q, whole, node)
            == turned_answer(no_answer(q, *of), negated),
{
    hide(script_like);
    let (of, how, values) = match node.says {
        Says::Among { of, how, values, .. } => (*of, how, values@),
        _ => arbitrary(),
    };
    let among = listed_literals(values);
    assert(takes(how, values));
    assert forall|i: int| 0 <= i < among.len() implies (#[trigger] among[i]) is Null by {
        assert(listed_null(values[i]));
    }
    lemma_rounded_texts(q, how, of, values);
    assert(!script_lists(q, how, of, among, true));
    assert(!script_lists(q, how, of, among, false));
    assert(among[0] is Null);
    assert(!false_of_null(how, among));
    lemma_answer_listing(q, whole, node);
}

/// What tells of the texts tells of the list.
proof fn lemma_asks_texts(
    r: Predicate,
    of: Term,
    zeros: Option<Term>,
    how: How,
    values: Seq<Expr>,
    texts: Seq<String>,
    constant: bool,
)
    requires
        !(how is In),
        takes(how, values),
        texts_of(listed_literals(values), text_views(texts)),
        tells_texts(r, of, how, text_views(texts), constant),
    ensures
        forall|kind: conditions::Kind|
            #![trigger rounded_all(kind, listed_literals(values))]
            asks_list(
                r,
                of,
                zeros,
                how,
                rounded_all(kind, listed_literals(values)),
                constant,
                false,
            ),
{
    hide(texts_found);
    let among = listed_literals(values);
    let views = text_views(texts);
    assert forall|kind: conditions::Kind|
        #![trigger rounded_all(kind, among)]
        asks_list(r, of, zeros, how, rounded_all(kind, among), constant, false) by {
        assert(rounded_all(kind, among) =~= among) by {
            assert forall|i: int| 0 <= i < among.len() implies rounded_to(kind, among[i])
                == #[trigger] among[i] by {
                assert(among[i] is Text || among[i] is Null);
            }
        }
        assert forall|q: Asked, x: Value, minus: bool| #[trigger]
            lists(q, how, among, constant, x, minus) == texts_found(q, how, x, views, constant) by {
            lemma_texts_found(q, how, x, among, views, constant);
        }
    }
}

/// Each value of a list is written where `predicate` read all of them.
proof fn lemma_all_read(
    how: How,
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
)
    requires
        read_from(values, literals, texts),
    ensures
        literals matches Some(all) ==> (forall|i: int|
            0 <= i < all@.len() ==> is_sound(#[trigger] all@[i])) && (forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            )),
        literals is Some && how is In ==> takes(how, values),
        texts is Some ==> literals is Some,
{
    if let Some(all) = literals {
        assert forall|i: int| 0 <= i < values.len() implies literal_in(#[trigger] values[i]) is Some
            || listed_null(values[i]) by {
            assert(is_sound(all@[i]));
        }
    }
}

/// What `of_constants` answers of one side.
proof fn lemma_one_constant(q: Asked, of: Seq<&Expr>, left: &Expr, null: bool, t: bool)
    requires
        of.len() == 1,
        of[0] == left,
        !names_a_field(*left),
    ensures
        constant_answer(q, of, null, t) == list_answer(q, *left, null, false, t),
        constant_answer(q, of, null, t) is None ==> null || constant(q, *left) is Missing,
{
    hide(constant);
    assert(there(constant(q, *left)) || constant(q, *left) is Missing) by {
        reveal(constant);
        lemma_written_there(*left);
    }
    assert(lacking(q, of, 0) == (constant(q, *left) is Missing));
    if some_lack(q, of) {
        let i = choose|i: int| 0 <= i < of.len() && #[trigger] lacking(q, of, i);
        assert(i == 0);
    }
}

proof fn lemma_written_there(of: Expr)
    ensures
        literal_in(of) matches Some(w) ==> w is Null || there(itself(w)),
{
}

} // verus!

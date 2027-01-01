//! Tests of texts, over terms already made: the string operators, a search of the
//! whole row, and regular expressions.
//!

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{
    compare, compared_with, lemma_compared_alone, on_texts, said, test,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{contains, ends as ends_in, fold, has_word, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case as MeansCase, Word as _};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::is_ascii_chars;

#[cfg(verus_keep_ghost)]
use super::compared::one_text;
use super::compared::{folds, has_run_time_list, settled};
use super::convert::{begins, converted, ends, on_row, text_of, texts_of, without_flag};
#[cfg(verus_keep_ghost)]
use super::found::{
    all_plain_texts, are_plain, finds, found_says, is_open_text, lemma_found, lemma_found_unsaid,
    lemma_plain_told, lemma_plain_written, writes_plain,
};
#[cfg(verus_keep_ghost)]
use super::found_alone::{lone_word, word_says};
#[cfg(verus_keep_ghost)]
use super::frame::known;
#[cfg(verus_keep_ghost)]
use super::listed::{are_texts, is_list};
use super::literal;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::finds::alone_by;
#[cfg(verus_keep_ghost)]
use super::meaning::texts::{
    Looked, ascii_text, cased, matches_regex, of_texts, on_text as on_text_may, text_of as text_in,
    text_operator,
};
#[cfg(verus_keep_ghost)]
use super::meaning::texts::{number_searched, star};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    anything_said, as_written, asks, converted as value_converted, read_constant, test_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, loose};
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_text};
use super::rows::{given, made};
#[cfg(verus_keep_ghost)]
use super::starred::{
    has_texts, is_row, is_told as told_column, is_told_row, is_word, lemma_star, of_plain,
    row_shaped,
};
#[cfg(verus_keep_ghost)]
use super::texts::flagged;
use super::types::Type;
use crate::called::in_simple_lower_case;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_has_text, lemma_simple, lowered_comes, simple_lower};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, compares, each, lemma_plain_options, lemma_test, plainly, put_in, says, says_term,
};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, may_be, not_of, only};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_text_worth;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::comes;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_worth_just;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{lemma_test_may_be, lemma_wider_may_be};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, nothing_own, tried, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_read, lemma_constant_worth};
use crate::words::{As, Case, Dialect, Elements, Quantor, Span as Whole, Truth, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_case::lemma_regex_flag_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, regex_matches};

/// A string operator, without the `!` or `not` that negates it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) enum TextOp {
    /// `==`.
    Equal,
    /// `=~` and `~`.
    Caseless,
    /// `contains`, and `like`, its old name; by exact case or not.
    Contains(bool),
    /// `startswith`.
    Prefix(bool),
    /// `endswith`.
    Suffix(bool),
    /// `has`, `hasprefix` and `hassuffix`: the part of a word it is.
    Word(WordPart, bool),
    /// `has_any` and `has_all`.
    Listed,
    /// `matches regex`.
    Regex,
}

/// The operator that a text is, `None` for one that is none. What it looks for and
/// whether it counts letter case is what the meaning says of the same name.
#[verus_spec(r =>
    ensures
        r == op_named(plain@),
        match r {
            Some(op) => is_looking(op) && plain@ != "~"@ ==> (text_operator(plain@) matches Some((looked, cs, negated))
                && !negated && looks(op, looked, cs)),
            None => true,
        },
)]
pub(super) fn text_op(plain: &str) -> Option<TextOp> {
    proof! { lemma_op_looks(plain@); }
    if plain == "==" {
        Some(TextOp::Equal)
    } else if plain == "=~" || plain == "~" {
        Some(TextOp::Caseless)
    } else if plain == "has_any" || plain == "has_all" {
        Some(TextOp::Listed)
    } else if plain == "matches regex" {
        Some(TextOp::Regex)
    } else if let Some(op) = contains_op(plain) {
        Some(op)
    } else if let Some(op) = end_op(plain) {
        Some(op)
    } else {
        word_op(plain)
    }
}

/// An operator without the `!` or `not` before it.
#[verus_spec(r =>
    ensures
        text_operator(written@) matches Some((looked, cs, negated)) ==> {
            &&& text_operator(r@) == Some((looked, cs, false))
            &&& op_named(r@) is Some
            &&& r@ != "~"@
            &&& negated == negated_as(written@)
        },
        written@ == "matches regex"@ ==> r@ == written@,
)]
fn unnegated(written: &str) -> &str {
    proof! {
        lemma_unnegated(written@);
        lemma_regex_name(written@);
    }
    if written == "!~" {
        "=~"
    } else if written == "!contains" || written == "notcontains" {
        "contains"
    } else if written == "notlike" {
        "like"
    } else if written == "!contains_cs" {
        "contains_cs"
    } else if written == "notcontainscs" {
        "containscs"
    } else if written == "notlikecs" {
        "likecs"
    } else if written == "!startswith" {
        "startswith"
    } else if written == "!startswith_cs" {
        "startswith_cs"
    } else if written == "!endswith" {
        "endswith"
    } else if written == "!endswith_cs" {
        "endswith_cs"
    } else if written == "!has" {
        "has"
    } else if written == "!has_cs" {
        "has_cs"
    } else if written == "!hasprefix" {
        "hasprefix"
    } else if written == "!hasprefix_cs" {
        "hasprefix_cs"
    } else if written == "!hassuffix" {
        "hassuffix"
    } else if written == "!hassuffix_cs" {
        "hassuffix_cs"
    } else {
        written
    }
}

/// The operator of texts that a written one is, without its `!` or `not`.
#[verus_spec(r =>
    ensures
        text_operator(written@) matches Some((looked, cs, negated)) ==> (r matches Some(op)
            && looks(op, looked, cs) && negated == negated_as(written@)),
        written@ == "matches regex"@ ==> r == Some(TextOp::Regex),
)]
pub(super) fn written_op(written: &str) -> Option<TextOp> {
    let plain = unnegated(written);
    proof! {
        lemma_op_looks(plain@);
        lemma_regex_name(plain@);
    }
    text_op(plain)
}

/// `contains` and its other names. `like` is an old name of `contains`: `*` and
/// `%` stand for themselves.
#[verus_spec(r =>
    ensures
        r == contains_named(plain@),
)]
fn contains_op(plain: &str) -> Option<TextOp> {
    if plain == "contains" || plain == "like" {
        Some(TextOp::Contains(false))
    } else if plain == "contains_cs" || plain == "containscs" || plain == "likecs" {
        Some(TextOp::Contains(true))
    } else {
        None
    }
}

/// `startswith` and `endswith`.
#[verus_spec(r =>
    ensures
        r == end_named(plain@),
)]
fn end_op(plain: &str) -> Option<TextOp> {
    if plain == "startswith" {
        Some(TextOp::Prefix(false))
    } else if plain == "startswith_cs" {
        Some(TextOp::Prefix(true))
    } else if plain == "endswith" {
        Some(TextOp::Suffix(false))
    } else if plain == "endswith_cs" {
        Some(TextOp::Suffix(true))
    } else {
        None
    }
}

/// `has`, `hasprefix` and `hassuffix`.
#[verus_spec(r =>
    ensures
        r == word_named(plain@),
)]
fn word_op(plain: &str) -> Option<TextOp> {
    if plain == "has" || plain == ":" {
        Some(TextOp::Word(WordPart::Whole, false))
    } else if plain == "has_cs" {
        Some(TextOp::Word(WordPart::Whole, true))
    } else if plain == "hasprefix" {
        Some(TextOp::Word(WordPart::Prefix, false))
    } else if plain == "hasprefix_cs" {
        Some(TextOp::Word(WordPart::Prefix, true))
    } else if plain == "hassuffix" {
        Some(TextOp::Word(WordPart::Suffix, false))
    } else if plain == "hassuffix_cs" {
        Some(TextOp::Word(WordPart::Suffix, true))
    } else {
        None
    }
}

/// Whether a string operator is written negated.
#[verus_spec(r =>
    ensures
        r == negated_as(written@),
)]
fn negates(written: &str) -> bool {
    begins(written, "!") || begins(written, "not")
}

/// A test of a text with a string operator, which `written` may negate.
///
/// What it gives is said of one needle that the query writes, beside a text:
/// [`said_of_text`] has where.
#[expect(
    clippy::too_many_lines,
    reason = "each way out of the function has its proof beside it"
)]
#[verus_spec(r =>
    requires
        plainly(tested.0.formal()),
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).0.formal()),
    ensures
        values@.len() == 1 && matching is Any ==> text_says(
            profile.says().rows,
            op,
            written@,
            tested,
            values@[0],
            r,
        ),
        op is Listed ==> found_says(profile.says().rows, written@, tested, values@, matching, r),
        op is Regex && values@.len() == 1 && values@[0].1 == Type::Str ==> pattern_says(
            profile.says().rows,
            tested,
            values@[0].0,
            r,
        ),
)]
pub(super) fn on_text(
    profile: &Profile,
    op: TextOp,
    written: &str,
    tested: (Term, Type),
    values: Vec<(Term, Type)>,
    matching: Quantor,
) -> Predicate {
    proof_decl! {
        let ghost x = tested.0;
        let ghost tl = tested.1;
        let ghost input = values@;
    }
    let negated = negates(written);
    let missing = if negated { Truth::True } else { Truth::False };
    let whole_row = on_row(&tested.0);
    // A dynamic value is a list of them, or else its text.
    let listed = matches!(op, TextOp::Listed) || ends(written, "in~");
    let run_time = has_run_time_list(&values);
    let values = as_texts(profile, values, listed);
    proof_decl! { let ghost texts = values@; }
    let Some((operator, searched)) = operator(profile, op, &values) else {
        let r = pattern(profile, tested, values, written);
        proof! {
            lemma_text_unsaid(profile.says().rows, op, written@, (x, tl), input, matching, r);
            if input.len() == 1 && input[0].1 == Type::Str {
                assert(texts[0] == input[0].0);
            }
        }
        return r;
    };
    // A dynamic null has no text to search, and is not a text without letters.
    let present = if matches!(tested.1, Type::Dyn) && searched && may_have_empty(&values) {
        Some(Predicate::present(tested.0.again()))
    } else {
        None
    };
    if whole_row {
        // Every row has the empty text in it.
        if searched && has_empty_one(&values) {
            let r = settled(profile, tested, values, !negated).written(written);
            proof! {
                lemma_row_unsaid(profile.says().rows, op, written@, (x, tl), input, matching, r);
                if op is Listed {
                    lemma_found_unsaid(profile.says().rows, written@, (x, tl), input, texts, matching, r);
                }
            }
            return r;
        }
        let r = in_row(tested.0, operator, values, negated).written(written);
        proof! {
            lemma_row_unsaid(profile.says().rows, op, written@, (x, tl), input, matching, r);
            if op is Listed {
                lemma_found_unsaid(profile.says().rows, written@, (x, tl), input, texts, matching, r);
            }
        }
        return r;
    }
    // A needle that the query writes and that is not of ASCII: Kusto makes both texts
    // small, each letter by its simple lower case, and compares them as they are.
    if let Some(exact) = lowered_operator(op, &values) {
        proof_decl! { let ghost exact_op = exact; }
        proof_decl! { let ghost here = present; }
        let term = tested_text(profile, op, tested, searched, &values);
        proof_decl! { let ghost read = term; }
        let small = in_simple_lower_case(term);
        proof_decl! { let ghost small_read = small; }
        let wanted = in_simple_lower_case(only_term(values));
        proof_decl! { let ghost small_wanted = wanted; }
        let first = Predicate::test(small, exact, one_term(wanted), missing);
        proof_decl! { let ghost a1 = first.formal(); }
        let second = first.matching(matching);
        proof_decl! { let ghost a2 = second.formal(); }
        let test = second.written(written);
        proof_decl! { let ghost a3 = test.formal(); }
        let r = with_present(present, negated, joined(negated, test, None));
        proof! {
            reveal(text_says);
            if values_len_one(input, matching) {
                assert forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
                    #![trigger asks(q, w, at), worth_any(w, x, at, a), needle(w, input[0].0, at, s)]
                    q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, x, at, a) && needle(w, input[0].0, at, s)
                        && said_of_text(q, op, written@, a, (x, tl), input[0], s)
                    implies may_be(w, r, at, on_text_may(q, written@, a, tl, just(Value::Str(s)), input[0].1, Some(Value::Str(s)))) by {
                    let (looked, cs, neg) = text_operator(written@)->0;
                    assert(texts[0] == input[0].0);
                    assert(texts =~= seq![input[0].0]);
                    assert(one_text(texts, s));
                    assert(here is None);
                    assert(!is_ascii_chars(s));
                    let c = constant_in(x);
                    let b1 = value_converted(q, a, tl, Type::Str);
                    assert(as_written(b1, tl, Type::Str, c) == b1);
                    assert(worth_any(w, read, at, b1));
                    assert(worth_any(w, small_read, at, lowered_comes(w.env, b1)));
                    assert(worth_any(w, small_wanted, at, lowered_comes(w.env, just(Value::Str(s)))));
                    let miss = if neg { Truth::True } else { Truth::False };
                    assert(!cs);
                    let means_how = means_of(exact);
                    lemma_exact_looks(op, exact, looked);
                    assert(!ascii_text(s)) by {
                        assert(!is_ascii_chars(s));
                    }
                    let tested_may = lowered_comes(w.env, b1);
                    let wanted_may = lowered_comes(w.env, just(Value::Str(s)));
                    lemma_text_sides(w, r, small_read, small_wanted, a1, a2, a3, exact, means_how, MeansCase::Exact, miss, neg, at, tested_may, wanted_may);
                    lemma_lowered_close(q, written@, a, tl, s, looked, neg, means_how, miss);
                    lemma_wider_may_be(
                        w,
                        r,
                        at,
                        tried(w.env, w.module.tokenizers, text_shape(means_how, MeansCase::Exact, miss, neg), tested_may, seq![wanted_may]),
                        on_text_may(q, written@, a, tl, just(Value::Str(s)), input[0].1, Some(Value::Str(s))),
                    );
                }
            }
        }
        return r;
    }
    proof! {
        assert(values@ == texts);
    }
    proof_decl! { let ghost how = operator; }
    let emptied = if matches!(operator, Op::Word(..)) {
        emptied(values, matching, missing)
    } else {
        Emptied::Left(values, None)
    };
    let (values, or_empty) = match emptied {
        Emptied::Settled(values) => {
            let test = settled(profile, tested, values, !negated);
            let r = with_present(present, negated, test.written(written));
            proof! {
                lemma_settled_unsaid(profile.says().rows, op, written@, (x, tl), input, texts, matching, r);
                if op is Listed {
                    lemma_found_unsaid(profile.says().rows, written@, (x, tl), input, texts, matching, r);
                }
            }
            return r;
        }
        Emptied::Left(values, or_empty) => (values, or_empty),
    };
    let term = tested_text(profile, op, tested, searched, &values);
    proof_decl! {
        let ghost read = term;
        let ghost needles = values@;
        let ghost open = or_empty;
        let ghost here = present;
    }
    let first = Predicate::test(term, operator, values, missing);
    proof_decl! { let ghost a1 = first.formal(); }
    let second = first.matching(matching);
    // A list made at run time has the elements of any type: each is read as a
    // text, as the tested value is.
    let second = if run_time {
        second.converted(As::Str)
    } else {
        second
    };
    proof_decl! { let ghost a2 = second.formal(); }
    let test = second.written(written);
    proof_decl! { let ghost a3 = test.formal(); }
    let r = with_present(present, negated, joined(negated, test, or_empty));
    proof! {
        if op is Listed {
            lemma_searched(profile.says().rows, op, written@, (x, tl), input, texts, read, needles, matching, how, here, open, a1, a2, a3, run_time, r);
        }
        reveal(text_says);
        if values_len_one(input, matching) {
            assert forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
                #![trigger asks(q, w, at), worth_any(w, x, at, a), needle(w, input[0].0, at, s)]
                q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, x, at, a) && needle(w, input[0].0, at, s)
                    && said_of_text(q, op, written@, a, (x, tl), input[0], s)
                implies may_be(w, r, at, on_text_may(q, written@, a, tl, just(Value::Str(s)), input[0].1, Some(Value::Str(s)))) by {
                let (looked, cs, neg) = text_operator(written@)->0;
                assert(!loose(input[0].1));
                assert(!run_time);
                assert(texts[0] == input[0].0);
                assert(texts =~= seq![input[0].0]);
                assert(one_text(texts, s));
                if !cs {
                    assert(is_inexact(op));
                    assert(is_ascii_chars(s));
                }
                assert(needles =~= seq![input[0].0]);
                assert(here is None && open is None);
                let c = constant_in(x);
                let b1 = value_converted(q, a, tl, Type::Str);
                assert(as_written(b1, tl, Type::Str, c) == b1);
                assert(worth_any(w, read, at, b1));
                let case = if cs { MeansCase::Exact } else { MeansCase::Ascii };
                let miss = if neg { Truth::True } else { Truth::False };
                let means_how = means_of(how);
                lemma_text_sides(w, r, read, input[0].0, a1, a2, a3, how, means_how, case, miss, neg, at, b1, just(Value::Str(s)));
                lemma_text_close(q, written@, a, tl, s, looked, cs, neg, means_how, case, miss);
                lemma_wider_may_be(
                    w,
                    r,
                    at,
                    tried(w.env, w.module.tokenizers, text_shape(means_how, case, miss, neg), b1, seq![just(Value::Str(s))]),
                    on_text_may(q, written@, a, tl, just(Value::Str(s)), input[0].1, Some(Value::Str(s))),
                );
            }
        }
    }
    r
}

/// [`on_text`] of the row and one value: the same test, said of the row.
#[verus_spec(r =>
    requires
        plainly(tested.0.formal()),
        get(tested.0.formal(), "row"@) is Some,
        values@.len() == 1,
        plainly(values@[0].0.formal()),
    ensures
        text_says(profile.says().rows, op, written@, tested, values@[0], r),
        is_row(tested.0) ==> row_says(
            profile.says().rows,
            op,
            written@,
            tested.0,
            values@[0],
            r,
        ),
)]
pub(super) fn row_text(
    profile: &Profile,
    op: TextOp,
    written: &str,
    tested: (Term, Type),
    values: Vec<(Term, Type)>,
) -> Predicate {
    proof_decl! {
        let ghost x = tested.0;
        let ghost tl = tested.1;
        let ghost input = values@;
        let ghost rows = profile.says().rows;
    }
    let negated = negates(written);
    let listed = matches!(op, TextOp::Listed) || ends(written, "in~");
    let values = as_texts(profile, values, listed);
    proof_decl! { let ghost texts = values@; }
    let Some((operator, searched)) = operator(profile, op, &values) else {
        let r = pattern(profile, tested, values, written);
        proof! {
            lemma_text_unsaid(rows, op, written@, (x, tl), input, Quantor::Any, r);
            lemma_row_said(rows, op, written@, x, input[0], r);
        }
        return r;
    };
    // Every row has the empty text in it.
    if searched && has_empty_one(&values) {
        let r = settled(profile, tested, values, !negated).written(written);
        proof! {
            lemma_row_unsaid(rows, op, written@, (x, tl), input, Quantor::Any, r);
            assert forall|s: Text| is_word(written@, s) && looks_as(op, written@) && input[0].1 == Type::Str
                && #[trigger] constant_in(input[0].0) == Some(Value::Str(s)) implies row_finds(
                rows,
                written@,
                input[0].0,
                r,
            ) by {
                assert(texts[0] == input[0].0);
                assert(one_text(texts, s));
            }
            lemma_row_said(rows, op, written@, x, input[0], r);
        }
        return r;
    }
    proof_decl! { let ghost needles = values@; }
    let r = searched_row(tested.0, op, operator, searched, values, written, negated);
    proof! {
        lemma_row_unsaid(rows, op, written@, (x, tl), input, Quantor::Any, r);
        if is_row(x) && input[0].1 == Type::Str {
            assert(needles =~= seq![input[0].0]);
            assert(row_says(rows, op, written@, x, input[0], r));
        } else if is_row(x) {
            lemma_row_said(rows, op, written@, x, input[0], r);
        }
    }
    r
}

/// The test of the row by a string operator.
#[verus_spec(r =>
    requires
        plainly(row.formal()),
        negated == negated_as(written@),
        operator_as(op, values@, how, searched),
    ensures
        forall|rows: RowsSay, value: (Term, Type)|
            values@ == seq![value.0] && is_row(row) ==> #[trigger] row_says(
                rows,
                op,
                written@,
                row,
                value,
                r,
            ),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proof reads the operator")
)]
fn searched_row(
    row: Term,
    op: TextOp,
    how: Op,
    searched: bool,
    values: Vec<Term>,
    written: &str,
    negated: bool,
) -> Predicate {
    proof_decl! { let ghost (x, needles) = (row, values@); }
    let test = in_row(row, how, values, negated);
    proof_decl! { let ghost shaped = test.formal(); }
    let r = test.written(written);
    proof! {
        assert forall|rows: RowsSay, value: (Term, Type)| needles == seq![value.0] && is_row(x) implies #[trigger] row_says(
            rows,
            op,
            written@,
            x,
            value,
            r,
        ) by {
            assert forall|s: Text| is_word(written@, s) && looks_as(op, written@) && value.1 == Type::Str
                && #[trigger] constant_in(value.0) == Some(Value::Str(s)) implies row_finds(
                rows,
                written@,
                value.0,
                r,
            ) by {
                assert(needles[0] == value.0);
                assert(one_text(needles, s));
                lemma_text_constant(value.0, s);
                assert(row_shaped(x, how, needles, negated, shaped));
                lemma_row_finds(rows, op, written@, x, value.0, s, how, searched, shaped, r);
            }
            lemma_row_said(rows, op, written@, x, value, r);
        }
    }
    r
}

/// `has_all` of values of which some are lists made at run time: each value is
/// found on its own, and a list that has nothing in it is found by every text.
// unproved(pending #5243): a list of nothing is true of any text.
pub(super) fn all_found(
    profile: &Profile,
    op: TextOp,
    written: &str,
    tested: &(Term, Type),
    values: Vec<(Term, Type)>,
) -> Predicate {
    let mut parts = Vec::with_capacity(values.len());
    for (value, ty) in values {
        let run_time = ty.is_loose() && value.as_constant().is_none();
        let nothing = Predicate::test(
            Term::call("to_json", vec![value.again()]),
            Op::Eq(None),
            vec![Term::text("[]")],
            Truth::False,
        );
        let found = on_text(
            profile,
            op,
            written,
            (tested.0.again(), tested.1),
            vec![(value, ty)],
            Quantor::All,
        );
        parts.push(if run_time {
            Predicate::some_of(vec![found, nothing])
        } else {
            found
        });
    }
    Predicate::all(parts)
}

/// The values as texts; a list stays a list, and one of no known type stays.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).0.formal()),
    ensures
        r@.len() == values@.len(),
        forall|i: int| 0 <= i < r@.len() ==> plainly((#[trigger] r@[i]).formal()),
        forall|i: int| 0 <= i < r@.len() && (values@[i].1 == Type::Str || listed && loose(values@[i].1)) ==> #[trigger] r@[i] == values@[i].0,
)]
fn as_texts(profile: &Profile, values: Vec<(Term, Type)>, listed: bool) -> Vec<Term> {
    let mut texts: Vec<Term> = Vec::with_capacity(values.len());
    proof_decl! { let ghost all = values@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            forall|i: int| 0 <= i < all.len() ==> plainly((#[trigger] all[i]).0.formal()),
            texts@.len() == iter.index(),
            forall|i: int| 0 <= i < texts@.len() ==> plainly((#[trigger] texts@[i]).formal()),
            forall|i: int| 0 <= i < texts@.len() && (all[i].1 == Type::Str || listed && loose(all[i].1)) ==> #[trigger] texts@[i] == all[i].0,
    ))]
    for (value, ty) in values {
        proof! { assert((value, ty) == all[iter.index() as int]); }
        // `converted` gives a text as it is.
        texts.push(
            if matches!(ty, Type::Str | Type::Unknown) || (listed && ty.is_loose()) {
                value
            } else {
                converted(profile, value, ty, Type::Str)
            },
        );
    }
    texts
}

/// How a test by a string operator compares, and whether it searches its text.
/// `None` for a regular expression.
#[verus_spec(r =>
    ensures
        r is None <==> op is Regex,
        r matches Some((of, searched)) ==> operator_as(op, values@, of, searched),
)]
fn operator(profile: &Profile, op: TextOp, values: &[Term]) -> Option<(Op, bool)> {
    Some(match op {
        TextOp::Equal => (Op::Eq(None), false),
        TextOp::Caseless => (Op::Eq(Some(folding(profile, values, false))), false),
        TextOp::Contains(exact) => (Op::Contains(folding(profile, values, exact)), true),
        TextOp::Prefix(exact) => (Op::Prefix(folding(profile, values, exact)), false),
        TextOp::Suffix(exact) => (Op::Suffix(folding(profile, values, exact)), false),
        TextOp::Word(part, exact) => (by_words(folding(profile, values, exact), part), true),
        TextOp::Listed => {
            let case = folding(profile, values, false);
            (by_words(case, WordPart::Whole), true)
        }
        TextOp::Regex => return None,
    })
}

/// The only value of a list of one.
#[verus_spec(r =>
    requires
        values@.len() == 1,
    ensures
        r == values@[0],
)]
fn only_term(mut values: Vec<Term>) -> Term {
    values.remove(0)
}

/// A list of one value.
#[verus_spec(r =>
    ensures
        r@ == seq![of],
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn one_term(of: Term) -> Vec<Term> {
    let mut all = Vec::new();
    all.push(of);
    all
}

/// The operator that compares two texts made small, where the needle that the
/// query writes is not of ASCII and the operator ignores letter case.
#[verus_spec(r =>
    ensures
        r is Some ==> values@.len() == 1 && is_inexact(op) && forall|s: Text| #[trigger]
            one_text(values@, s) ==> !is_ascii_chars(s),
        r is None ==> (values@.len() == 1 && is_inexact(op) ==> forall|s: Text| #[trigger]
            one_text(values@, s) ==> is_ascii_chars(s)),
        r matches Some(of) ==> exact_as(op, of),
)]
#[expect(
    clippy::question_mark,
    reason = "a proof stands in the branch that returns"
)]
fn lowered_operator(op: TextOp, values: &[Term]) -> Option<Op> {
    if values.len() != 1 {
        return None;
    }
    let Some(text) = text_of(&values[0]) else {
        proof! {
            assert forall|s: Text| #[trigger] one_text(values@, s) implies is_ascii_chars(s) by {
                lemma_text_constant(values@[0], s);
            }
        }
        return None;
    };
    if text.is_ascii() {
        proof! {
            assert forall|s: Text| #[trigger] one_text(values@, s) implies is_ascii_chars(s) by {
                lemma_text_constant(values@[0], s);
                assert(s == text@);
            }
        }
        return None;
    }
    let exact = Choice::of(Case::Exact);
    let made = match op {
        TextOp::Caseless => Op::Eq(Some(exact)),
        TextOp::Contains(false) => Op::Contains(exact),
        TextOp::Prefix(false) => Op::Prefix(exact),
        TextOp::Suffix(false) => Op::Suffix(exact),
        TextOp::Word(part, false) => by_words(exact, part),
        _ => return None,
    };
    proof! {
        assert forall|s: Text| #[trigger] one_text(values@, s) implies !is_ascii_chars(s) by {
            lemma_text_constant(values@[0], s);
            assert(s == text@);
        }
    }
    Some(made)
}

/// The letter case of a test.
#[verus_spec(r =>
    ensures
        case_of(values@, r, exact),
)]
fn folding(profile: &Profile, values: &[Term], exact: bool) -> Choice<Case> {
    if exact {
        Choice::of(Case::Exact)
    } else {
        folds(profile, values)
    }
}

/// A test of a word of a text.
#[verus_spec(r =>
    ensures
        r matches Op::Word(of, tokenizer, in_it) && of == case && in_it == part
            && tokenizer.formal() == formal::Json::Str("letters_digits"@),
)]
fn by_words(case: Choice<Case>, part: WordPart) -> Op {
    Op::Word(case, Choice::of("letters_digits"), part)
}

/// Whether a value is, or has among its texts, the empty one; `None` where its
/// texts are not known.
#[verus_spec(r =>
    ensures
        constant_in(*of) matches Some(Value::Str(s)) ==> r == Some(s.len() == 0),
        writes_plain(constant_in(*of)) ==> r == Some(false),
)]
fn has_empty(of: &Term) -> Option<bool> {
    let texts = texts_of(of)?;
    proof! { lemma_plain_told(constant_in(*of), texts@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            constant_in(*of) matches Some(Value::Str(s)) ==> texts@.len() == 1 && texts@[0]@ == s,
            constant_in(*of) matches Some(Value::Str(s)) ==> (i > 0 ==> s.len() != 0),
            writes_plain(constant_in(*of)) ==> texts@.len() > 0 && forall|k: int| 0 <= k < texts@.len() ==> (#[trigger] texts@[k])@.len() > 0,
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if texts[i].is_empty() {
            return Some(true);
        }
        i += 1;
    }
    Some(false)
}

/// Whether a value's texts are known, and each is empty.
#[verus_spec(r =>
    ensures
        constant_in(*of) matches Some(Value::Str(s)) ==> r == (s.len() == 0),
        writes_plain(constant_in(*of)) ==> !r,
)]
fn only_empty(of: &Term) -> bool {
    let Some(texts) = texts_of(of) else {
        return false;
    };
    proof! { lemma_plain_told(constant_in(*of), texts@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            constant_in(*of) matches Some(Value::Str(s)) ==> texts@.len() == 1 && texts@[0]@ == s,
            forall|k: int| 0 <= k < i ==> (#[trigger] texts@[k])@.len() == 0,
            writes_plain(constant_in(*of)) ==> texts@.len() > 0 && forall|k: int| 0 <= k < texts@.len() ==> (#[trigger] texts@[k])@.len() > 0,
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if !texts[i].is_empty() {
            return false;
        }
        i += 1;
    }
    proof! {
        if writes_plain(constant_in(*of)) {
            assert(texts@[0]@.len() == 0);
        }
    }
    true
}

/// Whether some value is known to have the empty text.
#[verus_spec(r =>
    ensures
        forall|s: Text| #[trigger] one_text(values@, s) ==> r == (s.len() == 0),
        all_plain_texts(values@) ==> !r,
)]
fn has_empty_one(values: &[Term]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|s: Text| #[trigger] one_text(values@, s) && i > 0 ==> s.len() != 0,
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if matches!(has_empty(&values[i]), Some(true)) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some value may have the empty text.
// unproved(no-decision): it asks `has_empty` of each value.
#[verus_verify]
fn may_have_empty(values: &[Term]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if !matches!(has_empty(&values[i]), Some(false)) {
            return true;
        }
        i += 1;
    }
    false
}

/// What the empty text makes of a test by words: every text has it as a word.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
enum Emptied {
    /// No text can change what the test gives; these are still read.
    Settled(Vec<Term>),
    /// The values to test, and the test that one not known yet is empty.
    Left(Vec<Term>, Option<Predicate>),
}

/// See [`Emptied`].
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).formal()),
    ensures
        r matches Emptied::Settled(of) ==> forall|i: int| 0 <= i < of@.len() ==> plainly((#[trigger] of@[i]).formal()),
        matching is Any ==> (r matches Emptied::Settled(of) ==> of@ == values@ && forall|s: Text| #[trigger] one_text(values@, s) ==> s.len() == 0),
        matching is Any && (exists|s: Text| #[trigger] one_text(values@, s) && s.len() > 0) ==> (r matches Emptied::Left(left, open)
            && left@ == values@ && open is None),
        all_plain_texts(values@) && values@.len() > 0 ==> (r matches Emptied::Left(left, open)
            && left@ == values@ && open is None),
)]
fn emptied(values: Vec<Term>, matching: Quantor, missing: Truth) -> Emptied {
    match matching {
        Quantor::All => {
            let left = not_only_empty(values);
            if left.is_empty() {
                Emptied::Settled(left)
            } else {
                Emptied::Left(left, None)
            }
        }
        Quantor::Any => {
            if has_empty_one(&values) {
                return Emptied::Settled(values);
            }
            let open = not_known(&values);
            let or_empty = if open.is_empty() {
                None
            } else {
                Some(Predicate::test(Term::text(""), Op::Eq(None), open, missing))
            };
            Emptied::Left(values, or_empty)
        }
    }
}

/// The values that have a text that is not empty, or one not known.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).formal()),
    ensures
        forall|i: int| 0 <= i < r@.len() ==> plainly((#[trigger] r@[i]).formal()),
        all_plain_texts(values@) ==> r@ == values@,
)]
fn not_only_empty(values: Vec<Term>) -> Vec<Term> {
    let mut left: Vec<Term> = Vec::with_capacity(values.len());
    proof_decl! { let ghost all = values@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            forall|i: int| 0 <= i < all.len() ==> plainly((#[trigger] all[i]).formal()),
            forall|i: int| 0 <= i < left@.len() ==> plainly((#[trigger] left@[i]).formal()),
            all_plain_texts(all) ==> left@ == all.take(iter.index() as int),
    ))]
    for value in values {
        proof! { assert(value == all[iter.index() as int]); }
        proof! {
            if all_plain_texts(all) {
                assert(constant_in(all[iter.index() as int]) is Some);
                assert(all.take(iter.index() as int).push(value) =~= all.take(iter.index() + 1));
            }
        }
        if !only_empty(&value) {
            left.push(value);
        }
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    left
}

/// The values whose texts are not known.
#[verus_spec(r =>
    ensures
        forall|s: Text| #[trigger] one_text(values@, s) ==> r@.len() == 0,
        all_plain_texts(values@) ==> r@.len() == 0,
)]
fn not_known(values: &[Term]) -> Vec<Term> {
    let mut open: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|s: Text| #[trigger] one_text(values@, s) ==> open@.len() == 0,
            all_plain_texts(values@) ==> open@.len() == 0,
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if has_empty(&values[i]).is_none() {
            open.push(values[i].again());
        }
        i += 1;
    }
    open
}

/// The text that a test reads. A search of a dynamic value does not see a
/// fraction in it.
#[verus_spec(r =>
    requires
        plainly(tested.0.formal()),
    ensures
        !loose(tested.1) ==> forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, tested.0, at, may)
                ==> worth_any(w, r, at, as_written(value_converted(q, may, tested.1, Type::Str), tested.1, Type::Str, constant_in(tested.0))),
)]
fn tested_text(
    profile: &Profile,
    op: TextOp,
    tested: (Term, Type),
    searched: bool,
    values: &[Term],
) -> Term {
    let (term, ty) = tested;
    if ty.is_loose() && searched {
        // `has_cs` and its like read the JSON, the others each text in it.
        let json = matches!(op, TextOp::Word(_, true));
        let row = match seen(values, json) {
            Seen::Any if json => "dynamic::search",
            Seen::Any => "dynamic::search::each",
            Seen::Number => "dynamic::search::number",
            Seen::Unsure => "dynamic::search::other",
        };
        made(profile, "conversion", row, vec![given(term)])
    } else {
        converted(profile, term, ty, Type::Str)
    }
}

/// What of a dynamic value answers a search for some texts.
#[verus_verify]
#[derive(Clone, Copy)]
enum Seen {
    /// The text that a module makes of it, whatever it holds.
    Any,
    /// The same, but of one that holds a number with a fraction.
    Number,
    /// Nobody knows.
    Unsure,
}

/// What answers a search for all of the values, in the JSON as it is written or in
/// each text of it.
// unproved(pending #5243): a search of a loose value is said of nothing yet.
#[verus_verify]
fn seen(values: &[Term], json: bool) -> Seen {
    let mut of = Seen::Any;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        let Some(texts) = texts_of(&values[i]) else {
            return Seen::Unsure;
        };
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= texts@.len(),
            decreases texts@.len() - n,
        ))]
        while n < texts.len() {
            match text_seen(texts[n], json) {
                Seen::Any => {}
                Seen::Number => of = Seen::Number,
                Seen::Unsure => return Seen::Unsure,
            }
            n += 1;
        }
        i += 1;
    }
    of
}

/// [`seen`] of one text. What the JSON of a list or a bag puts between its texts
/// is in none of them, and Kusto finds `true` and `false` only whole.
// unproved(library): it asks std whether a text is in another.
// Trusted: claims nothing.
#[verus_verify(external_body)]
fn text_seen(text: &str, json: bool) -> Seen {
    let lower = text.to_ascii_lowercase();
    let part_of = |word: &str| lower != word && word.contains(&lower);
    let plain = !text.starts_with(':')
        && text
            .bytes()
            .all(|b| matches!(b, b' '..=b'~') && !b"\"\\{}[],".contains(&b));
    let number = lower
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'.' | b'e' | b'+' | b'-'))
        && lower.matches('.').count() < 2;
    if !plain || part_of("true") || part_of("false") || json && (number || "null".contains(&lower))
    {
        Seen::Unsure
    } else if number {
        Seen::Number
    } else {
        Seen::Any
    }
}

/// The test, negated where the operator is, with the test of an empty value.
#[verus_spec(r =>
    ensures
        or_empty is None ==> (if negated {
            put_in(test.formal(), "negated"@, formal::Json::Bool(true), r.formal())
        } else {
            r == test
        }),
)]
fn joined(negated: bool, test: Predicate, or_empty: Option<Predicate>) -> Predicate {
    match or_empty {
        Some(empty) if negated => Predicate::all(vec![test.negated(), empty.negated()]),
        Some(empty) => Predicate::some_of(vec![test, empty]),
        None if negated => test.negated(),
        None => test,
    }
}

/// The test, which a missing value does not meet where it has to be there.
#[verus_spec(r =>
    ensures
        present is None ==> r == test,
)]
fn with_present(present: Option<Predicate>, negated: bool, test: Predicate) -> Predicate {
    match present {
        Some(present) if negated => Predicate::some_of(vec![Predicate::not(present), test]),
        Some(present) => Predicate::all(vec![present, test]),
        None => test,
    }
}

/// A search of every column for one of `values`: a text is searched, and a number
/// is found by the text that reads as it, never by a part of its digits (measured:
/// `* contains "462"` does not find the number 4625). A number inside a dynamic
/// value is taken as any other, though Kusto searches the text of that one.
#[verus_spec(r =>
    requires
        plainly(row.formal()),
    ensures
        forall|s: Text|
            values@.len() == 1 && s.len() > 0 && #[trigger] constant_in(values@[0]) == Some(
                Value::Str(s),
            ) && number_searched(s) is None ==> row_shaped(row, op, values@, negated, r.formal()),
)]
fn in_row(row: Term, op: Op, values: Vec<Term>, negated: bool) -> Predicate {
    proof! {
        assert forall|s: Text| values@.len() == 1 && #[trigger] constant_in(values@[0]) == Some(
            Value::Str(s),
        ) implies constant_text(values@[0]) == Some(s) by {
            lemma_text_constant(values@[0], s);
        }
    }
    let Some(numbers) = numbers_in(&values) else {
        // A text that the query computes: nobody knows yet if it reads as a number.
        return row_test(row, op, values, negated).converted(As::Str);
    };
    if numbers.is_empty() {
        return row_test(row, op, values, negated);
    }
    let by_number = row_test(row.again(), Op::Eq(None), numbers, negated);
    let by_text = row_test(row, op, values, negated);
    if negated {
        Predicate::all(vec![by_text, by_number])
    } else {
        Predicate::some_of(vec![by_text, by_number])
    }
}

/// The numbers that the texts read as; `None` where a value is no constant text.
#[verus_spec(r =>
    ensures
        r is None ==> exists|i: int| 0 <= i < values@.len() && constant_text((#[trigger] values@[i])) is None,
        (forall|i: int| 0 <= i < values@.len() ==> constant_text((#[trigger] values@[i])) is Some) ==> r is Some,
        forall|s: Text|
            values@.len() == 1 && #[trigger] constant_text(values@[0]) == Some(s) && number_searched(s)
                is None ==> (r matches Some(of) && of@.len() == 0),
)]
fn numbers_in(values: &[Term]) -> Option<Vec<Term>> {
    let mut numbers = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|k: int| 0 <= k < i ==> constant_text((#[trigger] values@[k])) is Some,
            forall|s: Text|
                values@.len() == 1 && #[trigger] constant_text(values@[0]) == Some(s) && number_searched(s)
                    is None ==> numbers@.len() == 0,
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if let Some(number) = literal::searched(text_of(&values[i])?) {
            numbers.push(Term::constant(number));
        }
        i += 1;
    }
    Some(numbers)
}

/// A test of any column of the row.
#[verus_verify]
#[verus_spec(r =>
    ensures
        row_shaped(row, op, values@, negated, r.formal()),
)]
fn row_test(row: Term, op: Op, values: Vec<Term>, negated: bool) -> Predicate {
    proof_decl! { let ghost (x, how, needles) = (row, op, values@); }
    let missing = if negated { Truth::True } else { Truth::False };
    let first = Predicate::test(row, op, values, missing);
    proof_decl! { let ghost a1 = first.formal(); }
    let test = first.elements(Elements::Any);
    proof_decl! { let ghost a2 = test.formal(); }
    let r = if negated { test.negated() } else { test };
    proof! {
        assert(compares(a1, x.formal(), how, each(needles), missing.formal()));
        assert(put_in(a1, "elements"@, Elements::Any.formal(), a2));
        assert(row_shaped(x, how, needles, negated, r.formal()));
    }
    r
}

/// A text without the `*` at its ends.
fn unstarred(text: &str) -> &str {
    text.trim_matches('*')
}

/// Whether a text has a `*`.
fn has_star(text: &str) -> bool {
    text.contains('*')
}

/// A text a `search` looks for in every column: a whole word, or with `*` at an
/// end the start or the end of one.
// unproved(pending #5243): a search of the row is said of nothing yet.
pub(super) fn anywhere(
    profile: &Profile,
    text: &str,
    exact: bool,
    columns: &[(String, Type)],
    open: bool,
    side: Option<&'static str>,
) -> Predicate {
    let (from, to) = (begins(text, "*"), ends(text, "*") && text.len() > 1);
    let inner = unstarred(text);
    if inner.is_empty() {
        return Predicate::literal(Truth::True);
    }
    if has_star(inner) {
        let args = vec![Argument::Of(Term::text(text)), Argument::Row];
        let of = Boxed::new("search", Why::Unsupported, args);
        return Predicate::truth(Term::boxed(of));
    }
    let (op, written) = searched_as(from, to, exact);
    let values = vec![(Term::text(inner), Type::Str)];
    let row = (Term::row(), Type::Dyn);
    starred(profile, op, written, row, (columns, open, side), values)
}

/// Whether a test of the whole row finds what a search of these columns does, and no other.
#[verus_spec(r =>
    ensures
        r == is_told_row(known(columns@), open),
)]
pub(super) fn is_told(columns: &[(String, Type)], open: bool) -> bool {
    if open {
        return false;
    }
    let (mut i, mut texts) = (0, false);
    proof_decl! { let ghost all = known(columns@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            all == known(columns@),
            texts == exists|k: int| 0 <= k < i && (#[trigger] all[k]).1 is Str,
            forall|k: int| 0 <= k < i ==> told_column((#[trigger] all[k]).0, all[k].1),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let (name, ty) = &columns[i];
        proof! { assert(all[i as int] == (name@, *ty)); }
        if matches!(ty, Type::Guid | Type::Dyn | Type::Unknown) || begins(name, "$") {
            proof! { assert(!told_column(all[i as int].0, all[i as int].1)); }
            return false;
        }
        texts = texts || matches!(ty, Type::Str);
        i += 1;
    }
    texts
}

/// `* op value`, of a row of these columns, which may have others where `open`
/// says: the test of any of them, and its negation for a negated operator. Kusto
/// asks a text of a `string` column, a number of a number column, and of a
/// `dynamic` one what the operator gives of it by name; it never finds a `bool`,
/// a `datetime`, a `timespan` or a `guid`. A negated test is false where no
/// column can have the value at all. `row` is the whole row as a term.
// unproved(pending #5243): a search of the row is said of nothing yet.
pub(super) fn starred(
    profile: &Profile,
    op: TextOp,
    written: &str,
    row: (Term, Type),
    (columns, open, side): (&[(String, Type)], bool, Option<&'static str>),
    values: Vec<(Term, Type)>,
) -> Predicate {
    if is_told(columns, open) {
        return row_text(profile, op, written, row, values);
    }
    let again = |values: &[(Term, Type)]| -> Vec<(Term, Type)> {
        values.iter().map(|(v, ty)| (v.again(), *ty)).collect()
    };
    let by_name = |name: &str, ty: Type| {
        let column = (Term::field(name, side), ty);
        on_text(profile, op, written, column, again(&values), Quantor::Any)
    };
    if open {
        return of_untyped(profile, op, written, again(&values));
    }
    let mut parts = of_typed(profile, op, written, columns, side, again(&values));
    for (name, ty) in columns {
        if ty.is_loose() {
            parts.push(by_name(name, *ty));
        }
    }
    if parts.len() > 1 {
        if negates(written) {
            Predicate::all(parts)
        } else {
            Predicate::some_of(parts)
        }
    } else {
        parts
            .pop()
            .unwrap_or_else(|| Predicate::literal(Truth::False))
    }
}

/// [`starred`] of a row whose columns nobody gives: what each of them is, its
/// value has to say. A text, a list and a bag are asked as a column of no known
/// type, a number as a number column, and nothing else is found. A `guid` is a
/// text here, and so is what Kusto keeps as a time.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn of_untyped(
    profile: &Profile,
    op: TextOp,
    written: &str,
    values: Vec<(Term, Type)>,
) -> Predicate {
    const COLUMN: &str = "column";
    let plain = written
        .strip_prefix('!')
        .or_else(|| written.strip_prefix("not"))
        .map_or(written, str::trim_start);
    let of_type = |names: &[&str]| {
        let kind = Term::call("type_of", vec![Term::element(COLUMN)]);
        let names = names.iter().map(|name| Term::text(name)).collect();
        Predicate::test(kind, Op::Eq(None), names, Truth::False)
    };
    let texts = as_texts(
        profile,
        values.iter().map(|(v, ty)| (v.again(), *ty)).collect(),
        false,
    );
    let searched = on_text(
        profile,
        op,
        plain,
        (Term::element(COLUMN), Type::Unknown),
        values,
        Quantor::Any,
    );
    // The cases in order, so that no number asks what a search reads in a text.
    let mut cases = vec![(of_type(&["string", "list", "map"]), Term::bool(searched))];
    let equal =
        |numbers| Predicate::test(Term::element(COLUMN), Op::Eq(None), numbers, Truth::False);
    let number = match numbers_in(&texts) {
        // A text that the query computes: nobody knows yet if it reads as a number.
        None => Some(equal(texts).converted(As::Str)),
        Some(numbers) => (!numbers.is_empty()).then(|| equal(numbers)),
    };
    cases.extend(number.map(|test| (of_type(&["int", "real"]), Term::bool(test))));
    let found = Predicate::truth(Term::choose(
        cases,
        Some(Term::constant(Constant::Bool(false))),
    ));
    let any = Predicate::some(Term::columns(), COLUMN, found);
    if negates(written) {
        Predicate::not(any)
    } else {
        any
    }
}

/// The parts of [`starred`] that are of the `string` columns and of the number
/// columns of a row.
// unproved(pending #5243): a search of the row is said of nothing yet.
fn of_typed(
    profile: &Profile,
    op: TextOp,
    written: &str,
    columns: &[(String, Type)],
    side: Option<&'static str>,
    values: Vec<(Term, Type)>,
) -> Vec<Predicate> {
    let listed = |of: &dyn Fn(Type) -> bool| {
        let fields: Vec<Term> = columns
            .iter()
            .filter(|(_, ty)| of(*ty))
            .map(|(name, _)| Term::field(name, side))
            .collect();
        (!fields.is_empty()).then(|| Term::call("list", fields))
    };
    let texts = as_texts(profile, values, false);
    let (op, values, searched, negated) = match operator(profile, op, &texts) {
        Some((op, searched)) => (op, texts, searched, negates(written)),
        None => {
            let (case, values) = by_flag(texts);
            let op = Op::Regex(Choice::of(case), Dialect::Kusto, "", Whole::Part);
            (op, values, false, false)
        }
    };
    let mut parts = Vec::new();
    if numbers_in(&values).is_none() {
        // A text that the query computes: nobody knows yet if it reads as a number.
        if let Some(both) = listed(&|ty| ty == Type::Str || ty.is_number()) {
            parts.push(in_row(both, op, values, negated).written(written));
        }
        return parts;
    }
    if let Some(text) = listed(&|ty| ty == Type::Str) {
        parts.push(if searched && has_empty_one(&values) {
            // Every text has the empty one in it.
            Predicate::literal(if negated { Truth::False } else { Truth::True })
        } else {
            row_test(text, op, values.iter().map(Term::again).collect(), negated).written(written)
        });
    }
    let equal = |fields: Term, numbers: Vec<Term>| {
        row_test(fields, Op::Eq(None), numbers, negated).written(written)
    };
    let (mut whole, mut reals) = (Vec::new(), Vec::new());
    for text in values.iter().filter_map(text_of) {
        if let Some(Constant::Int(n)) = literal::searched(text) {
            whole.push(Term::constant(Constant::Int(n)));
        }
        reals.extend(literal::searched_real(text));
    }
    let alike = whole.len() == values.len() && reals.len() == values.len();
    if alike && let Some(both) = listed(&|ty| ty.is_number()) {
        parts.push(equal(both, whole));
        return parts;
    }
    if !whole.is_empty()
        && let Some(fields) = listed(&|ty| matches!(ty, Type::Int | Type::Long))
    {
        parts.push(equal(fields, whole));
    }
    if !reals.is_empty()
        && let Some(fields) = listed(&|ty| ty == Type::Real)
    {
        // No value that a module holds is an infinity or `nan`.
        let finite: Vec<Term> = (reals.into_iter().filter(|x| x.is_finite()))
            .map(|x| Term::constant(Constant::Real(x)))
            .collect();
        parts.push(if finite.is_empty() {
            Predicate::literal(if negated { Truth::True } else { Truth::False })
        } else {
            equal(fields, finite)
        });
    }
    parts
}

/// Whether a text that a `search` looks for is a word alone: [`anywhere`] then tests just what
/// [`word_anywhere`] does. One beyond ASCII is compared in another way.
// unproved(library): what `str` says of its bytes
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == lone_word(text@),
)]
pub(super) fn is_lone_word(text: &str) -> bool {
    !text.is_empty() && text.is_ascii() && !has_star(text)
}

/// A word alone, looked for in every column.
#[verus_spec(r =>
    ensures
        word_says(profile.says().rows, exact, word@, r),
)]
pub(super) fn word_anywhere(profile: &Profile, word: &str, exact: bool) -> Predicate {
    let (op, written) = searched_as(false, false, exact);
    let constant = Constant::Text(word.to_owned());
    proof_decl! { let ghost of = constant; }
    let value = Term::constant(constant);
    proof_decl! { let ghost needle_term = value; }
    let row = Term::row();
    proof_decl! { let ghost x = row; }
    let r = row_text(
        profile,
        op,
        written,
        (row, Type::Dyn),
        vec![(value, Type::Str)],
    );
    proof! {
        lemma_constant_read(of, needle_term.formal());
        assert forall|q: Asked, w: World, at: Scope|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && of_plain(q) && has_texts(q.columns) && is_word(
                alone_by(exact),
                word@,
            ) implies may_be(
            w,
            r,
            at,
            star(q, alone_by(exact), just(Value::Str(word@)), Type::Str, Some(Value::Str(word@))),
        ) by {
            lemma_constant_worth(w, of, needle_term, at);
            assert forall|x: means::Term| #[trigger] says_term(needle_term.formal(), x) implies comes(
                w,
                x,
                at,
                just(Value::Str(word@)),
            ) by {
                reveal(gives);
                reveal(comes);
                assert(gives(w, x, at, Value::Str(word@)));
            }
            assert(needle(w, needle_term, at, word@));
            lemma_row_says(profile.says().rows, op, written@, x, (needle_term, Type::Str), r, q, w, at, word@);
        }
    }
    r
}

/// The operator that a `search` is, by where its `*` stand, and its name.
#[verus_spec(r =>
    ensures
        op_named(r.1@) == Some(r.0),
        !from && !to ==> r.1@ == alone_by(exact) && looks_as(r.0, r.1@),
)]
fn searched_as(from: bool, to: bool, exact: bool) -> (TextOp, &'static str) {
    proof! {
        reveal_strlit("==");
        reveal_strlit("=~");
        reveal_strlit("~");
        reveal_strlit("has_any");
        reveal_strlit("has_all");
        reveal_strlit("matches regex");
        reveal_strlit("contains");
        reveal_strlit("like");
        reveal_strlit("contains_cs");
        reveal_strlit("containscs");
        reveal_strlit("likecs");
        reveal_strlit("startswith");
        reveal_strlit("startswith_cs");
        reveal_strlit("endswith");
        reveal_strlit("endswith_cs");
        reveal_strlit("has");
        reveal_strlit(":");
        reveal_strlit("has_cs");
        reveal_strlit("hasprefix");
        reveal_strlit("hasprefix_cs");
        reveal_strlit("hassuffix");
        reveal_strlit("hassuffix_cs");
    }
    proof! {
        lemma_alone_looks(exact);
    }
    match (from, to, exact) {
        (true, true, false) => (TextOp::Contains(false), "contains"),
        (true, true, true) => (TextOp::Contains(true), "contains_cs"),
        (false, true, false) => (TextOp::Word(WordPart::Prefix, false), "hasprefix"),
        (false, true, true) => (TextOp::Word(WordPart::Prefix, true), "hasprefix_cs"),
        (true, false, false) => (TextOp::Word(WordPart::Suffix, false), "hassuffix"),
        (true, false, true) => (TextOp::Word(WordPart::Suffix, true), "hassuffix_cs"),
        (false, false, false) => (TextOp::Word(WordPart::Whole, false), "has"),
        (false, false, true) => (TextOp::Word(WordPart::Whole, true), "has_cs"),
    }
}

/// The pattern that a leading `(?i)` makes of a text.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> (constant_text(*of) matches Some(p) && p == "(?i)"@ + p.skip(4)
            && plainly(t.formal())
            && forall|x: means::Term| #[trigger] says_term(t.formal(), x)
                ==> x == means::Term::Const(Value::Str(p.skip(4)))),
        r is None ==> (constant_text(*of) matches Some(p) ==> !flagged(p)),
)]
fn unflagged(of: &Term) -> Option<Term> {
    proof! { reveal_strlit("(?i)"); }
    let written = text_of(of)?;
    let rest = without_flag(written)?;
    proof! { assert(rest@ =~= written@.skip(4)); }
    Some(Term::text(rest))
}

/// The letter case of a `matches regex`, and its pattern without a leading `(?i)`.
#[verus_verify]
fn by_flag(values: Vec<Term>) -> (Case, Vec<Term>) {
    let rest = if values.len() == 1 {
        unflagged(&values[0])
    } else {
        None
    };
    match rest {
        Some(rest) => (Case::Simple, vec![rest]),
        None => (Case::Exact, values),
    }
}

/// `matches regex`: RE2's grammar as Kusto reads it, anywhere in the text. A leading `(?i)` is
/// the letter case.
#[verus_spec(r =>
    requires
        plainly(tested.0.formal()),
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).formal()),
    ensures
        values@.len() == 1 ==> pattern_says(profile.says().rows, tested, values@[0], r),
)]
fn pattern(
    profile: &Profile,
    tested: (Term, Type),
    mut values: Vec<Term>,
    written: &str,
) -> Predicate {
    proof_decl! {
        let ghost input = values@;
        let ghost x = tested.0;
        let ghost tl = tested.1;
    }
    let whole_row = on_row(&tested.0);
    let mut case = Case::Exact;
    let rest = if values.len() == 1 {
        unflagged(&values[0])
    } else {
        None
    };
    proof_decl! { let ghost stripped = rest; }
    if let Some(rest) = rest {
        case = Case::Simple;
        values = one_term(rest);
    }
    let op = Op::Regex(Choice::of(case), Dialect::Kusto, "", Whole::Part);
    if whole_row {
        let r = in_row(tested.0, op, values, false).written(written);
        proof! {
            if input.len() == 1 {
                lemma_pattern_unsaid(profile.says().rows, (x, tl), input[0], r);
            }
        }
        return r;
    }
    proof_decl! { let ghost needles = values@; }
    let term = converted(profile, tested.0, tested.1, Type::Str);
    proof_decl! { let ghost read = term; let ghost how = op; }
    let first = Predicate::test(term, op, values, Truth::False);
    proof_decl! { let ghost a1 = first.formal(); }
    let r = first.written(written);
    proof! {
        if input.len() == 1 && tl == Type::Str {
            assert(read == x);
            assert(needles =~= seq![needles[0]]);
            let y = needles[0];
            let means_case = if stripped is Some { MeansCase::Simple } else { MeansCase::Exact };
            assert forall|w: World, at: Scope, s: Text|
                #![trigger needle(w, input[0], at, s)]
                needle(w, input[0], at, s) && constant_in(input[0]) == Some(Value::Str(s))
                    implies needle(w, y, at, stripped_of(means_case, s))
                        && flag_read(means_case, s) by {
                lemma_text_constant(input[0], s);
                if stripped is Some {
                    lemma_text_worth(w, y, at, s.skip(4));
                    lemma_worth_just(w, y, at, Value::Str(s.skip(4)));
                }
            }
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert(case == means_case);
            lemma_pattern_test(profile.says().rows, x, input[0], y, r, a1, how, means_case);
        } else if input.len() == 1 {
            lemma_pattern_unsaid(profile.says().rows, (x, tl), input[0], r);
        }
    }
    r
}

verus! {

// ------------------------------------------------------------------ names
/// `matches regex` is written as no other operator is.
proof fn lemma_regex_name(name: Text)
    ensures
        name == "matches regex"@ ==> op_named(name) == Some(TextOp::Regex),
        name == "matches regex"@ ==> name != "!~"@ && name != "!contains"@ && name != "notcontains"@
            && name != "notlike"@ && name != "!contains_cs"@ && name != "notcontainscs"@ && name
            != "notlikecs"@ && name != "!startswith"@ && name != "!startswith_cs"@ && name
            != "!endswith"@ && name != "!endswith_cs"@ && name != "!has"@ && name != "!has_cs"@
            && name != "!hasprefix"@ && name != "!hasprefix_cs"@ && name != "!hassuffix"@ && name
            != "!hassuffix_cs"@,
{
    reveal_strlit("matches regex");
    reveal_strlit("==");
    reveal_strlit("=~");
    reveal_strlit("~");
    reveal_strlit("has_any");
    reveal_strlit("has_all");
    reveal_strlit("!~");
    reveal_strlit("!contains");
    reveal_strlit("notcontains");
    reveal_strlit("notlike");
    reveal_strlit("!contains_cs");
    reveal_strlit("notcontainscs");
    reveal_strlit("notlikecs");
    reveal_strlit("!startswith");
    reveal_strlit("!startswith_cs");
    reveal_strlit("!endswith");
    reveal_strlit("!endswith_cs");
    reveal_strlit("!has");
    reveal_strlit("!has_cs");
    reveal_strlit("!hasprefix");
    reveal_strlit("!hasprefix_cs");
    reveal_strlit("!hassuffix");
    reveal_strlit("!hassuffix_cs");
    if name == "matches regex"@ {
        assert(name[0] == 'm' && name.len() == 13);
    }
}

/// The operator that a name is, without what negates it.
pub(super) open spec fn op_named(plain: Text) -> Option<TextOp> {
    if plain == "=="@ {
        Some(TextOp::Equal)
    } else if plain == "=~"@ || plain == "~"@ {
        Some(TextOp::Caseless)
    } else if plain == "has_any"@ || plain == "has_all"@ {
        Some(TextOp::Listed)
    } else if plain == "matches regex"@ {
        Some(TextOp::Regex)
    } else if contains_named(plain) is Some {
        contains_named(plain)
    } else if end_named(plain) is Some {
        end_named(plain)
    } else {
        word_named(plain)
    }
}

pub(super) open spec fn contains_named(plain: Text) -> Option<TextOp> {
    if plain == "contains"@ || plain == "like"@ {
        Some(TextOp::Contains(false))
    } else if plain == "contains_cs"@ || plain == "containscs"@ || plain == "likecs"@ {
        Some(TextOp::Contains(true))
    } else {
        None
    }
}

pub(super) open spec fn end_named(plain: Text) -> Option<TextOp> {
    if plain == "startswith"@ {
        Some(TextOp::Prefix(false))
    } else if plain == "startswith_cs"@ {
        Some(TextOp::Prefix(true))
    } else if plain == "endswith"@ {
        Some(TextOp::Suffix(false))
    } else if plain == "endswith_cs"@ {
        Some(TextOp::Suffix(true))
    } else {
        None
    }
}

pub(super) open spec fn word_named(plain: Text) -> Option<TextOp> {
    if plain == "has"@ || plain == ":"@ {
        Some(TextOp::Word(WordPart::Whole, false))
    } else if plain == "has_cs"@ {
        Some(TextOp::Word(WordPart::Whole, true))
    } else if plain == "hasprefix"@ {
        Some(TextOp::Word(WordPart::Prefix, false))
    } else if plain == "hasprefix_cs"@ {
        Some(TextOp::Word(WordPart::Prefix, true))
    } else if plain == "hassuffix"@ {
        Some(TextOp::Word(WordPart::Suffix, false))
    } else if plain == "hassuffix_cs"@ {
        Some(TextOp::Word(WordPart::Suffix, true))
    } else {
        None
    }
}

/// Whether a string operator is written negated.
pub(super) open spec fn negated_as(written: Text) -> bool {
    begins_with(written, "!"@) || begins_with(written, "not"@)
}

pub(super) open spec fn begins_with(text: Text, with: Text) -> bool {
    with.len() <= text.len() && text.take(with.len() as int) == with
}

// ------------------------------------------------------------------ what the code makes
/// The letter case a test takes, where it can be said.
pub(super) open spec fn case_of(values: Seq<Term>, case: Choice<Case>, exact: bool) -> bool {
    &&& !exact && all_plain_texts(values) ==> case.formal() == MeansCase::Ascii.formal()
    &&& exact ==> case.formal() == MeansCase::Exact.formal()
    &&& !exact ==> forall|s: Text| #[trigger]
        one_text(values, s) && is_ascii_chars(s) ==> case.formal() == MeansCase::Ascii.formal()
}

/// The module's operator that a string operator is.
pub(super) open spec fn operator_as(op: TextOp, values: Seq<Term>, of: Op, searched: bool) -> bool {
    match op {
        TextOp::Equal => of == Op::Eq(None) && !searched,
        TextOp::Caseless => !searched && (of matches Op::Eq(Some(case)) && case_of(
            values,
            case,
            false,
        )),
        TextOp::Contains(exact) => searched && (of matches Op::Contains(case) && case_of(
            values,
            case,
            exact,
        )),
        TextOp::Prefix(exact) => !searched && (of matches Op::Prefix(case) && case_of(
            values,
            case,
            exact,
        )),
        TextOp::Suffix(exact) => !searched && (of matches Op::Suffix(case) && case_of(
            values,
            case,
            exact,
        )),
        TextOp::Word(part, exact) => searched && (of matches Op::Word(case, tokenizer, in_it)
            && case_of(values, case, exact) && in_it == part && tokenizer.formal()
            == formal::Json::Str("letters_digits"@)),
        TextOp::Listed => searched && finds(op, of, values),
        TextOp::Regex => false,
    }
}

/// Whether the operator of a test looks for what KQL's does.
pub(super) open spec fn looks(op: TextOp, looked: Looked, cs: bool) -> bool {
    match op {
        TextOp::Caseless => looked is Equal && !cs,
        TextOp::Contains(exact) => looked is Contains && cs == exact,
        TextOp::Prefix(exact) => looked is Starts && cs == exact,
        TextOp::Suffix(exact) => looked is Ends && cs == exact,
        TextOp::Word(part, exact) => looked == Looked::Word(part) && cs == exact,
        _ => false,
    }
}

/// Whether every value that there is, is a text.
pub(super) open spec fn texts_only(x: Comes) -> bool {
    forall|v: Value| #[trigger] x(Ok(v)) ==> one(v) is Str
}

/// Whether a term comes to this text alone.
pub(super) open spec fn needle(w: World, of: Term, at: Scope, s: Text) -> bool {
    worth_any(w, of, at, just(Value::Str(s)))
}

/// Where a test by a string operator is said of: of a tested value of one type
/// that is no row, and a text that the query writes beside it. A loose value is searched by other rows than KQL's meaning
/// reads it by, and an empty text is found without reading.
pub(super) open spec fn said_of_text(
    q: Asked,
    op: TextOp,
    written: Text,
    a: Comes,
    tested: (Term, Type),
    value: (Term, Type),
    s: Text,
) -> bool {
    &&& text_operator(written) matches Some((looked, cs, negated)) && looks(op, looked, cs)
        && negated == negated_as(written)
    &&& !loose(tested.1)
    &&& value.1 == Type::Str
    &&& get(tested.0.formal(), "row"@) is None
    &&& constant_in(value.0) == Some(Value::Str(s))
    &&& s.len() > 0
    &&& constant_in(tested.0) matches Some(c) ==> read_constant(tested.1, Type::Str, c) is None
    &&& texts_only(value_converted(q, a, tested.1, Type::Str))
}

spec fn values_len_one(values: Seq<(Term, Type)>, matching: Quantor) -> bool {
    values.len() == 1 && matching is Any
}

/// Whether the operator and its name are those of one way to look.
pub(super) open spec fn looks_as(op: TextOp, written: Text) -> bool {
    text_operator(written) matches Some((looked, cs, negated)) && looks(op, looked, cs) && negated
        == negated_as(written)
}

/// What a test of the row for a word comes to ([`super::starred`]).
spec fn row_finds(rows: RowsSay, written: Text, value: Term, r: Predicate) -> bool {
    forall|q: Asked, w: World, at: Scope, s: Text|
        #![trigger asks(q, w, at), needle(w, value, at, s)]
        q.rows == rows && asks(q, w, at) && needle(w, value, at, s) && of_plain(q) && has_texts(
            q.columns,
        ) && constant_in(value) == Some(Value::Str(s)) && is_word(written, s) ==> may_be(
            w,
            r,
            at,
            star(q, written, just(Value::Str(s)), Type::Str, Some(Value::Str(s))),
        )
}

/// What [`on_text`] gives of the row and one value.
#[verifier::opaque]
pub(super) closed spec fn row_says(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    row: Term,
    value: (Term, Type),
    r: Predicate,
) -> bool {
    looks_as(op, written) && value.1 == Type::Str ==> forall|s: Text|
        is_word(written, s) && #[trigger] constant_in(value.0) == Some(Value::Str(s)) ==> row_finds(
            rows,
            written,
            value.0,
            r,
        )
}

proof fn lemma_row_said(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    row: Term,
    value: (Term, Type),
    r: Predicate,
)
    requires
        forall|s: Text|
            is_word(written, s) && looks_as(op, written) && value.1 == Type::Str
                && #[trigger] constant_in(value.0) == Some(Value::Str(s)) ==> row_finds(
                rows,
                written,
                value.0,
                r,
            ),
    ensures
        row_says(rows, op, written, row, value, r),
{
    reveal(row_says);
}

/// The operator of a word alone reads as its name says.
proof fn lemma_alone_looks(exact: bool)
    ensures
        looks_as(TextOp::Word(WordPart::Whole, exact), alone_by(exact)),
{
    reveal_strlit("=~");
    reveal_strlit("!~");
    reveal_strlit("contains");
    reveal_strlit("like");
    reveal_strlit("!contains");
    reveal_strlit("notcontains");
    reveal_strlit("notlike");
    reveal_strlit("contains_cs");
    reveal_strlit("containscs");
    reveal_strlit("likecs");
    reveal_strlit("!contains_cs");
    reveal_strlit("notcontainscs");
    reveal_strlit("notlikecs");
    reveal_strlit("startswith");
    reveal_strlit("!startswith");
    reveal_strlit("startswith_cs");
    reveal_strlit("!startswith_cs");
    reveal_strlit("endswith");
    reveal_strlit("!endswith");
    reveal_strlit("endswith_cs");
    reveal_strlit("!endswith_cs");
    reveal_strlit("has");
    reveal_strlit(":");
    reveal_strlit("!has");
    reveal_strlit("has_cs");
    reveal_strlit("!has_cs");
    reveal_strlit("!");
    reveal_strlit("not");
    assert("has"@.take(1)[0] != "!"@[0]);
    assert("has_cs"@.take(1)[0] != "!"@[0]);
    assert("has"@.take(3)[0] != "not"@[0]);
    assert("has_cs"@.take(3)[0] != "not"@[0]);
}

/// [`row_says`] where it is asked.
pub(super) proof fn lemma_row_says(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    row: Term,
    value: (Term, Type),
    r: Predicate,
    q: Asked,
    w: World,
    at: Scope,
    s: Text,
)
    requires
        row_says(rows, op, written, row, value, r),
        looks_as(op, written),
        value.1 == Type::Str,
        is_word(written, s),
        constant_in(value.0) == Some(Value::Str(s)),
        q.rows == rows,
        asks(q, w, at),
        needle(w, value.0, at, s),
        of_plain(q),
        has_texts(q.columns),
    ensures
        may_be(w, r, at, star(q, written, just(Value::Str(s)), Type::Str, Some(Value::Str(s)))),
{
    reveal(row_says);
    assert(row_finds(rows, written, value.0, r));
}

proof fn lemma_row_finds(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    row: Term,
    value: Term,
    s: Text,
    how: Op,
    searched: bool,
    shaped: formal::Json,
    r: Predicate,
)
    requires
        looks_as(op, written),
        is_word(written, s),
        is_row(row),
        constant_in(value) == Some(Value::Str(s)),
        operator_as(op, seq![value], how, searched),
        one_text(seq![value], s),
        row_shaped(row, how, seq![value], negated_as(written), shaped),
        crate::made::dressed(r.formal(), shaped),
    ensures
        row_finds(rows, written, value, r),
{
    assert forall|q: Asked, w: World, at: Scope, t: Text|
        #![trigger asks(q, w, at), needle(w, value, at, t)]
        q.rows == rows && asks(q, w, at) && needle(w, value, at, t) && of_plain(q) && has_texts(
            q.columns,
        ) && constant_in(value) == Some(Value::Str(t)) && is_word(written, t) implies may_be(
        w,
        r,
        at,
        star(q, written, just(Value::Str(t)), Type::Str, Some(Value::Str(t))),
    ) by {
        let (looked, cs, neg) = text_operator(written)->0;
        assert(t == s);
        let case = if cs {
            MeansCase::Exact
        } else {
            MeansCase::Ascii
        };
        lemma_star(w, q, at, r, row, value, shaped, how, written, s, looked, cs, neg, case);
    }
}

/// What [`on_text`] gives of one value: where [`said_of_text`] holds, the test
/// comes to what KQL's operator does.
#[verifier::opaque]
pub(super) closed spec fn text_says(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    tested: (Term, Type),
    value: (Term, Type),
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
        #![trigger asks(q, w, at), worth_any(w, tested.0, at, a), needle(w, value.0, at, s)]
        q.rows == rows && asks(q, w, at) && worth_any(w, tested.0, at, a) && needle(
            w,
            value.0,
            at,
            s,
        ) && said_of_text(q, op, written, a, tested, value, s) ==> may_be(
            w,
            r,
            at,
            on_text_may(q, written, a, tested.1, just(Value::Str(s)), value.1, Some(Value::Str(s))),
        )
}

/// [`text_says`] of one query.
pub(super) proof fn lemma_text_says(
    q: Asked,
    w: World,
    at: Scope,
    op: TextOp,
    written: Text,
    tested: (Term, Type),
    value: (Term, Type),
    r: Predicate,
    a: Comes,
    s: Text,
)
    requires
        text_says(q.rows, op, written, tested, value, r),
        asks(q, w, at),
        worth_any(w, tested.0, at, a),
        needle(w, value.0, at, s),
        said_of_text(q, op, written, a, tested, value, s),
    ensures
        may_be(
            w,
            r,
            at,
            on_text_may(q, written, a, tested.1, just(Value::Str(s)), value.1, Some(Value::Str(s))),
        ),
{
    reveal(text_says);
}

/// A regular expression is no string operator.
proof fn lemma_text_unsaid(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    tested: (Term, Type),
    input: Seq<(Term, Type)>,
    matching: Quantor,
    r: Predicate,
)
    requires
        op is Regex,
    ensures
        values_len_one(input, matching) ==> text_says(rows, op, written, tested, input[0], r),
{
    reveal(text_says);
}

/// The test made of several texts, where nothing else is said beside it.
proof fn lemma_searched(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    tested: (Term, Type),
    input: Seq<(Term, Type)>,
    texts: Seq<Term>,
    read: Term,
    needles: Seq<Term>,
    matching: Quantor,
    how: Op,
    here: Option<Predicate>,
    open: Option<Predicate>,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    run_time: bool,
    r: Predicate,
)
    requires
        op is Listed,
        texts.len() == input.len(),
        forall|i: int|
            0 <= i < texts.len() && (input[i].1 == Type::Str || input[i].1 == Type::Dyn)
                ==> #[trigger] texts[i] == input[i].0,
        finds(op, how, texts),
        all_plain_texts(texts) && texts.len() > 0 ==> needles == texts && open is None,
        tested.1 == Type::Str ==> here is None,
        run_time ==> exists|i: int|
            0 <= i < input.len() && loose((#[trigger] input[i]).1) && get(
                input[i].0.formal(),
                "const"@,
            ) is None,
        forall|q: Asked, w: World, at: Scope, a: Comes|
            q.rows == rows && is_open_text(tested) && #[trigger] asks(q, w, at)
                && #[trigger] worth_any(w, tested.0, at, a) ==> worth_any(w, read, at, a),
        !negated_as(written) ==> compares(
            first,
            read.formal(),
            how,
            each(needles),
            Truth::False.formal(),
        ),
        !run_time ==> put_in(first, "match"@, matching.formal(), second),
        crate::made::dressed(third, second),
        !negated_as(written) && here is None && open is None ==> r.formal() == third,
    ensures
        found_says(rows, written, tested, input, matching, r),
{
    if negated_as(written) || tested.1 != Type::Str || texts.len() == 0 || !all_plain_texts(texts)
        || run_time {
        reveal(found_says);
        assert forall|ss: Seq<Text>| #[trigger]
            are_texts(input, ss) && are_plain(ss) && input.len() > 0 implies all_plain_texts(texts)
            && !run_time by {
            lemma_plain_written(input, texts, ss);
            if run_time {
                let i = choose|i: int|
                    0 <= i < input.len() && loose((#[trigger] input[i]).1) && get(
                        input[i].0.formal(),
                        "const"@,
                    ) is None;
                assert(input[i].1 == Type::Str || is_list(input, ss));
            }
        }
    } else {
        lemma_found(
            rows,
            written,
            tested,
            input,
            read,
            needles,
            matching,
            how,
            first,
            second,
            third,
            r,
        );
    }
}

/// Nothing is said of a row.
proof fn lemma_row_unsaid(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    tested: (Term, Type),
    input: Seq<(Term, Type)>,
    matching: Quantor,
    r: Predicate,
)
    requires
        get(tested.0.formal(), "row"@) is Some,
    ensures
        values_len_one(input, matching) ==> text_says(rows, op, written, tested, input[0], r),
{
    reveal(text_says);
}

/// A test that no text can change is of an empty one, of which nothing is said.
proof fn lemma_settled_unsaid(
    rows: RowsSay,
    op: TextOp,
    written: Text,
    tested: (Term, Type),
    input: Seq<(Term, Type)>,
    texts: Seq<Term>,
    matching: Quantor,
    r: Predicate,
)
    requires
        values_len_one(input, matching) ==> texts.len() == 1 && (input[0].1 == Type::Str
            ==> texts[0] == input[0].0),
        values_len_one(input, matching) ==> forall|s: Text| #[trigger]
            one_text(texts, s) ==> s.len() == 0,
    ensures
        values_len_one(input, matching) ==> text_says(rows, op, written, tested, input[0], r),
{
    reveal(text_says);
    if values_len_one(input, matching) {
        assert forall|q: Asked, a: Comes, s: Text| #[trigger]
            said_of_text(q, op, written, a, tested, input[0], s) implies false by {
            assert(one_text(texts, s));
        }
    }
}

/// What a module's operator is read as.
pub(super) open spec fn means_of(op: Op) -> means::Op {
    match op {
        Op::Eq(_) => means::Op::Eq,
        Op::Contains(_) => means::Op::Contains,
        Op::Prefix(_) => means::Op::Prefix,
        Op::Suffix(_) => means::Op::Suffix,
        Op::Word(_, _, part) => means::Op::Word(
            means::Choice::Set("letters_digits"@),
            means::Choice::Set(part),
        ),
        _ => means::Op::Eq,
    }
}

/// The test that a string operator is.
pub(super) open spec fn text_shape(
    how: means::Op,
    case: MeansCase,
    missing: Truth,
    negated: bool,
) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op: how,
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(case),
        convert: None,
        elements: means::Choice::Set(Elements::Any),
        negated: means::Choice::Set(negated),
        missing: means::Choice::Set(missing),
        both_missing: means::Choice::Set(missing),
    }
}

/// The test made of a string operator is read as its shape.
proof fn lemma_text_sides(
    w: World,
    r: Predicate,
    x: Term,
    y: Term,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    op: Op,
    how: means::Op,
    case: MeansCase,
    missing: Truth,
    negated: bool,
    at: Scope,
    a: Comes,
    b: Comes,
)
    requires
        compares(first, x.formal(), op, each(seq![y]), missing.formal()),
        how == means_of(op),
        match op {
            Op::Eq(Some(of)) | Op::Contains(of) | Op::Prefix(of) | Op::Suffix(of) => of.formal()
                == case.formal(),
            Op::Word(of, tokenizer, _) => of.formal() == case.formal() && tokenizer.formal()
                == formal::Json::Str("letters_digits"@),
            _ => false,
        },
        put_in(first, "match"@, Quantor::Any.formal(), second),
        crate::made::dressed(third, second),
        if negated {
            put_in(third, "negated"@, formal::Json::Bool(true), r.formal())
        } else {
            r.formal() == third
        },
        worth_any(w, x, at, a),
        worth_any(w, y, at, b),
    ensures
        may_be(
            w,
            r,
            at,
            tried(w.env, w.module.tokenizers, text_shape(how, case, missing, negated), a, seq![b]),
        ),
{
    let shaped = text_shape(how, case, missing, negated);
    assert forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) implies crate::told::outcomes::drafts::reads_test(
        p,
        x,
        seq![y],
        shaped,
    ) by {
        reveal_strlit("match");
        reveal_strlit("as");
        reveal_strlit("elements");
        reveal_strlit("negated");
        reveal_strlit("both_missing");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        reveal_strlit("from");
        reveal_strlit("letters_digits");
        let j = r.formal();
        lemma_plain_options(first, x.formal(), op, each(seq![y]), missing.formal());
        assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
            first,
            k,
        ) by {
            assert(get(j, k) == get(third, k));
            assert(get(third, k) == get(second, k));
        }
        assert(get(j, "match"@) == get(second, "match"@));
        assert(get(j, "as"@) == get(second, "as"@));
        assert(get(j, "elements"@) == get(second, "elements"@));
        assert(get(j, "both_missing"@) == get(second, "both_missing"@));
        lemma_test(first, j, x.formal(), op, each(seq![y]), missing.formal(), p);
        missing.lemma_reads();
        case.lemma_reads();
        Quantor::Any.lemma_reads();
        lemma_yes();
        if let Op::Word(_, _, part) = op {
            part.lemma_reads();
        }
        let t = p->Test_0;
        let written = each(seq![y])->List_0;
        assert(written[0] == y.formal());
        assert(says_term(seq![y][0].formal(), t.values[0]));
    }
    lemma_test_may_be(w, of_predicate(r), x, seq![y], shaped, at, a, seq![b]);
}

spec fn of_predicate(r: Predicate) -> Predicate {
    r
}

/// `true` is read as itself.
proof fn lemma_yes()
    ensures
        form::option::<bool>(formal::Json::Bool(true)) == Some(means::Choice::Set(true)),
{
    let j = formal::Json::Bool(true);
    assert(true.word() == formal::value_of(j));
    assert(!opentide_semantics::canonical::has_key(j, "open"@));
    assert(form::word_of::<bool>(j) == Some(true));
}

/// What the test of a text against one that is written comes to is what KQL's
/// operator does.
pub(super) proof fn lemma_text_close(
    q: Asked,
    written: Text,
    a: Comes,
    tl: Type,
    s: Text,
    looked: Looked,
    cs: bool,
    negated: bool,
    how: means::Op,
    case: MeansCase,
    missing: Truth,
)
    requires
        text_operator(written) == Some((looked, cs, negated)),
        !loose(tl),
        match looked {
            Looked::Equal => how is Eq,
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
        },
        case == (if cs {
            MeansCase::Exact
        } else {
            MeansCase::Ascii
        }),
        !cs ==> is_ascii_chars(s),
        s.len() > 0,
        missing == (if negated {
            Truth::True
        } else {
            Truth::False
        }),
        texts_only(value_converted(q, a, tl, Type::Str)),
    ensures
        forall|t: Fate<Said>| #[trigger]
            tried(
                q.env,
                q.own,
                text_shape(how, case, missing, negated),
                value_converted(q, a, tl, Type::Str),
                seq![just(Value::Str(s))],
            )(t) ==> on_text_may(
                q,
                written,
                a,
                tl,
                just(Value::Str(s)),
                Type::Str,
                Some(Value::Str(s)),
            )(t),
{
    let shaped = text_shape(how, case, missing, negated);
    let x = value_converted(q, a, tl, Type::Str);
    let b = just(Value::Str(s));
    assert(value_converted(q, b, Type::Str, Type::Str) == b);
    let positive = of_texts(q, looked, cs, x, b);
    assert forall|t: Fate<Said>| #[trigger]
        tried(q.env, q.own, shaped, x, seq![b])(t) implies on_text_may(
        q,
        written,
        a,
        tl,
        b,
        Type::Str,
        Some(Value::Str(s)),
    )(t) by {
        let (fa, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger x(f), crate::told::outcomes::drawn(seq![b], fates)]
            x(f) && crate::told::outcomes::drawn(seq![b], fates) && t
                == crate::told::outcomes::compared(
                q.env,
                q.own,
                shaped,
                f,
                crate::told::outcomes::in_order(fates),
            );
        let fb = fates[0];
        assert(seq![b][0](fates[0]));
        assert(fb == Ok::<Value, Stop>(Value::Str(s)));
        lemma_drawn_one(fates);
        assert(super::meaning::values::pair(x, b, fa, fb));
        let g: Fate<Said> = match fa {
            Ok(u) => Ok(said(super::meaning::texts::held(q, looked, case, text_in(u), s))),
            Err(stop) => Err(stop),
        };
        assert(positive(g)) by {
            if let Ok(u) = fa {
                assert(x(Ok(u)));
                assert(text_in(Value::Str(s)) == s);
            }
        }
        if let Ok(u) = fa {
            assert(x(Ok(u)));
            lemma_text_value(q, u, s, looked, how, case, missing, negated);
            if negated {
                assert(t == crate::told::exact::turned(g));
            } else {
                assert(t == g);
            }
        } else {
            assert(t == g);
            if negated {
                assert(t == crate::told::exact::turned(g));
            }
        }
    }
}

pub(super) proof fn lemma_drawn_one(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 1,
        fates[0] is Ok,
    ensures
        crate::told::outcomes::in_order(fates) == Ok::<Seq<Value>, Stop>(seq![fates[0]->Ok_0]),
{
    reveal_with_fuel(opentide_semantics::env::each, 3);
    assert(Seq::<Value>::empty().push(fates[0]->Ok_0) =~= seq![fates[0]->Ok_0]);
}

/// The test of one text against another.
proof fn lemma_text_value(
    q: Asked,
    u: Value,
    s: Text,
    looked: Looked,
    how: means::Op,
    case: MeansCase,
    missing: Truth,
    negated: bool,
)
    requires
        one(u) is Str,
        s.len() > 0,
        match looked {
            Looked::Equal => how is Eq,
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
        },
    ensures
        test(q.env, q.own, text_shape(how, case, missing, negated), u, seq![Value::Str(s)]) == ({
            let found = said(super::meaning::texts::held(q, looked, case, text_in(u), s));
            if negated {
                not(found)
            } else {
                found
            }
        }),
{
    reveal(test);
    reveal(on_texts);
    let shaped = text_shape(how, case, missing, negated);
    let v = Value::Str(s);
    lemma_compared_alone(v);
    let against = compared_with(seq![v], Elements::Any);
    assert(one(v) == v);
    assert(against =~= seq![v]);
    let t = one(u);
    let each = against.map_values(|v: Value| compare(q.env, q.own, shaped, t, v));
    let c = compare(q.env, q.own, shaped, t, v);
    assert(each =~= seq![c]);
    assert(one(t) == t);
    assert(c == said(super::meaning::texts::held(q, looked, case, text_in(u), s)));
    assert(opentide_semantics::truth::any(seq![c]) == c) by {
        assert(seq![c][0] == c);
    }
}

// ------------------------------------------------------------------ `matches regex`
/// Where a `matches regex` is said of: of a `string` that is always a text and no row,
/// and a text that the query writes beside it.
pub(super) open spec fn said_of_pattern(
    q: Asked,
    a: Comes,
    tested: (Term, Type),
    value: (Term, Type),
    s: Text,
) -> bool {
    &&& tested.1 == Type::Str
    &&& value.1 == Type::Str
    &&& get(tested.0.formal(), "row"@) is None
    &&& constant_in(value.0) == Some(Value::Str(s))
    &&& texts_only(value_converted(q, a, tested.1, Type::Str))
}

/// What the test of a regular expression gives: where [`said_of_pattern`] holds, it comes to
/// what KQL's operator does.
#[verifier::opaque]
pub(super) closed spec fn pattern_says(
    rows: RowsSay,
    tested: (Term, Type),
    value: Term,
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
        #![trigger asks(q, w, at), worth_any(w, tested.0, at, a), needle(w, value, at, s)]
        q.rows == rows && asks(q, w, at) && worth_any(w, tested.0, at, a) && needle(w, value, at, s)
            && said_of_pattern(q, a, tested, (value, Type::Str), s) ==> may_be(
            w,
            r,
            at,
            matches_regex(q, a, tested.1, Some(Value::Str(s))),
        )
}

/// [`pattern_says`] of one query.
pub(super) proof fn lemma_pattern_says(
    q: Asked,
    w: World,
    at: Scope,
    tested: (Term, Type),
    value: (Term, Type),
    r: Predicate,
    a: Comes,
    s: Text,
)
    requires
        pattern_says(q.rows, tested, value.0, r),
        asks(q, w, at),
        worth_any(w, tested.0, at, a),
        needle(w, value.0, at, s),
        said_of_pattern(q, a, tested, value, s),
    ensures
        may_be(w, r, at, matches_regex(q, a, tested.1, Some(Value::Str(s)))),
{
    reveal(pattern_says);
    assert(said_of_pattern(q, a, tested, (value.0, Type::Str), s));
}

/// Nothing is said of a row, or of what is no `string`.
pub(super) proof fn lemma_pattern_unsaid(
    rows: RowsSay,
    tested: (Term, Type),
    value: Term,
    r: Predicate,
)
    requires
        get(tested.0.formal(), "row"@) is Some || tested.1 != Type::Str,
    ensures
        pattern_says(rows, tested, value, r),
{
    reveal(pattern_says);
}

/// The pattern that is read, of one that is written: without its flag where that is the
/// letter case.
spec fn stripped_of(case: MeansCase, s: Text) -> Text {
    if case == MeansCase::Simple {
        s.skip(4)
    } else {
        s
    }
}

/// Where the flag is taken, the pattern has it.
spec fn flag_read(case: MeansCase, s: Text) -> bool {
    case == MeansCase::Simple ==> s == "(?i)"@ + s.skip(4)
}

/// The test of a text against that pattern is what [`pattern_says`].
proof fn lemma_pattern_test(
    rows: RowsSay,
    x: Term,
    written: Term,
    y: Term,
    r: Predicate,
    first: formal::Json,
    op: Op,
    case: MeansCase,
)
    requires
        case == MeansCase::Simple || case == MeansCase::Exact,
        compares(first, x.formal(), op, each(seq![y]), Truth::False.formal()),
        op matches Op::Regex(c, dialect, flags, span) && c.formal() == case.formal()
            && dialect.formal() == Dialect::Kusto.formal() && flags@ == Seq::<char>::empty()
            && span.formal() == Whole::Part.formal(),
        crate::made::dressed(r.formal(), first),
        forall|w: World, at: Scope, s: Text|
            #![trigger needle(w, written, at, s)]
            needle(w, written, at, s) && constant_in(written) == Some(Value::Str(s)) ==> needle(
                w,
                y,
                at,
                stripped_of(case, s),
            ) && flag_read(case, s),
    ensures
        pattern_says(rows, (x, Type::Str), written, r),
{
    reveal(pattern_says);
    let tested = (x, Type::Str);
    assert forall|q: Asked, w: World, at: Scope, a: Comes, s: Text|
        #![trigger asks(q, w, at), worth_any(w, x, at, a), needle(w, written, at, s)]
        q.rows == rows && asks(q, w, at) && worth_any(w, x, at, a) && needle(w, written, at, s)
            && said_of_pattern(q, a, tested, (written, Type::Str), s) implies may_be(
        w,
        r,
        at,
        matches_regex(q, a, Type::Str, Some(Value::Str(s))),
    ) by {
        let p = stripped_of(case, s);
        assert(value_converted(q, a, Type::Str, Type::Str) == a);
        lemma_regex_sides(w, r, x, y, first, op, case, at, a, p);
        assert forall|t: Fate<Said>| #[trigger] regex_may(a, p, case)(t) implies matches_regex(
            q,
            a,
            Type::Str,
            Some(Value::Str(s)),
        )(t) by {
            lemma_regex_close(q, a, s, p, case, t);
        }
        lemma_wider_may_be(
            w,
            r,
            at,
            regex_may(a, p, case),
            matches_regex(q, a, Type::Str, Some(Value::Str(s))),
        );
    }
}

/// What a test of a text against a regular expression comes to.
spec fn regex_may(a: Comes, p: Text, case: MeansCase) -> May {
    test_of(
        a,
        |s: Value|
            match regex_matches(Dialect::Kusto, p, Seq::empty(), case, Asks::Part, text_in(s)) {
                Some(found) => only(said(found.len() > 0)),
                None => anything_said(),
            },
    )
}

/// So the test made of a pattern, its flag taken as the letter case, is KQL's.
proof fn lemma_regex_close(q: Asked, a: Comes, s: Text, p: Text, case: MeansCase, t: Fate<Said>)
    requires
        (case == MeansCase::Simple && s == "(?i)"@ + p) || (case == MeansCase::Exact && p == s),
        value_converted(q, a, Type::Str, Type::Str) == a,
        regex_may(a, p, case)(t),
    ensures
        matches_regex(q, a, Type::Str, Some(Value::Str(s)))(t),
{
    assert forall|v: Value|
        regex_matches(
            Dialect::Kusto,
            s,
            Seq::empty(),
            MeansCase::Exact,
            Asks::Part,
            #[trigger] text_in(v),
        ) == regex_matches(Dialect::Kusto, p, Seq::empty(), case, Asks::Part, text_in(v)) by {
        if case == MeansCase::Simple {
            lemma_regex_flag_in(Dialect::Kusto, p, Seq::empty(), Asks::Part, text_in(v));
        }
    }
}

/// The test that a regular expression is.
spec fn regex_shape(case: MeansCase) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op: means::Op::Regex(
            means::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means::Choice::Set(Whole::Part),
        ),
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(case),
        convert: None,
        elements: means::Choice::Set(Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
    }
}

/// The test of one text against a regular expression.
proof fn lemma_regex_value(e: Env, own: Map<Text, Text>, u: Value, p: Text, case: MeansCase)
    requires
        one(u) is Str,
    ensures
        test(e, own, regex_shape(case), u, seq![Value::Str(p)]) == match regex_matches(
            Dialect::Kusto,
            p,
            Seq::empty(),
            case,
            Asks::Part,
            text_in(u),
        ) {
            Some(found) => said(found.len() > 0),
            None => Truth::False,
        },
{
    reveal(test);
    reveal(on_texts);
    let shaped = regex_shape(case);
    let v = Value::Str(p);
    lemma_compared_alone(v);
    let against = compared_with(seq![v], Elements::Any);
    assert(one(v) == v);
    assert(against =~= seq![v]);
    let t = one(u);
    let each = against.map_values(|v: Value| compare(e, own, shaped, t, v));
    let c = compare(e, own, shaped, t, v);
    assert(each =~= seq![c]);
    assert(one(t) == t);
    assert(c == on_texts(e, own, shaped.op, case, text_in(u), p));
    assert(opentide_semantics::truth::any(seq![c]) == c) by {
        assert(seq![c][0] == c);
    }
}

/// The test made of a regular expression is read as its shape.
proof fn lemma_regex_sides(
    w: World,
    r: Predicate,
    x: Term,
    y: Term,
    first: formal::Json,
    op: Op,
    case: MeansCase,
    at: Scope,
    a: Comes,
    p: Text,
)
    requires
        compares(first, x.formal(), op, each(seq![y]), Truth::False.formal()),
        op matches Op::Regex(c, dialect, flags, span) && c.formal() == case.formal()
            && dialect.formal() == Dialect::Kusto.formal() && flags@ == Seq::<char>::empty()
            && span.formal() == Whole::Part.formal(),
        crate::made::dressed(r.formal(), first),
        worth_any(w, x, at, a),
        needle(w, y, at, p),
        texts_only(a),
    ensures
        may_be(w, r, at, regex_may(a, p, case)),
{
    let shaped = regex_shape(case);
    let b = just(Value::Str(p));
    assert forall|made: means::Predicate| #[trigger]
        says(r.formal(), made) implies crate::told::outcomes::drafts::reads_test(
        made,
        x,
        seq![y],
        shaped,
    ) by {
        reveal_strlit("match");
        reveal_strlit("as");
        reveal_strlit("elements");
        reveal_strlit("negated");
        reveal_strlit("both_missing");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        let j = r.formal();
        lemma_plain_options(first, x.formal(), op, each(seq![y]), Truth::False.formal());
        assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
            first,
            k,
        ) by {}
        assert(get(j, "match"@) == get(first, "match"@));
        assert(get(j, "as"@) == get(first, "as"@));
        assert(get(j, "elements"@) == get(first, "elements"@));
        assert(get(j, "negated"@) == get(first, "negated"@));
        assert(get(j, "both_missing"@) == get(first, "both_missing"@));
        lemma_test(first, j, x.formal(), op, each(seq![y]), Truth::False.formal(), made);
        Truth::False.lemma_reads();
        case.lemma_reads();
        Dialect::Kusto.lemma_reads();
        Whole::Part.lemma_reads();
        let t = made->Test_0;
        let list = each(seq![y])->List_0;
        assert(list[0] == y.formal());
        assert(says_term(seq![y][0].formal(), t.values[0]));
    }
    lemma_test_may_be(w, of_predicate(r), x, seq![y], shaped, at, a, seq![b]);
    assert forall|t: Fate<Said>| #[trigger]
        tried(w.env, w.module.tokenizers, shaped, a, seq![b])(t) implies regex_may(a, p, case)(
        t,
    ) by {
        let (fa, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger a(f), crate::told::outcomes::drawn(seq![b], fates)]
            a(f) && crate::told::outcomes::drawn(seq![b], fates) && t
                == crate::told::outcomes::compared(
                w.env,
                w.module.tokenizers,
                shaped,
                f,
                crate::told::outcomes::in_order(fates),
            );
        assert(seq![b][0](fates[0]));
        assert(fates[0] == Ok::<Value, Stop>(Value::Str(p)));
        lemma_drawn_one(fates);
        assert(a(fa));
        if let Ok(u) = fa {
            assert(one(u) is Str);
            lemma_regex_value(w.env, w.module.tokenizers, u, p, case);
        }
    }
    lemma_wider_may_be(
        w,
        r,
        at,
        tried(w.env, w.module.tokenizers, shaped, a, seq![b]),
        regex_may(a, p, case),
    );
}

/// Whether an operator ignores letter case.
pub(super) open spec fn is_inexact(op: TextOp) -> bool {
    match op {
        TextOp::Caseless => true,
        TextOp::Contains(exact) | TextOp::Prefix(exact) | TextOp::Suffix(exact) => !exact,
        TextOp::Word(_, exact) => !exact,
        _ => false,
    }
}

/// A text that a term is read as is the one it writes with no type beside it.
proof fn lemma_text_constant(term: Term, s: Text)
    requires
        constant_in(term) == Some(Value::Str(s)),
    ensures
        constant_text(term) == Some(s),
{
    reveal(form::constant);
}

/// Whether a module's operator is the one of this string operator, with letter case counting.
pub(super) open spec fn exact_as(op: TextOp, of: Op) -> bool {
    let exact = MeansCase::Exact.formal();
    match op {
        TextOp::Caseless => of matches Op::Eq(Some(case)) && case.formal() == exact,
        TextOp::Contains(_) => of matches Op::Contains(case) && case.formal() == exact,
        TextOp::Prefix(_) => of matches Op::Prefix(case) && case.formal() == exact,
        TextOp::Suffix(_) => of matches Op::Suffix(case) && case.formal() == exact,
        TextOp::Word(part, _) => of matches Op::Word(case, tokenizer, in_it) && case.formal()
            == exact && in_it == part && tokenizer.formal() == formal::Json::Str("letters_digits"@),
        _ => false,
    }
}

/// The operator of a string operator that ignores letter case, made to count it, is read as
/// the one it looks for.
proof fn lemma_exact_looks(op: TextOp, of: Op, looked: Looked)
    requires
        is_inexact(op),
        exact_as(op, of),
        looks(op, looked, false),
    ensures
        match looked {
            Looked::Equal => means_of(of) is Eq,
            Looked::Contains => means_of(of) is Contains,
            Looked::Starts => means_of(of) is Prefix,
            Looked::Ends => means_of(of) is Suffix,
            Looked::Word(part) => means_of(of) == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
        },
{
}

/// What the test of two texts made small comes to is what KQL's operator does of a needle
/// that is not of ASCII: both texts are made small.
proof fn lemma_lowered_close(
    q: Asked,
    written: Text,
    a: Comes,
    tl: Type,
    s: Text,
    looked: Looked,
    negated: bool,
    how: means::Op,
    missing: Truth,
)
    requires
        text_operator(written) == Some((looked, false, negated)),
        !loose(tl),
        match looked {
            Looked::Equal => how is Eq,
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
        },
        s.len() > 0,
        !ascii_text(s),
        missing == (if negated {
            Truth::True
        } else {
            Truth::False
        }),
        texts_only(value_converted(q, a, tl, Type::Str)),
    ensures
        forall|t: Fate<Said>| #[trigger]
            tried(
                q.env,
                q.own,
                text_shape(how, MeansCase::Exact, missing, negated),
                lowered_comes(q.env, value_converted(q, a, tl, Type::Str)),
                seq![lowered_comes(q.env, just(Value::Str(s)))],
            )(t) ==> on_text_may(
                q,
                written,
                a,
                tl,
                just(Value::Str(s)),
                Type::Str,
                Some(Value::Str(s)),
            )(t),
{
    reveal(opentide_semantics::unicode::unicode_lower);
    let shaped = text_shape(how, MeansCase::Exact, missing, negated);
    let x = value_converted(q, a, tl, Type::Str);
    let b = just(Value::Str(s));
    let lo = unicode_lower(s, false);
    assert(lo.len() == s.len());
    assert(value_converted(q, b, Type::Str, Type::Str) == b);
    let positive = of_texts(q, looked, false, x, b);
    assert forall|t: Fate<Said>| #[trigger]
        tried(q.env, q.own, shaped, lowered_comes(q.env, x), seq![lowered_comes(q.env, b)])(
            t,
        ) implies on_text_may(q, written, a, tl, b, Type::Str, Some(Value::Str(s)))(t) by {
        let (fa, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger lowered_comes(q.env, x)(f), crate::told::outcomes::drawn(seq![lowered_comes(q.env, b)], fates)]
            lowered_comes(q.env, x)(f) && crate::told::outcomes::drawn(
                seq![lowered_comes(q.env, b)],
                fates,
            ) && t == crate::told::outcomes::compared(
                q.env,
                q.own,
                shaped,
                f,
                crate::told::outcomes::in_order(fates),
            );
        let fb = fates[0];
        assert(seq![lowered_comes(q.env, b)][0](fates[0]));
        // The needle made small.
        let fates_b = choose|fs: Seq<Fate<Value>>|
            #![trigger crate::told::outcomes::drawn(seq![b], fs)]
            crate::told::outcomes::drawn(seq![b], fs) && fb
                == match crate::told::outcomes::in_order(fs) {
                Ok(values) => crate::told::outcomes::called(q.env, simple_lower(), false)(values),
                Err(stop) => Err(stop),
            };
        assert(seq![b][0](fates_b[0]));
        assert(fates_b[0] == Ok::<Value, Stop>(Value::Str(s)));
        lemma_drawn_one(fates_b);
        lemma_simple(q.env, Value::Str(s), nothing_own());
        lemma_has_text(Value::Str(s));
        assert(fb == Ok::<Value, Stop>(Value::Str(lo)));
        lemma_drawn_one_of(fates);
        // The text made small.
        let fates_a = choose|fs: Seq<Fate<Value>>|
            #![trigger crate::told::outcomes::drawn(seq![x], fs)]
            crate::told::outcomes::drawn(seq![x], fs) && fa
                == match crate::told::outcomes::in_order(fs) {
                Ok(values) => crate::told::outcomes::called(q.env, simple_lower(), false)(values),
                Err(stop) => Err(stop),
            };
        assert(seq![x][0](fates_a[0]));
        let f0 = fates_a[0];
        match f0 {
            Ok(u) => {
                lemma_drawn_one(fates_a);
                lemma_simple(q.env, u, nothing_own());
                lemma_has_text(u);
                assert(x(Ok(u)));
                assert(one(u) is Str);
                let small = Value::Str(unicode_lower(text_in(u), false));
                assert(fa == Ok::<Value, Stop>(small));
                assert(one(small) is Str);
                lemma_drawn_one(fates);
                lemma_text_value(q, small, lo, looked, how, MeansCase::Exact, missing, negated);
                let g: Fate<Said> = Ok(
                    said(
                        super::meaning::texts::held(
                            q,
                            looked,
                            MeansCase::Exact,
                            text_in(small),
                            lo,
                        ),
                    ),
                );
                assert(text_in(small) == unicode_lower(text_in(u), false));
                assert(positive(g)) by {
                    assert(x(Ok(u)));
                    assert(b(Ok::<Value, Stop>(Value::Str(s))));
                    assert(super::meaning::values::pair(
                        x,
                        b,
                        Ok(u),
                        Ok::<Value, Stop>(Value::Str(s)),
                    ));
                    assert(text_in(Value::Str(s)) == s);
                }
                if negated {
                    assert(t == crate::told::exact::turned(g));
                } else {
                    assert(t == g);
                }
            },
            Err(stop) => {
                lemma_in_order_err(fates_a);
                assert(fa == Err::<Value, Stop>(stop));
                lemma_drawn_one_of(fates);
                let g: Fate<Said> = Err(stop);
                assert(positive(g)) by {
                    assert(x(Err::<Value, Stop>(stop)));
                    assert(super::meaning::values::pair(
                        x,
                        b,
                        Err(stop),
                        Ok::<Value, Stop>(Value::Str(s)),
                    ));
                }
                assert(t == g);
                if negated {
                    assert(t == crate::told::exact::turned(g));
                }
            },
        }
    }
}

/// The one of a list of one that stops stops it.
proof fn lemma_in_order_err(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 1,
        fates[0] is Err,
    ensures
        crate::told::outcomes::in_order(fates) == Err::<Seq<Value>, Stop>(fates[0]->Err_0),
{
    reveal_with_fuel(opentide_semantics::env::each, 3);
}

/// An outcome of one value that comes of one that is an outcome.
proof fn lemma_drawn_one_of(fates: Seq<Fate<Value>>)
    requires
        fates.len() == 1,
    ensures
        fates[0] is Ok ==> crate::told::outcomes::in_order(fates) == Ok::<Seq<Value>, Stop>(
            seq![fates[0]->Ok_0],
        ),
{
    if fates[0] is Ok {
        lemma_drawn_one(fates);
    }
}

/// Whether an operator looks for a text in another.
pub(super) open spec fn is_looking(op: TextOp) -> bool {
    match op {
        TextOp::Caseless | TextOp::Contains(_) | TextOp::Prefix(_) | TextOp::Suffix(_) => true,
        TextOp::Word(..) => true,
        _ => false,
    }
}

/// Which operators of texts say no, by their first letters.
proof fn lemma_unnegated(written: Text)
    ensures
        text_operator(written) matches Some((looked, cs, negated)) ==> negated == negated_as(
            written,
        ),
        text_operator("!~"@) matches Some((l, c, n)) && n && text_operator("=~"@) == Some(
            (l, c, false),
        ),
        text_operator("!contains"@) matches Some((l, c, n)) && n && text_operator("contains"@)
            == Some((l, c, false)),
        text_operator("notcontains"@) matches Some((l, c, n)) && n && text_operator("contains"@)
            == Some((l, c, false)),
        text_operator("notlike"@) matches Some((l, c, n)) && n && text_operator("like"@) == Some(
            (l, c, false),
        ),
        text_operator("!contains_cs"@) matches Some((l, c, n)) && n && text_operator("contains_cs"@)
            == Some((l, c, false)),
        text_operator("notcontainscs"@) matches Some((l, c, n)) && n && text_operator("containscs"@)
            == Some((l, c, false)),
        text_operator("notlikecs"@) matches Some((l, c, n)) && n && text_operator("likecs"@)
            == Some((l, c, false)),
        text_operator("!startswith"@) matches Some((l, c, n)) && n && text_operator("startswith"@)
            == Some((l, c, false)),
        text_operator("!startswith_cs"@) matches Some((l, c, n)) && n && text_operator(
            "startswith_cs"@,
        ) == Some((l, c, false)),
        text_operator("!endswith"@) matches Some((l, c, n)) && n && text_operator("endswith"@)
            == Some((l, c, false)),
        text_operator("!endswith_cs"@) matches Some((l, c, n)) && n && text_operator("endswith_cs"@)
            == Some((l, c, false)),
        text_operator("!has"@) matches Some((l, c, n)) && n && text_operator("has"@) == Some(
            (l, c, false),
        ),
        text_operator("!has_cs"@) matches Some((l, c, n)) && n && text_operator("has_cs"@) == Some(
            (l, c, false),
        ),
        text_operator("!hasprefix"@) matches Some((l, c, n)) && n && text_operator("hasprefix"@)
            == Some((l, c, false)),
        text_operator("!hasprefix_cs"@) matches Some((l, c, n)) && n && text_operator(
            "hasprefix_cs"@,
        ) == Some((l, c, false)),
        text_operator("!hassuffix"@) matches Some((l, c, n)) && n && text_operator("hassuffix"@)
            == Some((l, c, false)),
        text_operator("!hassuffix_cs"@) matches Some((l, c, n)) && n && text_operator(
            "hassuffix_cs"@,
        ) == Some((l, c, false)),
{
    reveal_strlit("!");
    reveal_strlit("!contains");
    reveal_strlit("!contains_cs");
    reveal_strlit("!endswith");
    reveal_strlit("!endswith_cs");
    reveal_strlit("!has");
    reveal_strlit("!has_cs");
    reveal_strlit("!hasprefix");
    reveal_strlit("!hasprefix_cs");
    reveal_strlit("!hassuffix");
    reveal_strlit("!hassuffix_cs");
    reveal_strlit("!startswith");
    reveal_strlit("!startswith_cs");
    reveal_strlit("!~");
    reveal_strlit(":");
    reveal_strlit("==");
    reveal_strlit("=~");
    reveal_strlit("contains");
    reveal_strlit("contains_cs");
    reveal_strlit("containscs");
    reveal_strlit("endswith");
    reveal_strlit("endswith_cs");
    reveal_strlit("has");
    reveal_strlit("has_all");
    reveal_strlit("has_any");
    reveal_strlit("has_cs");
    reveal_strlit("hasprefix");
    reveal_strlit("hasprefix_cs");
    reveal_strlit("hassuffix");
    reveal_strlit("hassuffix_cs");
    reveal_strlit("like");
    reveal_strlit("likecs");
    reveal_strlit("matches regex");
    reveal_strlit("not");
    reveal_strlit("notcontains");
    reveal_strlit("notcontainscs");
    reveal_strlit("notlike");
    reveal_strlit("notlikecs");
    reveal_strlit("startswith");
    reveal_strlit("startswith_cs");
    reveal_strlit("~");
    let (bang, not) = ("!"@, "not"@);
    assert(bang.len() == 1 && not.len() == 3);
    if text_operator(written) is Some {
        assert(written.take(1)[0] == written[0]);
        if written.len() >= 3 {
            assert(written.take(3)[0] == written[0]);
            assert(written.take(3) =~= seq![written[0], written[1], written[2]]);
        }
        assert(written.take(1) =~= seq![written[0]]);
        assert(bang =~= seq!['!']);
        assert(not =~= seq!['n', 'o', 't']);
    }
}

/// A name that is an operator that looks for a text is, for the meaning, the same one.
proof fn lemma_op_looks(plain: Text)
    ensures
        match op_named(plain) {
            Some(op) => is_looking(op) && plain != "~"@ ==> (text_operator(plain) matches Some(
                (looked, cs, negated),
            ) && !negated && looks(op, looked, cs)),
            None => true,
        },
{
    reveal_strlit("=~");
    reveal_strlit("~");
    reveal_strlit("==");
    reveal_strlit("has_any");
    reveal_strlit("has_all");
    reveal_strlit("matches regex");
    reveal_strlit("contains");
    reveal_strlit("like");
    reveal_strlit("contains_cs");
    reveal_strlit("containscs");
    reveal_strlit("likecs");
    reveal_strlit("startswith");
    reveal_strlit("startswith_cs");
    reveal_strlit("endswith");
    reveal_strlit("endswith_cs");
    reveal_strlit("has");
    reveal_strlit(":");
    reveal_strlit("has_cs");
    reveal_strlit("hasprefix");
    reveal_strlit("hasprefix_cs");
    reveal_strlit("hassuffix");
    reveal_strlit("hassuffix_cs");
    reveal_strlit("!~");
    reveal_strlit("!contains");
    reveal_strlit("notcontains");
    reveal_strlit("notlike");
    reveal_strlit("!contains_cs");
    reveal_strlit("notcontainscs");
    reveal_strlit("notlikecs");
    reveal_strlit("!startswith");
    reveal_strlit("!startswith_cs");
    reveal_strlit("!endswith");
    reveal_strlit("!endswith_cs");
    reveal_strlit("!has");
    reveal_strlit("!has_cs");
    reveal_strlit("!hasprefix");
    reveal_strlit("!hasprefix_cs");
    reveal_strlit("!hassuffix");
    reveal_strlit("!hassuffix_cs");
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Seen, is_lone_word, text_seen};

    #[test]
    fn a_word_alone_is_ascii_and_has_no_star() {
        assert!(is_lone_word("word"));
        for other in ["", "wor*", "*ord", "a*b", "wörd"] {
            assert!(!is_lone_word(other), "{other}");
        }
    }

    #[test]
    fn a_text_is_searched_where_kusto_finds_it() {
        for any in [
            "powershell",
            "10.1.2.3",
            "T1059",
            "d41d8cd9",
            "http://a.b:80",
            "true",
            "FALSE",
            "null",
            "1e5x",
        ] {
            assert!(matches!(text_seen(any, false), Seen::Any), "{any}");
        }
        for number in ["42", "-5", "0.5", "1e21", "."] {
            assert!(matches!(text_seen(number, false), Seen::Number), "{number}");
            assert!(matches!(text_seen(number, true), Seen::Unsure), "{number}");
        }
        for unsure in [
            "tru", "ALSE", "a\"b", "a,b", "a\\b", "[z]", ":80", "é", "a\tb",
        ] {
            assert!(matches!(text_seen(unsure, false), Seen::Unsure), "{unsure}");
        }
        assert!(matches!(text_seen("nul", true), Seen::Unsure));
        assert!(matches!(text_seen("10.1.2.3", true), Seen::Any));
    }
}

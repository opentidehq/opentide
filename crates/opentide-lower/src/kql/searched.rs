//! Tests of texts, over terms already made: the string operators, a search of the
//! whole row, and regular expressions.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::compared::{folds, settled};
use super::convert::{begins, converted, ends, on_row, text_of, texts_of, without_flag};
use super::literal;
use super::rows::{given, made};
use super::types::Type;
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
use crate::profile::Profile;
use crate::words::{As, Case, Dialect, Elements, Quantor, Span as Whole, Truth, WordPart};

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

/// The operator that a text is, `None` for one that is none.
pub(super) fn text_op(plain: &str) -> Option<TextOp> {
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

/// `contains` and its other names. `like` is an old name of `contains`: `*` and
/// `%` stand for themselves.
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
fn negates(written: &str) -> bool {
    begins(written, "!") || begins(written, "not")
}

/// A test of a text with a string operator, which `written` may negate.
pub(super) fn on_text(
    profile: &Profile,
    op: TextOp,
    written: &str,
    tested: (Term, Type),
    values: Vec<(Term, Type)>,
    matching: Quantor,
) -> Predicate {
    let negated = negates(written);
    let missing = if negated { Truth::True } else { Truth::False };
    let whole_row = on_row(&tested.0);
    // A dynamic value is a list of them, or else its text.
    let listed = matches!(op, TextOp::Listed) || ends(written, "in~");
    let values = as_texts(profile, values, listed);
    let Some((operator, searched)) = operator(profile, op, &values) else {
        return pattern(profile, tested, values, written);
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
            return settled(profile, tested, values, !negated).written(written);
        }
        return in_row(tested.0, operator, values, negated).written(written);
    }
    let emptied = if matches!(operator, Op::Word(..)) {
        emptied(values, matching, missing)
    } else {
        Emptied::Left(values, None)
    };
    let (values, or_empty) = match emptied {
        Emptied::Settled(values) => {
            let test = settled(profile, tested, values, !negated);
            return with_present(present, negated, test.written(written));
        }
        Emptied::Left(values, or_empty) => (values, or_empty),
    };
    let term = tested_text(profile, tested, searched, &values);
    let test = Predicate::test(term, operator, values, missing)
        .matching(matching)
        .written(written);
    with_present(present, negated, joined(negated, test, or_empty))
}

/// The values as texts; a list stays a list, and one of no known type stays.
fn as_texts(profile: &Profile, values: Vec<(Term, Type)>, listed: bool) -> Vec<Term> {
    let mut texts = Vec::with_capacity(values.len());
    for (value, ty) in values {
        texts.push(
            if matches!(ty, Type::Unknown) || (listed && ty.is_loose()) {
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

/// The letter case of a test.
fn folding(profile: &Profile, values: &[Term], exact: bool) -> Choice<Case> {
    if exact {
        Choice::of(Case::Exact)
    } else {
        folds(profile, values)
    }
}

/// A test of a word of a text.
fn by_words(case: Choice<Case>, part: WordPart) -> Op {
    Op::Word(case, Choice::of("letters_digits"), part)
}

/// Whether a value is, or has among its texts, the empty one; `None` where its
/// texts are not known.
fn has_empty(of: &Term) -> Option<bool> {
    let texts = texts_of(of)?;
    let mut i = 0;
    while i < texts.len() {
        if texts[i].is_empty() {
            return Some(true);
        }
        i += 1;
    }
    Some(false)
}

/// Whether a value's texts are known, and each is empty.
fn only_empty(of: &Term) -> bool {
    let Some(texts) = texts_of(of) else {
        return false;
    };
    let mut i = 0;
    while i < texts.len() {
        if !texts[i].is_empty() {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether some value is known to have the empty text.
fn has_empty_one(values: &[Term]) -> bool {
    let mut i = 0;
    while i < values.len() {
        if matches!(has_empty(&values[i]), Some(true)) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some value may have the empty text.
fn may_have_empty(values: &[Term]) -> bool {
    let mut i = 0;
    while i < values.len() {
        if !matches!(has_empty(&values[i]), Some(false)) {
            return true;
        }
        i += 1;
    }
    false
}

/// What the empty text makes of a test by words: every text has it as a word.
enum Emptied {
    /// No text can change what the test gives; these are still read.
    Settled(Vec<Term>),
    /// The values to test, and the test that one not known yet is empty.
    Left(Vec<Term>, Option<Predicate>),
}

/// See [`Emptied`].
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
fn not_only_empty(values: Vec<Term>) -> Vec<Term> {
    let mut left = Vec::with_capacity(values.len());
    for value in values {
        if !only_empty(&value) {
            left.push(value);
        }
    }
    left
}

/// The values whose texts are not known.
fn not_known(values: &[Term]) -> Vec<Term> {
    let mut open = Vec::new();
    let mut i = 0;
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
fn tested_text(profile: &Profile, tested: (Term, Type), searched: bool, values: &[Term]) -> Term {
    let (term, ty) = tested;
    if ty.is_loose() && searched {
        let row = if all_plain(values) {
            "dynamic::search"
        } else {
            "dynamic::search::other"
        };
        made(profile, "conversion", row, vec![given(term)])
    } else {
        converted(profile, term, ty, Type::Str)
    }
}

/// Whether every value is of texts that [`is_plain`].
fn all_plain(values: &[Term]) -> bool {
    let mut i = 0;
    while i < values.len() {
        let Some(texts) = texts_of(&values[i]) else {
            return false;
        };
        let mut n = 0;
        while n < texts.len() {
            if !is_plain(texts[n]) {
                return false;
            }
            n += 1;
        }
        i += 1;
    }
    true
}

/// Whether a byte is a letter of ASCII.
fn is_letter(byte: u8) -> bool {
    byte.is_ascii_alphabetic()
}

/// Whether a text is one that JSON writes as it is and no number or word of
/// JSON holds: then the text of any dynamic value answers a search for it.
fn is_plain(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut letter = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if is_letter(b) {
            letter = true;
        } else if !(b == b'_' || b == b' ' || b == b'-' || b == b'.' || b == b'/' || b == b'@') {
            return false;
        }
        i += 1;
    }
    bytes.len() > 1 && letter && !in_a_json_word(text)
}

/// Whether a text, in any letter case, is a part of a word of JSON.
fn in_a_json_word(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    "true".contains(&lower) || "false".contains(&lower) || "null".contains(&lower)
}

/// The test, negated where the operator is, with the test of an empty value.
fn joined(negated: bool, test: Predicate, or_empty: Option<Predicate>) -> Predicate {
    match or_empty {
        Some(empty) if negated => Predicate::all(vec![test.negated(), empty.negated()]),
        Some(empty) => Predicate::some_of(vec![test, empty]),
        None if negated => test.negated(),
        None => test,
    }
}

/// The test, which a missing value does not meet where it has to be there.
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
fn in_row(row: Term, op: Op, values: Vec<Term>, negated: bool) -> Predicate {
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
fn numbers_in(values: &[Term]) -> Option<Vec<Term>> {
    let mut numbers = Vec::new();
    let mut i = 0;
    while i < values.len() {
        if let Some(number) = literal::searched(text_of(&values[i])?) {
            numbers.push(Term::constant(number));
        }
        i += 1;
    }
    Some(numbers)
}

/// A test of any column of the row.
fn row_test(row: Term, op: Op, values: Vec<Term>, negated: bool) -> Predicate {
    let missing = if negated { Truth::True } else { Truth::False };
    let test = Predicate::test(row, op, values, missing).elements(Elements::Any);
    if negated { test.negated() } else { test }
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
pub(super) fn anywhere(profile: &Profile, text: &str, exact: bool) -> Predicate {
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
    on_text(profile, op, written, row, values, Quantor::Any)
}

/// The operator that a `search` is, by where its `*` stand, and its name.
fn searched_as(from: bool, to: bool, exact: bool) -> (TextOp, &'static str) {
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
fn unflagged(of: &Term) -> Option<Term> {
    Some(Term::text(without_flag(text_of(of)?)?))
}

/// `matches regex`: RE2's grammar, anywhere in the text. A leading `(?i)` is
/// the letter case.
fn pattern(
    profile: &Profile,
    tested: (Term, Type),
    mut values: Vec<Term>,
    written: &str,
) -> Predicate {
    let whole_row = on_row(&tested.0);
    let mut case = Case::Exact;
    let rest = if values.len() == 1 {
        unflagged(&values[0])
    } else {
        None
    };
    if let Some(rest) = rest {
        case = Case::Simple;
        values = vec![rest];
    }
    let op = Op::Regex(Choice::of(case), Dialect::Re2, "", Whole::Part);
    if whole_row {
        return in_row(tested.0, op, values, false).written(written);
    }
    let term = converted(profile, tested.0, tested.1, Type::Str);
    Predicate::test(term, op, values, Truth::False).written(written)
}

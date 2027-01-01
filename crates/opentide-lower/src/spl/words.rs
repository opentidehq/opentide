//! The words of an event's text in `search`: a word, a phrase, `TERM(x)` and `CASE(x)`.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::compared::{lemma_asked, lemma_both, lemma_both_of, lemma_either, lemma_one_text};
use super::cuts;
use super::expression::is;
#[cfg(verus_keep_ghost)]
use super::expression::{asks, on_text};
#[cfg(verus_keep_ghost)]
use super::meaning::{On, field, known_of, plain as as_splunk_has, terms};
use super::plain::{At, Directive};
use super::settled;
#[cfg(verus_keep_ghost)]
use super::table::Kind;
use super::table::Table;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, box_says, lemma_dressed_term, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, argument_gives, lemma_all_tells, lemma_any_tells, lemma_box_gives, lemma_literal_tells,
    lemma_settle_tells, lemma_text_worth, lemma_truth_tells, says_so, tells, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::{Case, Truth, WordPart};
#[cfg(verus_keep_ghost)]
use crate::words::{Depends, OnFailure, Repeats};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, contains, fold, has_word, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
use vstd::prelude::*;

/// Whether a character is no breaker: the others are the minor breakers of
/// `segmenters.conf`, `/:=@.$#%\_-`, and the major ones, `[ ] < > ( ) { } | ! ; , ' " * & ?
/// +`, white space, control characters and all beyond ASCII (measured).
#[verus_spec(r => ensures r == cuts::word_mark(c))]
fn in_word(c: char) -> bool {
    matches!(c, 'a'..='z' | 'A'..='Z' | '0'..='9' | '^' | '`' | '~')
}

/// Whether a character is a minor breaker.
#[verus_spec(r => ensures r == cuts::minor_mark(c))]
fn is_minor(c: char) -> bool {
    matches!(
        c,
        '/' | ':' | '=' | '@' | '.' | '-' | '$' | '#' | '%' | '\\' | '_'
    )
}

/// The small letter of a letter from A to Z, and any other character as it is.
#[verus_spec(r => ensures r == ascii_lower(c))]
#[expect(clippy::cast_possible_truncation, reason = "a letter from A to Z")]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "Verus has no specification of `is_ascii_uppercase`"
)]
fn small(c: char) -> char {
    if matches!(c, 'A'..='Z') {
        (c as u32 + 32) as u8 as char
    } else {
        c
    }
}

verus! {

/// A code of a major breaker begins here: `%20`, `%21`, `%26`, `%28`, `%29`, `%2b`,
/// `%2c`, `%2520`, `%2526`, `%3a`, `%3b`, `%3d`, `%5b`, `%5d`, `%7c` and `%0a`, in
/// small letters. "Each is one thing, in either letter case: `20` is no word of
/// `a%20b`, and `b` is one."
spec fn code_at(s: Text, i: int) -> bool {
    &&& 0 <= i
    &&& i + 3 <= s.len()
    &&& s[i] == '%'
    &&& {
        let (a, b) = (s[i + 1], s[i + 2]);
        ||| a == '2' && (b == '0' || b == '1' || b == '6' || b == '8' || b == '9' || b == 'b' || b
            == 'c')
        ||| a == '3' && (b == 'a' || b == 'b' || b == 'd')
        ||| a == '5' && (b == 'b' || b == 'd')
        ||| a == '7' && b == 'c'
        ||| a == '0' && b == 'a'
        ||| a == '2' && b == '5' && i + 5 <= s.len() && s[i + 3] == '2' && (s[i + 4] == '0' || s[i
            + 4] == '6')
    }
}

} // verus!

/// Whether a code of a major breaker begins at a place.
#[verus_spec(r =>
    requires at < s@.len(),
    ensures r == code_at(fold(Case::Ascii, s@), at as int),
)]
fn is_code(s: &[char], at: usize) -> bool {
    proof! {
        reveal(fold);
    }
    if s.len() - at < 3 || s[at] != '%' {
        return false;
    }
    let (a, b) = (small(s[at + 1]), small(s[at + 2]));
    match (a, b) {
        ('2', '0' | '1' | '6' | '8' | '9' | 'b' | 'c')
        | ('3', 'a' | 'b' | 'd')
        | ('5', 'b' | 'd')
        | ('7', 'c')
        | ('0', 'a') => true,
        ('2', '5') => {
            s.len() - at >= 5 && s[at + 3] == '2' && (s[at + 4] == '0' || s[at + 4] == '6')
        }
        _ => false,
    }
}

verus! {

/// Whether a major breaker begins at a place of a text.
spec fn major_at(t: Text, i: int) -> bool {
    ||| t[i] != '*' && !cuts::word_mark(t[i]) && !cuts::minor_mark(t[i])
    ||| t[i] == '-' && i + 1 < t.len() && t[i + 1] == '-'
    ||| code_at(fold(Case::Ascii, t), i)
}

/// A text that stands at a place of another.
spec fn occurs(s: Text, v: Text, i: int) -> bool {
    0 <= i && i + v.len() <= s.len() && s.subrange(i, i + v.len()) == v
}

proof fn lemma_occurs(s: Text, v: Text)
    ensures
        contains(s, v) == exists|i: int| #[trigger] occurs(s, v, i),
{
    if contains(s, v) {
        let i = choose|i: int| 0 <= i <= s.len() && starts(#[trigger] s.skip(i), v);
        assert(s.skip(i).take(v.len() as int) =~= s.subrange(i, i + v.len()));
        assert(occurs(s, v, i));
    }
    if exists|i: int| #[trigger] occurs(s, v, i) {
        let i = choose|i: int| #[trigger] occurs(s, v, i);
        assert(s.skip(i).take(v.len() as int) =~= s.subrange(i, i + v.len()));
        assert(starts(s.skip(i), v));
    }
}

/// The characters of a code that stands somewhere.
proof fn lemma_occurs_chars(s: Text, v: Text, i: int)
    requires
        occurs(s, v, i),
    ensures
        forall|k: int| 0 <= k < v.len() ==> s[i + k] == #[trigger] v[k],
{
    assert forall|k: int| 0 <= k < v.len() implies s[i + k] == #[trigger] v[k] by {
        assert(s.subrange(i, i + v.len())[k] == s[i + k]);
    }
}

/// One of the sixteen codes, as [`terms::has_code`] names them.
spec fn some_code(s: Text, i: int) -> bool {
    ||| occurs(s, "%2520"@, i) || occurs(s, "%2526"@, i) || occurs(s, "%20"@, i)
    ||| occurs(s, "%21"@, i) || occurs(s, "%26"@, i) || occurs(s, "%28"@, i)
    ||| occurs(s, "%29"@, i) || occurs(s, "%2b"@, i) || occurs(s, "%2c"@, i)
    ||| occurs(s, "%3a"@, i) || occurs(s, "%3b"@, i) || occurs(s, "%3d"@, i)
    ||| occurs(s, "%5b"@, i) || occurs(s, "%5d"@, i) || occurs(s, "%7c"@, i)
    ||| occurs(s, "%0a"@, i)
}

proof fn lemma_three(s: Text, v: Text, i: int, a: char, b: char)
    requires
        v.len() == 3,
        v[0] == '%',
        v[1] == a,
        v[2] == b,
        0 <= i,
        i + 3 <= s.len(),
        s[i] == '%',
        s[i + 1] == a,
        s[i + 2] == b,
    ensures
        occurs(s, v, i),
{
    assert(s.subrange(i, i + 3) =~= v);
}

proof fn lemma_five(s: Text, v: Text, i: int, c: char)
    requires
        v == seq!['%', '2', '5', '2', c],
        0 <= i,
        i + 5 <= s.len(),
        s[i] == '%',
        s[i + 1] == '2',
        s[i + 2] == '5',
        s[i + 3] == '2',
        s[i + 4] == c,
    ensures
        occurs(s, v, i),
{
    assert(s.subrange(i, i + 5) =~= v);
}

proof fn lemma_code_at(s: Text, i: int)
    ensures
        code_at(s, i) == some_code(s, i),
{
    reveal_strlit("%2520");
    reveal_strlit("%2526");
    reveal_strlit("%20");
    reveal_strlit("%21");
    reveal_strlit("%26");
    reveal_strlit("%28");
    reveal_strlit("%29");
    reveal_strlit("%2b");
    reveal_strlit("%2c");
    reveal_strlit("%3a");
    reveal_strlit("%3b");
    reveal_strlit("%3d");
    reveal_strlit("%5b");
    reveal_strlit("%5d");
    reveal_strlit("%7c");
    reveal_strlit("%0a");
    if some_code(s, i) {
        let all = seq![
            "%2520"@,
            "%2526"@,
            "%20"@,
            "%21"@,
            "%26"@,
            "%28"@,
            "%29"@,
            "%2b"@,
            "%2c"@,
            "%3a"@,
            "%3b"@,
            "%3d"@,
            "%5b"@,
            "%5d"@,
            "%7c"@,
            "%0a"@,
        ];
        let k = choose|k: int| 0 <= k < all.len() && occurs(s, #[trigger] all[k], i);
        lemma_occurs_chars(s, all[k], i);
        let v = all[k];
        assert(s[i] == v[0]);
        assert(s[i + 1] == v[1]);
        assert(s[i + 2] == v[2]);
        if v.len() == 5 {
            assert(s[i + 3] == v[3]);
            assert(s[i + 4] == v[4]);
        }
    }
    if code_at(s, i) {
        let (a, b) = (s[i + 1], s[i + 2]);
        if a == '2' && b == '0' {
            lemma_three(s, "%20"@, i, a, b);
        } else if a == '2' && b == '1' {
            lemma_three(s, "%21"@, i, a, b);
        } else if a == '2' && b == '6' {
            lemma_three(s, "%26"@, i, a, b);
        } else if a == '2' && b == '8' {
            lemma_three(s, "%28"@, i, a, b);
        } else if a == '2' && b == '9' {
            lemma_three(s, "%29"@, i, a, b);
        } else if a == '2' && b == 'b' {
            lemma_three(s, "%2b"@, i, a, b);
        } else if a == '2' && b == 'c' {
            lemma_three(s, "%2c"@, i, a, b);
        } else if a == '3' && b == 'a' {
            lemma_three(s, "%3a"@, i, a, b);
        } else if a == '3' && b == 'b' {
            lemma_three(s, "%3b"@, i, a, b);
        } else if a == '3' && b == 'd' {
            lemma_three(s, "%3d"@, i, a, b);
        } else if a == '5' && b == 'b' {
            lemma_three(s, "%5b"@, i, a, b);
        } else if a == '5' && b == 'd' {
            lemma_three(s, "%5d"@, i, a, b);
        } else if a == '7' && b == 'c' {
            lemma_three(s, "%7c"@, i, a, b);
        } else if a == '0' && b == 'a' {
            lemma_three(s, "%0a"@, i, a, b);
        } else if s[i + 4] == '0' {
            assert("%2520"@ =~= seq!['%', '2', '5', '2', '0']);
            lemma_five(s, "%2520"@, i, '0');
        } else {
            assert("%2526"@ =~= seq!['%', '2', '5', '2', '6']);
            lemma_five(s, "%2526"@, i, '6');
        }
    }
}

proof fn lemma_has_code(t: Text)
    ensures
        terms::has_code(t) == exists|i: int| #[trigger] code_at(fold(Case::Ascii, t), i),
{
    let s = fold(Case::Ascii, t);
    lemma_occurs(s, "%2520"@);
    lemma_occurs(s, "%2526"@);
    lemma_occurs(s, "%20"@);
    lemma_occurs(s, "%21"@);
    lemma_occurs(s, "%26"@);
    lemma_occurs(s, "%28"@);
    lemma_occurs(s, "%29"@);
    lemma_occurs(s, "%2b"@);
    lemma_occurs(s, "%2c"@);
    lemma_occurs(s, "%3a"@);
    lemma_occurs(s, "%3b"@);
    lemma_occurs(s, "%3d"@);
    lemma_occurs(s, "%5b"@);
    lemma_occurs(s, "%5d"@);
    lemma_occurs(s, "%7c"@);
    lemma_occurs(s, "%0a"@);
    if terms::has_code(t) {
        if contains(s, "%2520"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%2520"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%2526"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%2526"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%20"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%20"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%21"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%21"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%26"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%26"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%28"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%28"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%29"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%29"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%2b"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%2b"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%2c"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%2c"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%3a"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%3a"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%3b"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%3b"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%3d"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%3d"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%5b"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%5b"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%5d"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%5d"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%7c"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%7c"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
        if contains(s, "%0a"@) {
            let i = choose|i: int| #[trigger] occurs(s, "%0a"@, i);
            assert(some_code(s, i));
            lemma_code_at(s, i);
        }
    }
    if exists|i: int| #[trigger] code_at(s, i) {
        let i = choose|i: int| #[trigger] code_at(s, i);
        lemma_code_at(s, i);
    }
}

proof fn lemma_has_major(t: Text)
    ensures
        terms::has_major(t) == exists|i: int| 0 <= i < t.len() && #[trigger] major_at(t, i),
{
    reveal(fold);
    reveal_strlit("--");
    lemma_occurs(t, "--"@);
    lemma_has_code(t);
    let s = fold(Case::Ascii, t);
    assert(s.len() == t.len());
    if terms::has_major(t) {
        if contains(t, "--"@) {
            let i = choose|i: int| #[trigger] occurs(t, "--"@, i);
            lemma_occurs_chars(t, "--"@, i);
            assert("--"@[0] == '-' && "--"@[1] == '-');
            assert(t[i] == '-' && t[i + 1] == '-');
            assert(major_at(t, i));
        } else if terms::has_code(t) {
            let i = choose|i: int| #[trigger] code_at(s, i);
            assert(major_at(t, i));
        } else {
            let i = choose|i: int|
                0 <= i < t.len() && #[trigger] t[i] != '*' && !cuts::word_mark(t[i])
                    && !cuts::minor_mark(t[i]);
            assert(major_at(t, i));
        }
    }
    if exists|i: int| 0 <= i < t.len() && #[trigger] major_at(t, i) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] major_at(t, i);
        if t[i] == '-' && i + 1 < t.len() && t[i + 1] == '-' {
            assert(t.subrange(i, i + 2) =~= "--"@);
            assert(occurs(t, "--"@, i));
        }
    }
}

} // verus!

/// Whether a text has a major breaker, so that no term of an event has it. A `*` is a wildcard.
#[verus_spec(r => ensures r == terms::has_major(of@))]
fn is_cut(of: &str) -> bool {
    let s = characters(of);
    proof! {
        lemma_has_major(of@);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == of@,
            terms::has_major(of@) == exists|k: int| 0 <= k < of@.len() && #[trigger] major_at(of@, k),
            forall|k: int| 0 <= k < i ==> !#[trigger] major_at(of@, k),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        let major = c != '*' && !in_word(c) && !is_minor(c)
            || c == '-' && i + 1 < s.len() && s[i + 1] == '-'
            || is_code(s.as_slice(), i);
        if major {
            proof! { assert(major_at(of@, i as int)); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a text has a minor breaker.
#[verus_spec(r => ensures r == terms::has_minor(of@))]
fn has_minor_mark(of: &str) -> bool {
    let s = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == of@,
            forall|k: int| 0 <= k < i ==> !cuts::minor_mark(#[trigger] of@[k]),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        if is_minor(s[i]) {
            proof! { assert(cuts::minor_mark(of@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// What a word of an event is, by what is looked for.
#[verus_verify]
#[derive(Clone, Copy)]
enum Cut {
    /// Words with a breaker between them, a phrase: the text is compared, where a code of a
    /// major breaker is no more than its characters. `cmd.exe` is not in `%20cmd.exe`.
    Written,
    /// One word: the index has it, where a code parts words.
    Indexed,
    /// `TERM(x)` with a minor breaker: what stands between two major breakers. A word right
    /// after a code is glued to it, as the text is compared too.
    Term,
}

verus! {

spec fn cut_name(of: Cut) -> Text {
    match of {
        Cut::Written => cuts::WRITTEN_NAME@,
        Cut::Indexed => cuts::INDEXED_NAME@,
        Cut::Term => cuts::TERM_NAME@,
    }
}

spec fn cut_pattern(of: Cut) -> Text {
    match of {
        Cut::Written => cuts::WRITTEN@,
        Cut::Indexed => cuts::INDEXED@,
        Cut::Term => cuts::TERM@,
    }
}

/// Whether a module spells the tokenizers that it declares as a search does: `own` of each
/// name of `cuts`, those that the lowering asked for, is the pattern of that name. A module
/// declares only those it uses.
pub open spec fn spelled(cuts: Map<Text, Text>, own: Map<Text, Text>) -> bool {
    &&& cuts.contains_key(cuts::WRITTEN_NAME@) ==> own.contains_key(cuts::WRITTEN_NAME@)
        && own[cuts::WRITTEN_NAME@] == cuts::WRITTEN@
    &&& cuts.contains_key(cuts::INDEXED_NAME@) ==> own.contains_key(cuts::INDEXED_NAME@)
        && own[cuts::INDEXED_NAME@] == cuts::INDEXED@
    &&& cuts.contains_key(cuts::TERM_NAME@) ==> own.contains_key(cuts::TERM_NAME@)
        && own[cuts::TERM_NAME@] == cuts::TERM@
}

/// Whether tokenizers have the patterns of a search themselves.
#[verifier::opaque]
pub(in crate::spl) open spec fn well_spelled(cuts: Map<Text, Text>) -> bool {
    spelled(cuts, cuts)
}

/// Every name of `less` is one of `more`, cuts being only added, and each that is added has the
/// pattern of its name.
pub(super) open spec fn within(less: Map<Text, Text>, more: Map<Text, Text>) -> bool {
    &&& forall|name: Text| #[trigger] less.contains_key(name) ==> more.contains_key(name)
    &&& well_spelled(less) ==> well_spelled(more)
}

/// No tokenizer has another pattern.
pub(in crate::spl) proof fn lemma_none_spelled()
    ensures
        well_spelled(Map::<Text, Text>::empty()),
{
    reveal(well_spelled);
}

/// The three ways to cut have names of their own.
proof fn lemma_cut_names()
    ensures
        cuts::WRITTEN_NAME@ != cuts::INDEXED_NAME@,
        cuts::WRITTEN_NAME@ != cuts::TERM_NAME@,
        cuts::INDEXED_NAME@ != cuts::TERM_NAME@,
{
    reveal_strlit("spl::word");
    reveal_strlit("spl::indexed");
    reveal_strlit("spl::term");
    assert(cuts::INDEXED_NAME@.len() != cuts::WRITTEN_NAME@.len());
    assert(cuts::INDEXED_NAME@.len() != cuts::TERM_NAME@.len());
    assert(cuts::TERM_NAME@[5] != cuts::WRITTEN_NAME@[5]);
}

/// A tokenizer that is declared has the pattern of its name.
proof fn lemma_one_more_cut(cuts: Map<Text, Text>, cut: Cut)
    ensures
        within(cuts, cuts.insert(cut_name(cut), cut_pattern(cut))),
{
    reveal(well_spelled);
    lemma_cut_names();
}

/// What is spelled for more cuts is spelled for fewer.
pub(super) proof fn lemma_spelled_within(
    less: Map<Text, Text>,
    more: Map<Text, Text>,
    own: Map<Text, Text>,
)
    requires
        spelled(more, own),
        within(less, more),
    ensures
        spelled(less, own),
{
}

} // verus!

#[verus_verify]
impl Cut {
    /// By whether it is `TERM`, a `*` is before it, and it has no breaker.
    #[verus_spec(r =>
        ensures
            r == if large {
                Cut::Term
            } else if !start && marks {
                Cut::Indexed
            } else {
                Cut::Written
            },
    )]
    fn of(large: bool, start: bool, marks: bool) -> Self {
        if large {
            Self::Term
        } else if !start && marks {
            // With a `*` before it, a word would be found at the end of a code.
            Self::Indexed
        } else {
            Self::Written
        }
    }

    /// What the module calls it, and the pattern of one word.
    #[verus_spec(r =>
        ensures r.0@ == cut_name(self), r.1@ == cut_pattern(self),
    )]
    fn tokenizer(self) -> (&'static str, &'static str) {
        match self {
            Self::Written => (cuts::WRITTEN_NAME, cuts::WRITTEN),
            Self::Indexed => (cuts::INDEXED_NAME, cuts::INDEXED),
            Self::Term => (cuts::TERM_NAME, cuts::TERM),
        }
    }
}

/// The characters of a text from one place to another.
#[verus_spec(r =>
    requires from <= to <= s@.len(),
    ensures r@ == s@.subrange(from as int, to as int),
)]
pub(super) fn piece(s: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    proof! { assert(out@ =~= s@.subrange(from as int, i as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            out@ == s@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(s[i]);
        i += 1;
        proof! { assert(out@ =~= s@.subrange(from as int, i as int)); }
    }
    out
}

/// A text without the backslashes that Splunk drops: each takes the character after it.
#[verus_spec(r => ensures r@ == terms::unescaped(written@))]
pub(super) fn spoken(written: &str) -> String {
    let s = characters(written);
    let mut out = String::new();
    let mut i = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(out@ + terms::unescaped(s@) =~= terms::unescaped(s@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == written@,
            out@ + terms::unescaped(s@.skip(i as int)) == terms::unescaped(s@),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        proof_decl! { let ghost (before, rest) = (out@, s@.skip(i as int)); }
        let mut c = s[i];
        i += 1;
        if c == '\\' && i < s.len() {
            c = s[i];
            i += 1;
        }
        out.push(c);
        proof! {
            if rest.len() > 1 && rest[0] == '\\' {
                assert(rest.skip(2) =~= s@.skip(i as int));
            } else {
                assert(rest.skip(1) =~= s@.skip(i as int));
            }
            let tail = terms::unescaped(s@.skip(i as int));
            assert(terms::unescaped(rest) == seq![c] + tail);
            assert(before.push(c) + tail =~= before + (seq![c] + tail));
        }
    }
    proof! {
        assert(s@.skip(s@.len() as int) =~= Seq::<char>::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    out
}

/// A word without the double quotes around the whole of it. Single quotes are characters of
/// it (measured).
#[verus_spec(r => ensures r@ == terms::unquoted(written@))]
pub(super) fn unquote(written: &str) -> String {
    let s = characters(written);
    let both = s.len() >= 2 && s[0] == '"' && s[s.len() - 1] == '"';
    let (from, to) = if both { (1, s.len() - 1) } else { (0, s.len()) };
    let bare = piece(s.as_slice(), from, to);
    proof! { assert(bare@ =~= terms::unquoted(written@)); }
    bare
}

#[verus_verify]
impl Lowering<'_> {
    /// The text of a directive, without the quotes around it; `None` where a macro, a search, a
    /// quoted part makes it one that is not known here.
    #[verus_spec(r =>
        ensures
            of.inside is None ==> r is None,
            of.inside matches Some(w) ==> (r is None <==> terms::has_quote(
                terms::unquoted(w@),
            )),
            of.inside matches Some(w) ==> (r matches Some(t) ==> t@ == terms::unescaped(
                terms::unquoted(w@),
            )),
    )]
    fn inside(of: &Directive) -> Option<String> {
        let Some(written) = &of.inside else {
            return None;
        };
        let bare = unquote(written.as_str());
        let s = characters(bare.as_str());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= s@.len(),
                s@ == bare@,
                bare@ == terms::unquoted(written@),
                of.inside matches Some(x) && x@ == written@,
                forall|k: int| 0 <= k < i ==> #[trigger] s@[k] != '"' && s@[k] != '`',
            decreases s@.len() - i,
        ))]
        while i < s.len() {
            if s[i] == '"' || s[i] == '`' {
                proof! { assert(bare@.contains(bare@[i as int])); }
                return None;
            }
            i += 1;
        }
        Some(spoken(bare.as_str()))
    }
}

verus! {

/// Whether a `*` is in a text. Opaque: what a search for one unfolds to is costly beside
/// the letters of string literals.
#[verifier::opaque]
pub open spec fn wild(t: Text) -> bool {
    t.contains('*')
}

// ---- The stars at the ends
proof fn lemma_after_stars(w: Text, lo: int)
    requires
        0 <= lo <= w.len(),
        forall|k: int| 0 <= k < lo ==> #[trigger] w[k] == '*',
        lo == w.len() || w[lo] != '*',
    ensures
        terms::after_stars(w) == w.skip(lo),
    decreases lo,
{
    if lo == 0 {
        assert(w.skip(0) =~= w);
    } else {
        assert(w[0] == '*');
        assert forall|k: int| 0 <= k < lo - 1 implies #[trigger] w.skip(1)[k] == '*' by {
            assert(w[k + 1] == '*');
        }
        lemma_after_stars(w.skip(1), lo - 1);
        assert(w.skip(1).skip(lo - 1) =~= w.skip(lo));
    }
}

proof fn lemma_before_stars(w: Text, hi: int)
    requires
        0 <= hi <= w.len(),
        forall|k: int| hi <= k < w.len() ==> #[trigger] w[k] == '*',
        hi == 0 || w[hi - 1] != '*',
    ensures
        terms::before_stars(w) == w.take(hi),
    decreases w.len() - hi,
{
    if hi == w.len() {
        assert(w.take(hi) =~= w);
    } else {
        assert(w[w.len() - 1] == '*');
        assert forall|k: int| hi <= k < w.len() - 1 implies #[trigger] w.drop_last()[k] == '*' by {
            assert(w[k] == '*');
        }
        lemma_before_stars(w.drop_last(), hi);
        assert(w.drop_last().take(hi) =~= w.take(hi));
    }
}

/// What stands between the `*`s at the ends of a word.
#[verifier::opaque]
spec fn stars_end(w: Text, lo: int, hi: int) -> bool {
    &&& 0 <= lo <= hi <= w.len()
    &&& forall|k: int| 0 <= k < lo ==> #[trigger] w[k] == '*'
    &&& forall|k: int| hi <= k < w.len() ==> #[trigger] w[k] == '*'
    &&& lo == w.len() || w[lo] != '*'
    &&& hi == lo || w[hi - 1] != '*'
}

proof fn lemma_between_stars(w: Text, lo: int, hi: int)
    requires
        stars_end(w, lo, hi),
    ensures
        terms::between_stars(w) == w.subrange(lo, hi),
{
    reveal(stars_end);
    lemma_after_stars(w, lo);
    let x = w.skip(lo);
    assert forall|k: int| hi - lo <= k < x.len() implies #[trigger] x[k] == '*' by {
        assert(w[k + lo] == '*');
    }
    lemma_before_stars(x, hi - lo);
    assert(x.take(hi - lo) =~= w.subrange(lo, hi));
}

// ---- Small letters change nothing that is asked of a word's marks
proof fn lemma_small(c: char)
    ensures
        (ascii_lower(c) == '*') == (c == '*'),
        cuts::word_mark(ascii_lower(c)) == cuts::word_mark(c),
        terms::blank(ascii_lower(c)) == terms::blank(c),
{
}

/// A text whose characters are blanks and word marks where another's are is all of
/// either exactly when that one is.
proof fn lemma_folded_marks(v: Text, fv: Text)
    requires
        v.len() == fv.len(),
        forall|k: int|
            0 <= k < v.len() ==> terms::blank(#[trigger] fv[k]) == terms::blank(v[k])
                && cuts::word_mark(fv[k]) == cuts::word_mark(v[k]),
    ensures
        terms::all_blank(fv) == terms::all_blank(v),
        terms::one_word(fv) == terms::one_word(v),
{
    if terms::all_blank(v) {
        assert forall|k: int| 0 <= k < fv.len() implies terms::blank(#[trigger] fv[k]) by {
            assert(terms::blank(v[k]));
        }
    }
    if terms::all_blank(fv) {
        assert forall|k: int| 0 <= k < v.len() implies terms::blank(#[trigger] v[k]) by {
            assert(terms::blank(fv[k]));
        }
    }
    if terms::one_word(v) {
        assert forall|k: int| 0 <= k < fv.len() implies cuts::word_mark(#[trigger] fv[k]) by {
            assert(cuts::word_mark(v[k]));
        }
    }
    if terms::one_word(fv) {
        assert forall|k: int| 0 <= k < v.len() implies cuts::word_mark(#[trigger] v[k]) by {
            assert(cuts::word_mark(fv[k]));
        }
    }
}

/// The same of a whole word in the case that counts.
proof fn lemma_folded(case: Case, w: Text, lo: int, hi: int)
    requires
        case is Exact || case is Ascii,
        stars_end(w, lo, hi),
    ensures
        stars_end(fold(case, w), lo, hi),
        terms::between_stars(fold(case, w)) == fold(case, w.subrange(lo, hi)),
        terms::star_before(fold(case, w)) == terms::star_before(w),
        terms::star_behind(fold(case, w)) == terms::star_behind(w),
        terms::all_blank(fold(case, w.subrange(lo, hi))) == terms::all_blank(w.subrange(lo, hi)),
        terms::one_word(fold(case, w.subrange(lo, hi))) == terms::one_word(w.subrange(lo, hi)),
{
    hide(terms::between_stars);
    hide(terms::all_blank);
    hide(terms::one_word);
    reveal(stars_end);
    reveal(fold);
    let f = fold(case, w);
    let v = w.subrange(lo, hi);
    let fv = fold(case, v);
    assert(f.len() == w.len() && fv.len() == v.len());
    assert forall|k: int| 0 <= k < w.len() implies (#[trigger] f[k] == '*') == (w[k] == '*') by {
        lemma_small(w[k]);
    }
    assert forall|k: int| 0 <= k < v.len() implies terms::blank(#[trigger] fv[k]) == terms::blank(
        v[k],
    ) && cuts::word_mark(fv[k]) == cuts::word_mark(v[k]) by {
        lemma_small(v[k]);
    }
    assert(stars_end(f, lo, hi)) by {
        assert forall|k: int| 0 <= k < lo implies #[trigger] f[k] == '*' by {
            assert(w[k] == '*');
        }
        assert forall|k: int| hi <= k < f.len() implies #[trigger] f[k] == '*' by {
            assert(w[k] == '*');
        }
    }
    lemma_between_stars(f, lo, hi);
    assert(f.subrange(lo, hi) =~= fv);
    lemma_folded_marks(v, fv);
}

// ---- What is taken for granted
/// What is found as written is found in the index: no code of a major breaker hides a word of
/// the phrase from it (`20b.c` in `a%20b.c`, #5632).
pub open spec fn clear_of_codes(on: On, case: Case, v: Text, front: bool, behind: bool) -> bool {
    forall|i: int|
        0 <= i < listed(one(field(on, "_raw"@))).len() ==> (terms::text_of(
            #[trigger] listed(one(field(on, "_raw"@)))[i],
        ) matches Some(s) ==> (terms::cut_has(
            cuts::WRITTEN_NAME@,
            cuts::WRITTEN@,
            if front {
                crate::words::WordPart::Suffix
            } else if behind {
                crate::words::WordPart::Prefix
            } else {
                crate::words::WordPart::Whole
            },
            fold(case, s),
            v,
        ) ==> terms::indexed_too(fold(case, s), v, front, behind)))
}

/// `_raw` is a text of the event: no element of a list has its name and it holds no time. A
/// search command reads the events as they are indexed, so this is taken for granted.
pub open spec fn raw_is_text(on: On) -> bool {
    &&& !on.cols.elements.contains_key("_raw"@)
    &&& !(known_of(on.cols, "_raw"@).kind is Time)
}

/// What a test of words takes for granted of the event and the module.
pub open spec fn heard_words(
    cuts: Map<Text, Text>,
    on: On,
    w: World,
    of: Text,
    case: Case,
) -> bool {
    &&& admits(w.module, w.env)
    &&& spelled(cuts, on.own)
    &&& raw_is_text(on)
    &&& clear_of_codes(
        on,
        case,
        fold(case, terms::between_stars(of)),
        terms::star_before(of),
        terms::star_behind(of),
    )
}

/// What [`Lowering::words`] holds for.
pub open spec fn words_hold(on: On, of: Text, large: bool, case: Case) -> bool {
    if large {
        terms::in_raw(on, Case::Ascii, |s: Text| terms::term_has(s, fold(Case::Ascii, of)))
    } else {
        terms::worded(on, of, case)
    }
}

/// `_raw` is no time, so a pattern reads it as it is.
proof fn lemma_in_raw(on: On, w: World, at: Scope, case: Case, so: spec_fn(Text) -> bool)
    requires
        crate::spl::held::fits(on, w, at),
        raw_is_text(on),
    ensures
        ({
            let all = listed(one(field(on, "_raw"@)));
            terms::in_raw(on, case, so) == exists|i: int|
                0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && so(
                    fold(case, s),
                ))
        }),
{
    reveal_strlit("_raw");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    let u = field(on, "_raw"@);
    let at_name = crate::spl::meaning::place_of(on.cols, "_raw"@);
    assert("_raw"@ != "_time"@ && "_raw"@ != "_indextime"@) by {
        assert("_raw"@.len() != "_time"@.len());
        assert("_raw"@.len() != "_indextime"@.len());
    }
    assert(at_name == crate::spl::meaning::column_of("_raw"@));
    assert(u == crate::spl::meaning::read(on, at_name));
    opentide_semantics::value::lemma_one_is_settled(
        opentide_semantics::value::column(Value::Map(on.row), at_name),
    );
    assert(one(u) == u);
    let all = listed(one(u));
    assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Time) by {
        if !(u is Missing) {
            if on.cols.known.contains_key("_raw"@) {
                assert(crate::spl::meaning::can_hold(on.cols.known["_raw"@], u));
            } else {
                assert(crate::spl::meaning::can_hold(known_of(on.cols, "_raw"@), u));
            }
        } else {
            assert(listed(u).len() == 0 || all[i] is Missing);
        }
    }
    if terms::in_raw(on, case, so) {
        let i = choose|i: int|
            0 <= i < all.len() && (terms::text_of(#[trigger] all[i]) matches Some(s) && so(
                fold(case, s),
            ));
        assert(!(all[i] is Time));
    }
    if exists|i: int|
        0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && so(fold(case, s))) {
        let i = choose|i: int|
            0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && so(fold(case, s)));
        assert(!(all[i] is Time));
        assert(as_splunk_has(all[i]) == all[i]);
    }
}

// ---- What the test of a text says of `_raw`
proof fn lemma_on_text(
    w: World,
    at: Scope,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    means_op: means::Op,
    case: Case,
    u: Value,
    v: Text,
    so: spec_fn(Text) -> bool,
)
    requires
        asks(j, of.formal(), op, given.formal()),
        on_text(op),
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means_op,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
        worth(w, of, at, u),
        worth(w, given, at, Value::Str(v)),
        forall|x: Value|
            (#[trigger] compare(
                w.env,
                w.module.tokenizers,
                asking(means_op, case, Some(As::Str)),
                x,
                Value::Str(v),
            ) is True) == (as_text(x) matches Some(s) && so(fold(case, s))),
    ensures
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> tells(
                w,
                p,
                at,
                exists|i: int|
                    0 <= i < listed(one(u)).len() && (as_text(
                        #[trigger] listed(one(u))[i],
                    ) matches Some(s) && so(fold(case, s))),
            ),
{
    lemma_asked(j, of.formal(), op, given.formal());
    lemma_both(w, at, j, of, given, op, means_op, case, Some(As::Str), u, Value::Str(v));
    let all = listed(one(u));
    let b = Value::Str(v);
    let p = asking(means_op, case, Some(As::Str));
    let (e, own) = (w.env, w.module.tokenizers);
    let one_side = exists|i: int|
        0 <= i < all.len() && compare(e, own, p, #[trigger] all[i], b) is True;
    let other = exists|i: int|
        0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && so(fold(case, s)));
    assert(one_side == other) by {
        if one_side {
            let i = choose|i: int|
                0 <= i < all.len() && compare(e, own, p, #[trigger] all[i], b) is True;
            assert(as_text(all[i]) matches Some(s) && so(fold(case, s)));
        }
        if other {
            let i = choose|i: int|
                0 <= i < all.len() && (as_text(#[trigger] all[i]) matches Some(s) && so(
                    fold(case, s),
                ));
            assert(compare(e, own, p, all[i], b) is True);
        }
    }
}

proof fn lemma_contains_one(e: Env, own: Map<Text, Text>, x: Value, v: Text, case: Case)
    ensures
        (compare(
            e,
            own,
            asking(means::Op::Contains, case, Some(As::Str)),
            x,
            Value::Str(v),
        ) is True) == (as_text(x) matches Some(s) && contains(fold(case, s), fold(case, v))),
{
    reveal(on_texts);
    lemma_one_text(x);
}

proof fn lemma_word_one(
    e: Env,
    own: Map<Text, Text>,
    x: Value,
    v: Text,
    case: Case,
    name: Text,
    part: WordPart,
)
    ensures
        (compare(
            e,
            own,
            asking(
                means::Op::Word(means::Choice::Set(name), means::Choice::Set(part)),
                case,
                Some(As::Str),
            ),
            x,
            Value::Str(v),
        ) is True) == (as_text(x) matches Some(s) && has_word(
            own,
            name,
            part,
            fold(case, s),
            fold(case, v),
        )),
{
    reveal(on_texts);
    lemma_one_text(x);
}

/// A box of a condition, as a predicate.
pub(super) proof fn lemma_boxed_tells(
    w: World,
    at: Scope,
    p: means::Predicate,
    call: means::Opaque,
    args: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        p matches means::Predicate::Truth(x) && x == means::Term::Opaque(call),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> argument_gives(w, #[trigger] call.args[i], at, args[i]),
    ensures
        tells(w, p, at, says_so(w.env, call.name, args)),
{
    lemma_box_gives(w, call, at, args);
    lemma_truth_tells(w, means::Term::Opaque(call), at, answer(w.env, call.name, args));
}

/// What Splunk says of a macro: of its name, the row and `more`.
pub(super) open spec fn macro_so(on: On, name: Text, more: Seq<Value>) -> bool {
    says_so(on.env, name, seq![crate::spl::meaning::whole_row(on)] + more)
}

/// The box of a macro that nobody gave: the row, then terms worth `more`.
pub(super) proof fn lemma_macro_tells(
    r: Predicate,
    made: Boxed,
    more: Seq<Value>,
    on: On,
    w: World,
    s: Scope,
)
    requires
        admits(w.module, w.env),
        crate::spl::held::fits(on, w, s),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && (
            x matches means::Term::Opaque(call) && box_says(made, call))),
        made.reads == Some(Depends::Args),
        made.same_answer == Some(Repeats::Always),
        made.on_failure == Some(OnFailure::Missing),
        made.args@.len() == 1 + more.len(),
        made.args@[0] == Argument::Row,
        forall|k: int|
            0 <= k < more.len() ==> (#[trigger] made.args@[k + 1] matches Argument::Of(t)
                && plainly(t.formal()) && forall|w: World, s: Scope| #[trigger]
                worth(w, t, s, more[k])),
    ensures
        true_when(w, r, s, macro_so(on, made.name@, more)),
{
    let values = seq![crate::spl::meaning::whole_row(on)] + more;
    let holds = says_so(on.env, made.name@, values);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        holds,
    ) by {
        let x = p->Truth_0;
        let call = x->Opaque_0;
        assert forall|i: int| 0 <= i < call.args.len() implies argument_gives(
            w,
            #[trigger] call.args[i],
            s,
            values[i],
        ) by {
            assert(crate::made::argument_says(made.args@[i], call.args[i]));
            if i > 0 {
                let k = i - 1;
                assert(made.args@[k + 1] == made.args@[i]);
                let t = match made.args@[i] {
                    Argument::Of(t) => t,
                    _ => arbitrary(),
                };
                assert(worth(w, t, s, more[k]));
                lemma_term_argument(w, s, made.args@[i], call.args[i], more[k], t);
            }
        }
        lemma_boxed_tells(w, s, p, call, values);
    }
}

} // verus!

verus! {

/// How `_raw` is asked for a word, in the case that counts.
spec fn has_it(of: Text, large: bool, case: Case, s: Text) -> bool {
    if large {
        terms::term_has(s, fold(case, of))
    } else {
        terms::text_has(s, fold(case, of))
    }
}

/// A word that is not nothing and no box is asked of `_raw`: enough to say how.
proof fn lemma_asked_of_raw(on: On, of: Text, large: bool, case: Case, so: spec_fn(Text) -> bool)
    requires
        large ==> case is Ascii,
        terms::between_stars(of).len() > 0,
        !wild(terms::between_stars(of)),
        !(terms::star_before(of) && terms::star_behind(of) && terms::has_blank(
            terms::between_stars(of),
        )),
        forall|i: int|
            0 <= i < listed(one(field(on, "_raw"@))).len() ==> (terms::text_of(
                #[trigger] listed(one(field(on, "_raw"@)))[i],
            ) matches Some(s) ==> has_it(of, large, case, fold(case, s)) == so(fold(case, s))),
    ensures
        words_hold(on, of, large, case) == terms::in_raw(on, case, so),
{
    hide(fold);
    hide(terms::text_has);
    hide(terms::term_has);
    hide(terms::between_stars);
    hide(terms::has_blank);
    hide(contains);
    reveal(wild);
    let all = listed(one(field(on, "_raw"@)));
    if words_hold(on, of, large, case) {
        let i = choose|i: int|
            0 <= i < all.len() && (terms::text_of(#[trigger] all[i]) matches Some(s) && has_it(
                of,
                large,
                case,
                fold(case, s),
            ));
        assert(so(fold(case, terms::text_of(all[i])->0))) by {
            assert(terms::text_of(all[i]) is Some);
        }
    }
    if terms::in_raw(on, case, so) {
        let i = choose|i: int|
            0 <= i < all.len() && (terms::text_of(#[trigger] all[i]) matches Some(s) && so(
                fold(case, s),
            ));
        assert(has_it(of, large, case, fold(case, terms::text_of(all[i])->0)));
    }
}

/// Where `*`s stand at both ends, or only white space between them, the text is looked
/// for as it is.
proof fn lemma_has_text(of: Text, large: bool, case: Case, lo: int, hi: int, s: Text)
    requires
        case is Exact || case is Ascii,
        stars_end(of, lo, hi),
        terms::star_before(of) && terms::star_behind(of) || terms::all_blank(of.subrange(lo, hi)),
        large ==> !terms::all_blank(of.subrange(lo, hi)),
    ensures
        has_it(of, large, case, s) == contains(s, fold(case, of.subrange(lo, hi))),
{
    hide(fold);
    hide(terms::between_stars);
    hide(terms::all_blank);
    hide(terms::one_word);
    hide(terms::indexed_too);
    hide(terms::cut_has);
    hide(contains);
    reveal(stars_end);
    lemma_folded(case, of, lo, hi);
}

/// Where `*`s stand at both ends, or only white space between them, the meaning looks
/// for the text.
proof fn lemma_contains_meaning(
    on: On,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
    so: spec_fn(Text) -> bool,
)
    requires
        case is Exact || case is Ascii,
        large ==> case is Ascii,
        stars_end(of, lo, hi),
        lo < of.len(),
        !wild(of.subrange(lo, hi)),
        !(terms::star_before(of) && terms::star_behind(of) && terms::has_blank(
            of.subrange(lo, hi),
        )),
        terms::star_before(of) && terms::star_behind(of) || terms::all_blank(of.subrange(lo, hi)),
        large ==> !terms::all_blank(of.subrange(lo, hi)),
        forall|x: Text| #[trigger] so(x) == contains(x, fold(case, of.subrange(lo, hi))),
    ensures
        words_hold(on, of, large, case) == terms::in_raw(on, case, so),
{
    hide(field);
    hide(terms::between_stars);
    hide(terms::has_blank);
    hide(terms::star_before);
    hide(terms::star_behind);
    hide(terms::all_blank);
    hide(terms::one_word);
    hide(clear_of_codes);
    reveal(stars_end);
    lemma_between_stars(of, lo, hi);
    assert(lo < hi) by {
        if lo == hi {
            assert(of[lo] == '*');
        }
    }
    assert forall|s: Text| #[trigger] has_it(of, large, case, s) == so(s) by {
        lemma_has_text(of, large, case, lo, hi, s);
    }
    lemma_asked_of_raw(on, of, large, case, so);
}

/// Elsewhere it is words that are looked for.
proof fn lemma_has_words(
    on: On,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
    cut: Cut,
    part: WordPart,
    s: Text,
)
    requires
        case is Exact || case is Ascii,
        stars_end(of, lo, hi),
        on.own.contains_key(cut_name(cut)) && on.own[cut_name(cut)] == cut_pattern(cut),
        !(terms::star_before(of) && terms::star_behind(of)),
        !terms::all_blank(of.subrange(lo, hi)),
        part == part_of(of),
        cut == cut_of(of, large, of.subrange(lo, hi)),
    ensures
        has_it(of, large, case, s) == (has_word(
            on.own,
            cut_name(cut),
            part,
            s,
            fold(case, of.subrange(lo, hi)),
        ) && (cut is Written ==> terms::indexed_too(
            s,
            fold(case, of.subrange(lo, hi)),
            terms::star_before(of),
            terms::star_behind(of),
        ))),
{
    hide(fold);
    hide(terms::between_stars);
    hide(terms::all_blank);
    hide(terms::one_word);
    hide(terms::indexed_too);
    hide(has_word);
    hide(contains);
    reveal(stars_end);
    lemma_folded(case, of, lo, hi);
    let fv = fold(case, of.subrange(lo, hi));
    terms::lemma_cut_has(on.own, cut_name(cut), cut_pattern(cut), part, s, fv);
}

spec fn part_of(of: Text) -> WordPart {
    if terms::star_before(of) {
        WordPart::Suffix
    } else if terms::star_behind(of) {
        WordPart::Prefix
    } else {
        WordPart::Whole
    }
}

spec fn cut_of(of: Text, large: bool, v: Text) -> Cut {
    if large {
        Cut::Term
    } else if !terms::star_before(of) && terms::one_word(v) {
        Cut::Indexed
    } else {
        Cut::Written
    }
}

/// The premise at one text of `_raw`.
proof fn lemma_clear(on: On, case: Case, of: Text, lo: int, hi: int, part: WordPart, i: int)
    requires
        case is Exact || case is Ascii,
        stars_end(of, lo, hi),
        part == part_of(of),
        clear_of_codes(
            on,
            case,
            fold(case, terms::between_stars(of)),
            terms::star_before(of),
            terms::star_behind(of),
        ),
        0 <= i < listed(one(field(on, "_raw"@))).len(),
        terms::text_of(listed(one(field(on, "_raw"@)))[i]) is Some,
        terms::cut_has(
            cuts::WRITTEN_NAME@,
            cuts::WRITTEN@,
            part,
            fold(case, terms::text_of(listed(one(field(on, "_raw"@)))[i])->0),
            fold(case, of.subrange(lo, hi)),
        ),
    ensures
        terms::indexed_too(
            fold(case, terms::text_of(listed(one(field(on, "_raw"@)))[i])->0),
            fold(case, of.subrange(lo, hi)),
            terms::star_before(of),
            terms::star_behind(of),
        ),
{
    hide(field);
    hide(fold);
    hide(terms::cut_has);
    hide(terms::indexed_too);
    hide(terms::between_stars);
    reveal(stars_end);
    lemma_between_stars(of, lo, hi);
}

/// Elsewhere it looks for words, cut as `cut` cuts.
proof fn lemma_words_meaning(
    on: On,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
    cut: Cut,
    part: WordPart,
    so: spec_fn(Text) -> bool,
)
    requires
        case is Exact || case is Ascii,
        large ==> case is Ascii,
        stars_end(of, lo, hi),
        lo < of.len(),
        on.own.contains_key(cut_name(cut)) && on.own[cut_name(cut)] == cut_pattern(cut),
        clear_of_codes(
            on,
            case,
            fold(case, terms::between_stars(of)),
            terms::star_before(of),
            terms::star_behind(of),
        ),
        !wild(of.subrange(lo, hi)),
        !(terms::star_before(of) && terms::star_behind(of)),
        !terms::all_blank(of.subrange(lo, hi)),
        part == part_of(of),
        cut == cut_of(of, large, of.subrange(lo, hi)),
        forall|x: Text| #[trigger]
            so(x) == has_word(on.own, cut_name(cut), part, x, fold(case, of.subrange(lo, hi))),
    ensures
        words_hold(on, of, large, case) == terms::in_raw(on, case, so),
{
    hide(field);
    hide(terms::between_stars);
    hide(terms::has_blank);
    hide(terms::star_before);
    hide(terms::star_behind);
    hide(terms::all_blank);
    hide(terms::one_word);
    hide(clear_of_codes);
    hide(fold);
    hide(terms::indexed_too);
    hide(has_word);
    hide(contains);
    hide(terms::cut_has);
    hide(has_it);
    reveal(stars_end);
    lemma_between_stars(of, lo, hi);
    let v = of.subrange(lo, hi);
    assert(lo < hi) by {
        if lo == hi {
            assert(of[lo] == '*');
        }
    }
    let all = listed(one(field(on, "_raw"@)));
    assert forall|i: int| 0 <= i < all.len() implies (terms::text_of(
        #[trigger] all[i],
    ) matches Some(t) ==> has_it(of, large, case, fold(case, t)) == so(fold(case, t))) by {
        if let Some(t) = terms::text_of(all[i]) {
            let s = fold(case, t);
            lemma_has_words(on, of, large, case, lo, hi, cut, part, s);
            if cut is Written && so(s) {
                assert(terms::cut_has(cuts::WRITTEN_NAME@, cuts::WRITTEN@, part, s, fold(case, v)))
                    by {
                    terms::lemma_cut_has(
                        on.own,
                        cuts::WRITTEN_NAME@,
                        cuts::WRITTEN@,
                        part,
                        s,
                        fold(case, v),
                    );
                }
                lemma_clear(on, case, of, lo, hi, part, i);
            }
        }
    }
    lemma_asked_of_raw(on, of, large, case, so);
}

} // verus!

verus! {

/// What [`Lowering::directive`] takes for granted of the event and the module: what a test
/// of words does, of what the directive holds.
pub(super) open spec fn heard_directive(
    cuts: Map<Text, Text>,
    on: On,
    w: World,
    of: Directive,
) -> bool {
    &&& admits(w.module, w.env)
    &&& spelled(cuts, on.own)
    &&& raw_is_text(on)
    &&& of.inside matches Some(inside) ==> {
        let held = terms::unescaped(terms::unquoted(inside@));
        &&& heard_words(
            cuts,
            on,
            w,
            held,
            if of.is_term {
                Case::Ascii
            } else {
                Case::Exact
            },
        )
    }
}

/// The meaning of a directive, where `loose` says that it is not of the first search
/// outside `NOT` and `OR`.
pub(super) open spec fn directive_holds(on: On, of: Directive, loose: bool) -> bool {
    terms::directive(on, of, !loose)
}

/// `TERM` with a minor breaker: the term or, where the meaning does not ask for the term
/// alone, the phrase and Splunk's word.
proof fn lemma_term_meaning(on: On, of: Directive, held: Text, first: bool)
    requires
        of.inside matches Some(inside) && held == terms::unescaped(terms::unquoted(inside@))
            && !terms::has_quote(terms::unquoted(inside@)),
        of.is_term,
        !terms::has_major(held),
        terms::has_minor(held),
        !wild(terms::between_stars(held)),
    ensures
        ({
            let term = words_hold(on, held, true, Case::Ascii);
            let phrase = words_hold(on, held, false, Case::Ascii);
            let boxed = terms::splunk_says(on, "search"@, of.text@);
            let (front, behind) = (terms::star_before(held), terms::star_behind(held));
            terms::directive(on, of, first) == if front && behind || first && !front && !behind {
                term
            } else {
                term || phrase && boxed
            }
        }),
{
    hide(field);
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::in_raw);
    hide(terms::splunk_says);
    hide(terms::star_before);
    hide(terms::star_behind);
    hide(fold);
    hide(contains);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::has_minor);
    hide(terms::between_stars);
    hide(terms::has_blank);
    hide(terms::all_blank);
    hide(terms::term_has);
    hide(terms::text_has);
    hide(terms::directive);
    lemma_term_shape(held);
    let (lo, hi) = lemma_trimmed(held);
    lemma_between_stars(held, lo, hi);
    let text_so = |s: Text| has_it(held, false, Case::Ascii, s);
    let term_so = |s: Text| has_it(held, true, Case::Ascii, s);
    lemma_asked_of_raw(on, held, false, Case::Ascii, text_so);
    lemma_asked_of_raw(on, held, true, Case::Ascii, term_so);
    if terms::star_before(held) && terms::star_behind(held) {
        assert forall|s: Text| #[trigger] term_so(s) == text_so(s) by {
            lemma_has_text(held, true, Case::Ascii, lo, hi, s);
            lemma_has_text(held, false, Case::Ascii, lo, hi, s);
        }
        assert(term_so =~= text_so);
    }
    assert(terms::directive(on, of, first) == {
        let term = terms::in_raw(on, Case::Ascii, term_so);
        let has = terms::in_raw(on, Case::Ascii, text_so);
        if first && terms::star_before(held) == terms::star_behind(held) || term {
            term
        } else if has {
            terms::splunk_says(on, "search"@, of.text@)
        } else {
            false
        }
    }) by {
        lemma_directive_said(on, of, held, first, term_so, text_so);
    }
}

/// The meaning of a `TERM` with a minor breaker, by how `_raw` is asked.
proof fn lemma_directive_said(
    on: On,
    of: Directive,
    held: Text,
    first: bool,
    term_so: spec_fn(Text) -> bool,
    text_so: spec_fn(Text) -> bool,
)
    requires
        of.inside matches Some(inside) && held == terms::unescaped(terms::unquoted(inside@))
            && !terms::has_quote(terms::unquoted(inside@)),
        of.is_term,
        !terms::has_major(held),
        terms::has_minor(held),
        !wild(terms::between_stars(held)),
        forall|s: Text| #[trigger] term_so(s) == has_it(held, true, Case::Ascii, s),
        forall|s: Text| #[trigger] text_so(s) == has_it(held, false, Case::Ascii, s),
    ensures
        ({
            let term = terms::in_raw(on, Case::Ascii, term_so);
            let has = terms::in_raw(on, Case::Ascii, text_so);
            terms::directive(on, of, first) == if first && terms::star_before(held)
                == terms::star_behind(held) || term {
                term
            } else if has {
                terms::splunk_says(on, "search"@, of.text@)
            } else {
                false
            }
        }),
{
    hide(field);
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::in_raw);
    hide(terms::splunk_says);
    hide(fold);
    hide(contains);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::has_minor);
    hide(terms::between_stars);
    hide(terms::term_has);
    hide(terms::text_has);
    reveal(wild);
    let term = |s: Text| terms::term_has(s, fold(Case::Ascii, held));
    let has = |s: Text| terms::text_has(s, fold(Case::Ascii, held));
    assert(term =~= term_so);
    assert(has =~= text_so);
}

/// The term, or the phrase and Splunk's word, where the meaning asks for that.
proof fn lemma_term_or_phrase(
    on: On,
    w: World,
    at: Scope,
    of: Directive,
    held: Text,
    loose: bool,
    j: formal::Json,
    term: formal::Json,
    all: formal::Json,
    phrase: formal::Json,
    boxed: formal::Json,
)
    requires
        of.inside matches Some(inside) && held == terms::unescaped(terms::unquoted(inside@))
            && !terms::has_quote(terms::unquoted(inside@)),
        of.is_term,
        !terms::has_major(held),
        terms::has_minor(held),
        !wild(terms::between_stars(held)),
        !(terms::star_before(held) && terms::star_behind(held)),
        loose || terms::star_before(held) || terms::star_behind(held),
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(
                term,
                ps[0],
            ) && says(all, ps[1])),
        forall|p: means::Predicate| #[trigger]
            says(all, p) ==> (p matches means::Predicate::All(ps) && ps.len() == 2 && says(
                phrase,
                ps[0],
            ) && says(boxed, ps[1])),
        true_when_of(w, term, at, words_hold(on, held, true, Case::Ascii)),
        true_when_of(w, phrase, at, words_hold(on, held, false, Case::Ascii)),
        true_when_of(w, boxed, at, terms::splunk_says(on, "search"@, of.text@)),
    ensures
        true_when_of(w, j, at, directive_holds(on, of, loose)),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::splunk_says);
    hide(field);
    hide(words_hold);
    hide(terms::directive);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::has_minor);
    hide(terms::between_stars);
    let t = words_hold(on, held, true, Case::Ascii);
    let p = words_hold(on, held, false, Case::Ascii);
    let b = terms::splunk_says(on, "search"@, of.text@);
    lemma_term_meaning(on, of, held, !loose);
    lemma_both_of(w, at, all, phrase, boxed, p, b);
    lemma_either(w, at, j, term, all, t, p && b);
}

/// [`true_when`] of a draft of a predicate.
spec fn true_when_of(w: World, j: formal::Json, at: Scope, holds: bool) -> bool {
    forall|p: means::Predicate| #[trigger] says(j, p) ==> tells(w, p, at, holds)
}

/// What a `TERM` with a minor breaker holds is a word, with no white space in it.
proof fn lemma_term_shape(held: Text)
    requires
        !terms::has_major(held),
        terms::has_minor(held),
    ensures
        terms::between_stars(held).len() > 0,
        !terms::has_blank(terms::between_stars(held)),
        !terms::all_blank(terms::between_stars(held)),
{
    reveal(stars_end);
    let i = choose|i: int| 0 <= i < held.len() && cuts::minor_mark(#[trigger] held[i]);
    assert(held[i] != '*');
    let (lo, hi) = lemma_trimmed(held);
    lemma_between_stars(held, lo, hi);
    let v = terms::between_stars(held);
    assert(lo <= i < hi);
    if terms::has_blank(v) {
        let k = choose|k: int| 0 <= k < v.len() && terms::blank(#[trigger] v[k]);
        assert(v[k] == held[k + lo]);
        assert(major_at(held, k + lo));
        lemma_has_major(held);
    }
    if terms::all_blank(v) {
        assert(terms::blank(v[0]));
    }
}

/// Every text has a first and a last character that is no `*`, or none.
proof fn lemma_trimmed(w: Text) -> (ends: (int, int))
    ensures
        stars_end(w, ends.0, ends.1),
{
    reveal(stars_end);
    let lo = lemma_first(w, 0);
    let hi = lemma_last(w, lo, w.len() as int);
    (lo, hi)
}

proof fn lemma_first(w: Text, from: int) -> (lo: int)
    requires
        0 <= from <= w.len(),
        forall|k: int| 0 <= k < from ==> #[trigger] w[k] == '*',
    ensures
        from <= lo <= w.len(),
        forall|k: int| 0 <= k < lo ==> #[trigger] w[k] == '*',
        lo == w.len() || w[lo] != '*',
    decreases w.len() - from,
{
    reveal(stars_end);
    if from == w.len() || w[from] != '*' {
        from
    } else {
        lemma_first(w, from + 1)
    }
}

proof fn lemma_last(w: Text, lo: int, from: int) -> (hi: int)
    requires
        0 <= lo <= from <= w.len(),
        forall|k: int| from <= k < w.len() ==> #[trigger] w[k] == '*',
    ensures
        lo <= hi <= from,
        forall|k: int| hi <= k < w.len() ==> #[trigger] w[k] == '*',
        hi == lo || w[hi - 1] != '*',
    decreases from - lo,
{
    reveal(stars_end);
    if from == lo || w[from - 1] != '*' {
        from
    } else {
        lemma_last(w, lo, from - 1)
    }
}

/// What an argument that is a term is worth.
pub(super) proof fn lemma_term_argument(
    w: World,
    at: Scope,
    of: Argument,
    x: means::Argument,
    v: Value,
    t: Term,
)
    requires
        of == Argument::Of(t),
        crate::made::argument_says(of, x),
        plainly(t.formal()),
        worth(w, t, at, v),
    ensures
        argument_gives(w, x, at, v),
{
}

/// A box of the lowering whose arguments are terms of these values.
proof fn lemma_box_of_terms(
    w: World,
    at: Scope,
    j: formal::Json,
    made: Boxed,
    terms: Seq<Term>,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Truth(x) && (x matches means::Term::Opaque(
                call,
            ) && box_says(made, call))),
        made.reads == Some(Depends::Args),
        made.same_answer == Some(Repeats::Always),
        made.on_failure == Some(OnFailure::Missing),
        made.args@.len() == values.len(),
        terms.len() == values.len(),
        forall|k: int|
            0 <= k < values.len() ==> #[trigger] made.args@[k] == Argument::Of(terms[k]) && plainly(
                terms[k].formal(),
            ) && worth(w, terms[k], at, values[k]),
    ensures
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> tells(w, p, at, says_so(w.env, made.name@, values)),
{
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(
        w,
        p,
        at,
        says_so(w.env, made.name@, values),
    ) by {
        let x = p->Truth_0;
        let call = x->Opaque_0;
        assert forall|k: int| 0 <= k < values.len() implies argument_gives(
            w,
            #[trigger] call.args[k],
            at,
            values[k],
        ) by {
            assert(crate::made::argument_says(made.args@[k], call.args[k]));
            lemma_term_argument(w, at, made.args@[k], call.args[k], values[k], terms[k]);
        }
        lemma_boxed_tells(w, at, p, call, values);
    }
}

/// A `TERM` with a minor breaker is not all white space.
proof fn lemma_large_not_blank(of: Text, lo: int, hi: int)
    requires
        stars_end(of, lo, hi),
        terms::has_minor(of),
    ensures
        !terms::all_blank(of.subrange(lo, hi)),
{
    reveal(stars_end);
    let i = choose|i: int| 0 <= i < of.len() && cuts::minor_mark(#[trigger] of[i]);
    assert(of[i] != '*');
    assert(lo <= i < hi);
    let v = of.subrange(lo, hi);
    assert(v[i - lo] == of[i]);
    assert(!terms::blank(v[i - lo]));
}

/// A `TERM` without a major breaker has no white space in it.
proof fn lemma_no_blank(of: Text, lo: int, hi: int)
    requires
        stars_end(of, lo, hi),
        !terms::has_major(of),
    ensures
        !terms::has_blank(of.subrange(lo, hi)),
{
    reveal(stars_end);
    let v = of.subrange(lo, hi);
    if terms::has_blank(v) {
        let k = choose|k: int| 0 <= k < v.len() && terms::blank(#[trigger] v[k]);
        assert(v[k] == of[k + lo]);
        assert(major_at(of, k + lo));
        lemma_has_major(of);
    }
}

/// What a box of words is asked of.
pub open spec fn boxed_words(u: Value, of: Text, case: Case) -> Seq<Value> {
    if case is Exact {
        seq![u, Value::Str(of), Value::Str("CASE"@)]
    } else {
        seq![u, Value::Str(of)]
    }
}

/// A draft of a predicate holds where the vendor says so of these values.
pub open spec fn says_of(w: World, r: Predicate, at: Scope, values: Seq<Value>) -> bool {
    true_when(w, r, at, says_so(w.env, "search"@, values))
}

/// A word that only Splunk can say of is one for the meaning.
proof fn lemma_words_box(
    on: On,
    w: World,
    at: Scope,
    j: formal::Json,
    of: Text,
    large: bool,
    case: Case,
)
    requires
        admits(w.module, w.env),
        on.env == w.env,
        !large,
        terms::between_stars(of).len() > 0,
        wild(terms::between_stars(of)) || terms::star_before(of) && terms::star_behind(of)
            && terms::has_blank(terms::between_stars(of)),
    ensures
        words_hold(on, of, large, case) == says_so(
            w.env,
            "search"@,
            boxed_words(field(on, "_raw"@), of, case),
        ),
{
    hide(field);
    hide(terms::between_stars);
    hide(terms::has_blank);
    hide(terms::star_before);
    hide(terms::star_behind);
    reveal(wild);
    let u = field(on, "_raw"@);
    let base = seq![u, Value::Str(of)];
    if case is Exact {
        assert(base.push(Value::Str("CASE"@)) =~= boxed_words(u, of, case));
    } else {
        assert(base =~= boxed_words(u, of, case));
    }
}

proof fn lemma_box_branch(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    raw: Term,
    of: Text,
    large: bool,
    case: Case,
)
    requires
        forall|w: World, at: Scope, u: Value|
            admits(w.module, w.env) && #[trigger] worth(w, raw, at, u) ==> says_of(
                w,
                r,
                at,
                boxed_words(u, of, case),
            ),
        forall|on: On, w: World, at: Scope|
            me.fits(table, on, w, at) && raw_is_text(on) ==> #[trigger] worth(
                w,
                raw,
                at,
                field(on, "_raw"@),
            ),
        large ==> !terms::has_blank(terms::between_stars(of)),
        terms::between_stars(of).len() > 0,
        wild(terms::between_stars(of)) || terms::star_before(of) && terms::star_behind(of) && (
        terms::has_blank(terms::between_stars(of))),
    ensures
        words_said(me, cuts, table, r, of, large, case),
{
    hide(field);
    hide(terms::between_stars);
    hide(terms::has_blank);
    hide(terms::star_before);
    hide(terms::star_behind);
    reveal(words_said);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_words(cuts, on, w, of, case) && (large ==> !wild(
            terms::between_stars(of),
        )) implies #[trigger] true_when(w, r, at, words_hold(on, of, large, case)) by {
        assert(worth(w, raw, at, field(on, "_raw"@)));
        lemma_words_box(on, w, at, r.formal(), of, large, case);
    }
}

/// Whether a draft asks whether a text has `v` in it.
closed spec fn text_asked(j: formal::Json, raw: formal::Json, v: Text, case: Case) -> bool {
    exists|op: Op, given: Term|
        {
            &&& #[trigger] asks(j, raw, op, given.formal())
            &&& op matches Op::Contains(c) && c.formal() == case.formal()
            &&& forall|x: means::Term| #[trigger]
                says_term(given.formal(), x) ==> x == means::Term::Const(Value::Str(v))
        }
}

proof fn lemma_contains_branch(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    raw: Term,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
)
    requires
        text_asked(r.formal(), raw.formal(), of.subrange(lo, hi), case),
        forall|on: On, w: World, at: Scope|
            me.fits(table, on, w, at) && raw_is_text(on) ==> #[trigger] worth(
                w,
                raw,
                at,
                field(on, "_raw"@),
            ),
        case is Exact || case is Ascii,
        large ==> case is Ascii,
        stars_end(of, lo, hi),
        lo < of.len(),
        !wild(of.subrange(lo, hi)),
        !(terms::star_before(of) && terms::star_behind(of) && terms::has_blank(
            of.subrange(lo, hi),
        )),
        terms::star_before(of) && terms::star_behind(of) || terms::all_blank(of.subrange(lo, hi)),
        large ==> !terms::all_blank(of.subrange(lo, hi)),
    ensures
        words_said(me, cuts, table, r, of, large, case),
{
    hide(field);
    reveal(words_said);
    reveal(stars_end);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_words(cuts, on, w, of, case) && (large ==> !wild(
            terms::between_stars(of),
        )) implies #[trigger] true_when(w, r, at, words_hold(on, of, large, case)) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            words_hold(on, of, large, case),
        ) by {
            let v = of.subrange(lo, hi);
            assert(worth(w, raw, at, field(on, "_raw"@)));
            let (op, given) = choose|op: Op, given: Term|
                {
                    &&& #[trigger] asks(r.formal(), raw.formal(), op, given.formal())
                    &&& op matches Op::Contains(c) && c.formal() == case.formal()
                    &&& forall|x: means::Term| #[trigger]
                        says_term(given.formal(), x) ==> x == means::Term::Const(Value::Str(v))
                };
            lemma_text_worth(w, given, at, v);
            lemma_contains_test(on, w, at, r.formal(), raw, given, op, of, large, case, lo, hi);
        }
    }
}

/// Whether a draft asks for the words of `v`, cut as `cut` cuts.
pub(super) closed spec fn cut_asked(
    j: formal::Json,
    raw: formal::Json,
    v: Text,
    case: Case,
    cut: Cut,
    part: WordPart,
) -> bool {
    exists|op: Op, given: Term|
        {
            &&& #[trigger] asks(j, raw, op, given.formal())
            &&& op matches Op::Word(c, t, p) && c.formal() == case.formal() && t.formal()
                == formal::Json::Str(cut_name(cut)) && p == part
            &&& forall|x: means::Term| #[trigger]
                says_term(given.formal(), x) ==> x == means::Term::Const(Value::Str(v))
        }
}

/// Which words are looked for, and where in them.
proof fn lemma_parts_of(
    of: Text,
    v: Text,
    lo: int,
    hi: int,
    start: bool,
    end: bool,
    marks: bool,
    large: bool,
)
    requires
        stars_end(of, lo, hi),
        lo < of.len(),
        v == of.subrange(lo, hi),
        start == (of[0] == '*'),
        end == (of[of.len() - 1] == '*'),
        marks == terms::one_word(v),
    ensures
        start == terms::star_before(of),
        end == terms::star_behind(of),
{
    reveal(stars_end);
}

proof fn lemma_words_branch(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    raw: Term,
    cut: Cut,
    part: WordPart,
    case: Case,
    of: Text,
    large: bool,
    lo: int,
    hi: int,
)
    requires
        cut_asked(r.formal(), raw.formal(), of.subrange(lo, hi), case, cut, part),
        forall|on: On, w: World, at: Scope|
            me.fits(table, on, w, at) && raw_is_text(on) ==> #[trigger] worth(
                w,
                raw,
                at,
                field(on, "_raw"@),
            ),
        case is Exact || case is Ascii,
        large ==> case is Ascii,
        stars_end(of, lo, hi),
        lo < of.len(),
        !wild(of.subrange(lo, hi)),
        !(terms::star_before(of) && terms::star_behind(of)),
        !terms::all_blank(of.subrange(lo, hi)),
        part == part_of(of),
        cut == cut_of(of, large, of.subrange(lo, hi)),
        cuts.contains_key(cut_name(cut)),
    ensures
        words_said(me, cuts, table, r, of, large, case),
{
    hide(field);
    hide(terms::between_stars);
    hide(terms::star_before);
    hide(terms::star_behind);
    hide(terms::one_word);
    hide(clear_of_codes);
    reveal(words_said);
    reveal(stars_end);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_words(cuts, on, w, of, case) && (large ==> !wild(
            terms::between_stars(of),
        )) implies #[trigger] true_when(w, r, at, words_hold(on, of, large, case)) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            words_hold(on, of, large, case),
        ) by {
            let v = of.subrange(lo, hi);
            assert(worth(w, raw, at, field(on, "_raw"@)));
            let (op, given) = choose|op: Op, given: Term|
                {
                    &&& #[trigger] asks(r.formal(), raw.formal(), op, given.formal())
                    &&& op matches Op::Word(c, t, p) && c.formal() == case.formal() && t.formal()
                        == formal::Json::Str(cut_name(cut)) && p == part
                    &&& forall|x: means::Term| #[trigger]
                        says_term(given.formal(), x) ==> x == means::Term::Const(Value::Str(v))
                };
            lemma_text_worth(w, given, at, v);
            lemma_word_test(
                on,
                w,
                at,
                r.formal(),
                raw,
                given,
                op,
                of,
                large,
                case,
                lo,
                hi,
                cut,
                part,
            );
        }
    }
}

/// The test where `_raw` is looked through for the text as it is.
proof fn lemma_contains_test(
    on: On,
    w: World,
    at: Scope,
    j: formal::Json,
    raw: Term,
    given: Term,
    op: Op,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
)
    requires
        asks(j, raw.formal(), op, given.formal()),
        op matches Op::Contains(c) && c.formal() == case.formal(),
        worth(w, raw, at, field(on, "_raw"@)),
        worth(w, given, at, Value::Str(of.subrange(lo, hi))),
        crate::spl::held::fits(on, w, at),
        raw_is_text(on),
        case is Exact || case is Ascii,
        large ==> case is Ascii,
        stars_end(of, lo, hi),
        lo < of.len(),
        !wild(of.subrange(lo, hi)),
        !(terms::star_before(of) && terms::star_behind(of) && terms::has_blank(
            of.subrange(lo, hi),
        )),
        terms::star_before(of) && terms::star_behind(of) || terms::all_blank(of.subrange(lo, hi)),
        large ==> !terms::all_blank(of.subrange(lo, hi)),
    ensures
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> tells(w, p, at, words_hold(on, of, large, case)),
{
    reveal(stars_end);
    let v = of.subrange(lo, hi);
    let so = |x: Text| contains(x, fold(case, v));
    lemma_text_op(op, case);
    assert forall|x: Value|
        (#[trigger] compare(
            w.env,
            w.module.tokenizers,
            asking(means::Op::Contains, case, Some(As::Str)),
            x,
            Value::Str(v),
        ) is True) == (as_text(x) matches Some(s) && so(fold(case, s))) by {
        lemma_contains_one(w.env, w.module.tokenizers, x, v, case);
    }
    lemma_on_text(w, at, j, raw, given, op, means::Op::Contains, case, field(on, "_raw"@), v, so);
    lemma_in_raw(on, w, at, case, so);
    lemma_contains_meaning(on, of, large, case, lo, hi, so);
}

proof fn lemma_text_op(op: Op, case: Case)
    requires
        op matches Op::Contains(c) && c.formal() == case.formal(),
    ensures
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means::Op::Contains,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
{
    case.lemma_reads();
}

/// The test where `_raw` is looked through for words.
proof fn lemma_word_test(
    on: On,
    w: World,
    at: Scope,
    j: formal::Json,
    raw: Term,
    given: Term,
    op: Op,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
    cut: Cut,
    part: WordPart,
)
    requires
        asks(j, raw.formal(), op, given.formal()),
        op matches Op::Word(c, t, p) && c.formal() == case.formal() && t.formal()
            == formal::Json::Str(cut_name(cut)) && p == part,
        worth(w, raw, at, field(on, "_raw"@)),
        worth(w, given, at, Value::Str(of.subrange(lo, hi))),
        crate::spl::held::fits(on, w, at),
        raw_is_text(on),
        case is Exact || case is Ascii,
        large ==> case is Ascii,
        stars_end(of, lo, hi),
        lo < of.len(),
        on.own.contains_key(cut_name(cut)) && on.own[cut_name(cut)] == cut_pattern(cut),
        clear_of_codes(
            on,
            case,
            fold(case, terms::between_stars(of)),
            terms::star_before(of),
            terms::star_behind(of),
        ),
        !wild(of.subrange(lo, hi)),
        !(terms::star_before(of) && terms::star_behind(of)),
        !terms::all_blank(of.subrange(lo, hi)),
        part == if terms::star_before(of) {
            WordPart::Suffix
        } else if terms::star_behind(of) {
            WordPart::Prefix
        } else {
            WordPart::Whole
        },
        cut == if large {
            Cut::Term
        } else if !terms::star_before(of) && terms::one_word(of.subrange(lo, hi)) {
            Cut::Indexed
        } else {
            Cut::Written
        },
    ensures
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> tells(w, p, at, words_hold(on, of, large, case)),
{
    hide(fold);
    hide(has_word);
    reveal(stars_end);
    let v = of.subrange(lo, hi);
    let called = cut_name(cut);
    let so = |x: Text| has_word(on.own, called, part, x, fold(case, v));
    let means_op = means::Op::Word(means::Choice::Set(called), means::Choice::Set(part));
    case.lemma_reads();
    part.lemma_reads();
    assert forall|x: Value|
        (#[trigger] compare(
            w.env,
            w.module.tokenizers,
            asking(means_op, case, Some(As::Str)),
            x,
            Value::Str(v),
        ) is True) == (as_text(x) matches Some(s) && so(fold(case, s))) by {
        lemma_word_one(w.env, w.module.tokenizers, x, v, case, called, part);
    }
    lemma_on_text(w, at, j, raw, given, op, means_op, case, field(on, "_raw"@), v, so);
    lemma_in_raw(on, w, at, case, so);
    lemma_words_meaning(on, of, large, case, lo, hi, cut, part, so);
}

} // verus!

/// Where the `*`s at the ends of a word stop.
#[verus_spec(r =>
    ensures r.0 <= r.1 <= s@.len(), stars_end(s@, r.0 as int, r.1 as int),
)]
fn ends(s: &[char]) -> (usize, usize) {
    let mut lo = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= s@.len(),
            forall|k: int| 0 <= k < lo ==> #[trigger] s@[k] == '*',
        decreases s@.len() - lo,
    ))]
    while lo < s.len() && s[lo] == '*' {
        lo += 1;
    }
    let mut hi = s.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= s@.len(),
            forall|k: int| 0 <= k < lo ==> #[trigger] s@[k] == '*',
            lo == s@.len() || s@[lo as int] != '*',
            forall|k: int| hi <= k < s@.len() ==> #[trigger] s@[k] == '*',
        decreases hi,
    ))]
    while hi > lo && s[hi - 1] == '*' {
        hi -= 1;
    }
    proof! { reveal(stars_end); }
    (lo, hi)
}

/// What a word without the `*`s at its ends is made of.
#[verus_verify]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each answers a question of its own"
)]
struct Marks {
    /// A `*` is inside.
    star: bool,
    /// White space is inside.
    blank: bool,
    /// It is white space and nothing else.
    all_blank: bool,
    /// It has no breaker.
    unbroken: bool,
}

#[verus_spec(r =>
    ensures
        r.star == wild(of@),
        r.blank == exists|k: int| 0 <= k < of@.len() && terms::blank(#[trigger] of@[k]),
        r.all_blank == forall|k: int| 0 <= k < of@.len() ==> terms::blank(#[trigger] of@[k]),
        r.unbroken == terms::one_word(of@),
)]
fn marks_of(of: &str) -> Marks {
    let n = characters(of);
    proof! { reveal(wild); }
    let mut star = false;
    let mut blank = false;
    let mut all_blank = true;
    let mut marks = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n@.len(),
            n@ == of@,
            star == exists|k: int| 0 <= k < i && #[trigger] of@[k] == '*',
            blank == exists|k: int| 0 <= k < i && terms::blank(#[trigger] of@[k]),
            all_blank == forall|k: int| 0 <= k < i ==> terms::blank(#[trigger] of@[k]),
            marks == forall|k: int| 0 <= k < i ==> cuts::word_mark(#[trigger] of@[k]),
        decreases n@.len() - i,
    ))]
    while i < n.len() {
        let c = n[i];
        if c == '*' {
            star = true;
        }
        if matches!(c, ' ' | '\t' | '\n' | '\r') {
            blank = true;
        } else {
            all_blank = false;
        }
        if !in_word(c) {
            marks = false;
        }
        i += 1;
    }
    Marks {
        star,
        blank,
        all_blank,
        unbroken: marks,
    }
}

/// A word as it is taken apart: what stands between the `*`s at its ends.
#[verus_verify]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "the proofs read where the inner part is")
)]
struct Shape {
    lo: usize,
    hi: usize,
    inner: String,
    /// A `*` is before it.
    start: bool,
    /// A `*` is behind it.
    end: bool,
    made: Marks,
}

verus! {

/// What [`shape`] gives of a word.
#[verifier::opaque]
spec fn shaped(of: Text, r: Shape) -> bool {
    &&& stars_end(of, r.lo as int, r.hi as int)
    &&& r.lo <= r.hi <= of.len()
    &&& r.inner@ == of.subrange(r.lo as int, r.hi as int)
    &&& r.start == terms::star_before(of)
    &&& r.end == terms::star_behind(of)
    &&& r.inner@.len() == 0 <==> r.lo == of.len()
    &&& r.made.star == wild(r.inner@)
    &&& r.made.unbroken == terms::one_word(r.inner@)
    &&& r.made.blank == terms::has_blank(r.inner@)
    &&& r.made.all_blank == terms::all_blank(r.inner@)
}

} // verus!

verus! {

/// What [`Lowering::words`] itself reads of them.
proof fn lemma_shape_facts(of: Text, r: Shape)
    requires
        shaped(of, r),
    ensures
        stars_end(of, r.lo as int, r.hi as int),
        r.lo <= of.len(),
        r.inner@ == of.subrange(r.lo as int, r.hi as int),
        r.inner@.len() == 0 <==> r.lo == of.len(),
        r.made.star == wild(r.inner@),
        r.start == terms::star_before(of),
        r.end == terms::star_behind(of),
        r.made.blank == terms::has_blank(r.inner@),
        r.made.all_blank == terms::all_blank(r.inner@),
{
    reveal(shaped);
}

} // verus!

#[verus_spec(r => ensures shaped(of@, r))]
fn shape(of: &str) -> Shape {
    let s = characters(of);
    let (lo, hi) = ends(s.as_slice());
    let start = !s.is_empty() && s[0] == '*';
    let end = !s.is_empty() && s[s.len() - 1] == '*';
    let inner = piece(s.as_slice(), lo, hi);
    let made = marks_of(inner.as_str());
    proof! {
        reveal(stars_end);
        if lo < s@.len() && lo == hi {
            assert(s@[lo as int] == '*');
        }
    }
    let r = Shape {
        lo,
        hi,
        inner,
        start,
        end,
        made,
    };
    proof! { reveal(shaped); }
    r
}

verus! {

/// Nothing but `*`s, or nothing: every event has it.
proof fn lemma_every_event(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Text,
    large: bool,
    case: Case,
    lo: int,
    hi: int,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
        stars_end(of, lo, hi),
        lo == of.len(),
        large ==> terms::has_minor(of),
    ensures
        words_said(me, cuts, table, r, of, large, case),
{
    reveal(words_said);
    reveal(stars_end);
    lemma_between_stars(of, lo, hi);
    if large {
        let i = choose|i: int| 0 <= i < of.len() && cuts::minor_mark(#[trigger] of[i]);
        assert(of[i] == '*');
    }
    assert forall|on: On, w: World, at: Scope| #[trigger]
        true_when(w, r, at, words_hold(on, of, large, case)) by {
        assert(words_hold(on, of, large, case));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            true,
        ) by {
            lemma_literal_tells(w, Truth::True, at);
        }
    }
}

} // verus!

verus! {

/// What [`Lowering::inside`] made of what a directive holds.
spec fn read_inside(of: Directive, read: Option<Text>) -> bool {
    match of.inside {
        None => read is None,
        Some(w) => (read is None <==> terms::has_quote(terms::unquoted(w@))) && (read matches Some(
            t,
        ) ==> t == terms::unescaped(terms::unquoted(w@))),
    }
}

/// What [`Lowering::directive`] ensures of its predicate.
spec fn said_as_meant(
    me: Lowering,
    cuts: Map<Text, Text>,
    table: Table,
    r: Predicate,
    of: Directive,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_directive(cuts, on, w, of) ==> #[trigger] true_when(
            w,
            r,
            at,
            directive_holds(on, of, me.loose),
        )
}

/// What [`Lowering::words`] ensures of its predicate.
#[verifier::opaque]
pub(super) open spec fn words_said(
    me: Lowering,
    cuts: Map<Text, Text>,
    table: Table,
    r: Predicate,
    of: Text,
    large: bool,
    case: Case,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_words(cuts, on, w, of, case) && (large ==> !wild(
            terms::between_stars(of),
        )) ==> #[trigger] true_when(w, r, at, words_hold(on, of, large, case))
}

/// What is said of words for some cuts is said for more of them, which takes more for granted.
proof fn lemma_words_grown(
    me: Lowering,
    less: Map<Text, Text>,
    more: Map<Text, Text>,
    table: Table,
    r: Predicate,
    of: Text,
    large: bool,
    case: Case,
)
    requires
        words_said(me, less, table, r, of, large, case),
        within(less, more),
    ensures
        words_said(me, more, table, r, of, large, case),
{
    reveal(words_said);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_words(more, on, w, of, case) && (large ==> !wild(
            terms::between_stars(of),
        )) implies #[trigger] true_when(w, r, at, words_hold(on, of, large, case)) by {
        lemma_spelled_within(less, more, on.own);
        assert(heard_words(less, on, w, of, case));
    }
}

/// What [`Lowering::unread`] ensures of its predicate.
spec fn boxed_said(r: Predicate, written: Text) -> bool {
    forall|on: On, w: World, at: Scope|
        admits(w.module, w.env) && crate::spl::held::fits(on, w, at) ==> #[trigger] true_when(
            w,
            r,
            at,
            terms::splunk_says(on, "search"@, written),
        )
}

proof fn lemma_said_boxed(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Directive,
    read: Option<Text>,
)
    requires
        read_inside(of, read),
        boxed_said(r, of.text@),
        read matches Some(t) ==> of.is_term && (terms::has_major(t) || terms::has_minor(t) && wild(
            terms::between_stars(t),
        )),
    ensures
        said_as_meant(me, cuts, table, r, of),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::splunk_says);
    hide(terms::has_minor);
    hide(terms::between_stars);
    hide(terms::worded);
    hide(terms::in_raw);
    hide(clear_of_codes);
    reveal(wild);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_directive(cuts, on, w, of) implies #[trigger] true_when(
        w,
        r,
        at,
        directive_holds(on, of, me.loose),
    ) by {
        assert(directive_holds(on, of, me.loose) == terms::splunk_says(on, "search"@, of.text@));
        assert(true_when(w, r, at, terms::splunk_says(on, "search"@, of.text@)));
    }
}

proof fn lemma_said_word(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Directive,
    held: Text,
    case: Case,
)
    requires
        read_inside(of, Some(held)),
        of.is_term ==> !terms::has_major(held) && !terms::has_minor(held),
        case == if of.is_term {
            Case::Ascii
        } else {
            Case::Exact
        },
        words_said(me, cuts, table, r, held, false, case),
    ensures
        said_as_meant(me, cuts, table, r, of),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::has_minor);
    hide(terms::worded);
    reveal(words_said);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_directive(cuts, on, w, of) implies #[trigger] true_when(
        w,
        r,
        at,
        directive_holds(on, of, me.loose),
    ) by {
        assert(directive_holds(on, of, me.loose) == words_hold(on, held, false, case));
        assert(true_when(w, r, at, words_hold(on, held, false, case)));
    }
}

proof fn lemma_not_empty(held: Text)
    requires
        terms::has_minor(held),
    ensures
        held.len() > 0,
{
}

proof fn lemma_said_term(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Directive,
    held: Text,
)
    requires
        read_inside(of, Some(held)),
        of.is_term,
        !terms::has_major(held),
        terms::has_minor(held),
        !wild(terms::between_stars(held)),
        words_said(me, cuts, table, r, held, true, Case::Ascii),
        terms::star_before(held) && terms::star_behind(held) || !me.loose && !terms::star_before(
            held,
        ) && !terms::star_behind(held),
    ensures
        said_as_meant(me, cuts, table, r, of),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::has_minor);
    hide(terms::between_stars);
    hide(terms::directive);
    hide(words_hold);
    reveal(words_said);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_directive(cuts, on, w, of) implies #[trigger] true_when(
        w,
        r,
        at,
        directive_holds(on, of, me.loose),
    ) by {
        lemma_term_meaning(on, of, held, !me.loose);
        assert(true_when(w, r, at, words_hold(on, held, true, Case::Ascii)));
    }
}

proof fn lemma_said_either(
    cuts: Map<Text, Text>,
    me: Lowering,
    second: Lowering,
    table: Table,
    of: Directive,
    held: Text,
    r: Predicate,
    all: Predicate,
    term: Predicate,
    phrase: Predicate,
    boxed: Predicate,
)
    requires
        read_inside(of, Some(held)),
        of.is_term,
        !terms::has_major(held),
        terms::has_minor(held),
        !wild(terms::between_stars(held)),
        !(terms::star_before(held) && terms::star_behind(held)),
        me.loose || terms::star_before(held) || terms::star_behind(held),
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            second.fits(table, on, w, at) == me.fits(table, on, w, at),
        words_said(me, cuts, table, term, held, true, Case::Ascii),
        words_said(second, cuts, table, phrase, held, false, Case::Ascii),
        boxed_said(boxed, of.text@),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && ps.len() == 2 && says(
                term.formal(),
                ps[0],
            ) && says(all.formal(), ps[1])),
        forall|p: means::Predicate| #[trigger]
            says(all.formal(), p) ==> (p matches means::Predicate::All(ps) && ps.len() == 2 && says(
                phrase.formal(),
                ps[0],
            ) && says(boxed.formal(), ps[1])),
    ensures
        said_as_meant(me, cuts, table, r, of),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::has_quote);
    hide(terms::has_major);
    hide(terms::has_minor);
    hide(terms::between_stars);
    hide(terms::directive);
    hide(terms::splunk_says);
    hide(words_hold);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_directive(cuts, on, w, of) implies #[trigger] true_when(
        w,
        r,
        at,
        directive_holds(on, of, me.loose),
    ) by {
        assert(second.fits(table, on, w, at));
        lemma_words_both(cuts, me, second, table, of, held, term, phrase, boxed, on, w, at);
        lemma_term_or_phrase(
            on,
            w,
            at,
            of,
            held,
            me.loose,
            r.formal(),
            term.formal(),
            all.formal(),
            phrase.formal(),
            boxed.formal(),
        );
    }
}

/// What the three parts hold for, at one place.
proof fn lemma_words_both(
    cuts: Map<Text, Text>,
    me: Lowering,
    second: Lowering,
    table: Table,
    of: Directive,
    held: Text,
    term: Predicate,
    phrase: Predicate,
    boxed: Predicate,
    on: On,
    w: World,
    at: Scope,
)
    requires
        of.is_term,
        terms::has_minor(held),
        !wild(terms::between_stars(held)),
        of.inside matches Some(inside) && held == terms::unescaped(terms::unquoted(inside@)),
        heard_directive(cuts, on, w, of),
        me.fits(table, on, w, at),
        second.fits(table, on, w, at),
        words_said(me, cuts, table, term, held, true, Case::Ascii),
        words_said(second, cuts, table, phrase, held, false, Case::Ascii),
        boxed_said(boxed, of.text@),
    ensures
        true_when_of(w, term.formal(), at, words_hold(on, held, true, Case::Ascii)),
        true_when_of(w, phrase.formal(), at, words_hold(on, held, false, Case::Ascii)),
        true_when_of(w, boxed.formal(), at, terms::splunk_says(on, "search"@, of.text@)),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::has_minor);
    hide(terms::between_stars);
    hide(terms::splunk_says);
    hide(words_hold);
    hide(clear_of_codes);
    reveal(words_said);
    assert(heard_words(cuts, on, w, held, Case::Ascii));
    assert(true_when(w, term, at, words_hold(on, held, true, Case::Ascii)));
    assert(true_when(w, phrase, at, words_hold(on, held, false, Case::Ascii)));
    assert(true_when(w, boxed, at, terms::splunk_says(on, "search"@, of.text@)));
}

} // verus!

/// Where in a word it is looked for.
#[verus_spec(r =>
    ensures
        r == if start {
            WordPart::Suffix
        } else if end {
            WordPart::Prefix
        } else {
            WordPart::Whole
        },
)]
fn part_for(start: bool, end: bool) -> WordPart {
    match (start, end) {
        (true, _) => WordPart::Suffix,
        (_, true) => WordPart::Prefix,
        _ => WordPart::Whole,
    }
}

/// The test that looks for a text as it is.
#[verus_spec(r => ensures text_asked(r.formal(), raw.formal(), v@, case))]
fn words_in(raw: Term, v: &str, case: Case) -> Predicate {
    proof_decl! { let ghost read = raw; }
    let value = Term::text(v);
    proof_decl! { let ghost given = value; }
    let op = Op::Contains(Choice::of(case));
    proof_decl! { let ghost asked = op; }
    let r = is(raw, op, value);
    proof! {
        assert(asks(r.formal(), read.formal(), asked, given.formal()));
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// A test this lowering does not know, with every search nested in it.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            forall|on: On, w: World, at: Scope|
                admits(w.module, w.env) && crate::spl::held::fits(on, w, at) ==> #[trigger] true_when(
                    w,
                    r,
                    at,
                    terms::splunk_says(on, "search"@, written@),
                ),
    )]
    pub(super) fn unread(&mut self, written: &str, at: &At) -> Predicate {
        let text = Term::text(written);
        proof_decl! { let ghost given = text; }
        let args = vec![Argument::Of(text), Argument::Row];
        let of = settled(Boxed::new("search", Why::Unsupported, args));
        proof_decl! { let ghost made = of; }
        let boxed = Term::boxed(of);
        proof_decl! { let ghost bare = boxed; }
        let dressed = boxed.at(at.span, &at.via);
        proof_decl! { let ghost asked = dressed; }
        let r = Predicate::truth(dressed);
        proof! {
            assert forall|on: On, w: World, sc: Scope|
                admits(w.module, w.env) && crate::spl::held::fits(on, w, sc) implies #[trigger] true_when(
                    w,
                    r,
                    sc,
                    terms::splunk_says(on, "search"@, written@),
                ) by {
                let holds = terms::splunk_says(on, "search"@, written@);
                let args = seq![Value::Str(written@), crate::spl::meaning::whole_row(on)];
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    sc,
                    holds,
                ) by {
                    let x = p->Truth_0;
                    lemma_dressed_term(asked.formal(), bare.formal(), x);
                    let call = x->Opaque_0;
                    assert(crate::made::argument_says(made.args@[0], call.args[0]));
                    assert(crate::made::argument_says(made.args@[1], call.args[1]));
                    lemma_text_worth(w, given, sc, written@);
                    lemma_term_argument(w, sc, made.args@[0], call.args[0], args[0], given);
                    lemma_boxed_tells(w, sc, p, call, args);
                }
            }
        }
        r
    }

    /// What the search looks for words in.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|on: On, w: World, at: Scope|
                self.fits(*table, on, w, at) && raw_is_text(on) ==> #[trigger] worth(w, r, at, field(on, "_raw"@)),
    )]
    fn raw_of(&self, table: &Table) -> Term {
        let read = table.read("_raw");
        proof! {
            assert forall|on: On, w: World, at: Scope| self.fits(*table, on, w, at) && raw_is_text(on) implies
                #[trigger] worth(w, read, at, field(on, "_raw"@)) by {
                assert(!on.cols.elements.contains_key("_raw"@));
                let place = crate::spl::meaning::place_of(table.layout(Map::empty()), "_raw"@);
                assert(crate::spl::meaning::place_of(on.cols, "_raw"@) == place);
                assert(worth(w, read, at, one(column(Value::Map(at.row), place))));
            }
        }
        read
    }

    /// The box of a word that only Splunk can say of.
    #[verus_spec(r =>
        requires
            plainly(raw.formal()),
        ensures
            *final(self) == *old(self),
            forall|w: World, at: Scope, u: Value|
                admits(w.module, w.env) && #[trigger] worth(w, raw, at, u) ==> says_of(
                    w,
                    r,
                    at,
                    boxed_words(u, of@, case),
                ),
    )]
    fn words_unsure(&mut self, raw: Term, of: &str, case: Case) -> Predicate {
        proof_decl! { let ghost read = raw; }
        let text = Term::text(of);
        proof_decl! { let ghost given = text; }
        let mut args = vec![Argument::Of(raw), Argument::Of(text)];
        proof_decl! { let ghost mut exact = given; }
        if matches!(case, Case::Exact) {
            let word = Term::text("CASE");
            proof! { exact = word; }
            args.push(Argument::Of(word));
        }
        let name = settled(Boxed::new("search", Why::Unsupported, args));
        proof_decl! { let ghost made = name; }
        let r = self.unsure(name);
        proof! {
            assert forall|w: World, at: Scope, u: Value|
                admits(w.module, w.env) && #[trigger] worth(w, read, at, u) implies says_of(
                    w,
                    r,
                    at,
                    boxed_words(u, of@, case),
                ) by {
                lemma_text_worth(w, given, at, of@);
                let values = boxed_words(u, of@, case);
                let held = if case is Exact {
                    seq![read, given, exact]
                } else {
                    seq![read, given]
                };
                if case is Exact {
                    lemma_text_worth(w, exact, at, "CASE"@);
                }
                lemma_box_of_terms(w, at, r.formal(), made, held, values);
            }
        }
        r
    }

    /// The test that asks for words cut one way, which the module declares.
    #[verus_spec(r =>
        ensures
            final(self).same_but_cuts(*old(self)),
            within(old(self).session.cuts(), final(self).session.cuts()),
            final(self).session.cuts().contains_key(cut_name(cut)),
            cut_asked(r.formal(), raw.formal(), v@, case, cut, part),
    )]
    fn words_cut(&mut self, raw: Term, v: &str, case: Case, cut: Cut, part: WordPart) -> Predicate {
        proof_decl! { let ghost read = raw; }
        proof! { reveal(Lowering::same_but_cuts); }
        let (name, pattern) = cut.tokenizer();
        self.session.tokenizer(name, pattern);
        proof! { lemma_one_more_cut(old(self).session.cuts(), cut); }
        let value = Term::text(v);
        proof_decl! { let ghost given = value; }
        let op = Op::Word(Choice::of(case), Choice::of(name), part);
        proof_decl! { let ghost asked = op; }
        let r = is(raw, op, value);
        proof! {
            assert(asks(r.formal(), read.formal(), asked, given.formal()));
        }
        r
    }

    /// Words of the event's text.
    #[verus_spec(r =>
        requires
            large ==> case is Ascii && terms::has_minor(of@) && !terms::has_major(of@),
            case is Exact || case is Ascii,
        ensures
            final(self).same_but_cuts(*old(self)),
            within(old(self).session.cuts(), final(self).session.cuts()),
            words_said(*old(self), final(self).session.cuts(), *table, r, of@, large, case),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn words(&mut self, of: &str, table: &Table, large: bool, case: Case) -> Predicate {
        let word = shape(of);
        proof! { lemma_shape_facts(of@, word); }
        proof_decl! { let ghost (lo, hi) = (word.lo as int, word.hi as int); }
        if word.inner.is_empty() {
            let r = Predicate::literal(Truth::True);
            proof! {
                old(self).lemma_same_self();
                lemma_every_event(self.session.cuts(), *old(self), *table, r, of@, large, case, lo, hi);
            }
            return r;
        }
        proof! {
            lemma_between_stars(of@, lo, hi);
            if large {
                lemma_no_blank(of@, lo, hi);
                lemma_large_not_blank(of@, lo, hi);
            }
        }
        let read = self.raw_of(table);
        // Splunk writes these two as others in its index, and a `*` between two
        // letters crosses words nobody lists.
        if word.made.star || (word.start && word.end) && word.made.blank {
            return self.words_box(table, read, of, large, case);
        }
        self.words_plain(table, read, of, word, large, case)
    }

    /// The box of [`Lowering::words`].
    #[verus_spec(r =>
        requires
            forall|on: On, w: World, at: Scope|
                old(self).fits(*table, on, w, at) && raw_is_text(on) ==> #[trigger] worth(
                    w,
                    read,
                    at,
                    field(on, "_raw"@),
                ),
            plainly(read.formal()),
            large ==> !terms::has_blank(terms::between_stars(of@)),
            terms::between_stars(of@).len() > 0,
            wild(terms::between_stars(of@)) || terms::star_before(of@) && terms::star_behind(of@)
                && terms::has_blank(terms::between_stars(of@)),
        ensures
            final(self).same_but_cuts(*old(self)),
            within(old(self).session.cuts(), final(self).session.cuts()),
            words_said(*old(self), final(self).session.cuts(), *table, r, of@, large, case),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names them")
    )]
    fn words_box(
        &mut self,
        table: &Table,
        read: Term,
        of: &str,
        large: bool,
        case: Case,
    ) -> Predicate {
        proof_decl! { let ghost raw = read; }
        let r = self.words_unsure(read, of, case);
        proof! {
            old(self).lemma_same_self();
            lemma_box_branch(self.session.cuts(), *old(self), *table, r, raw, of@, large, case);
        }
        r
    }

    /// What is no box of [`Lowering::words`]: the text as it is, or words cut one way.
    #[verus_spec(r =>
        requires
            forall|on: On, w: World, at: Scope|
                old(self).fits(*table, on, w, at) && raw_is_text(on) ==> #[trigger] worth(
                    w,
                    read,
                    at,
                    field(on, "_raw"@),
                ),
            case is Exact || case is Ascii,
            large ==> case is Ascii && terms::has_minor(of@),
            large ==> !terms::has_blank(word.inner@) && !terms::all_blank(word.inner@),
            shaped(of@, word),
            word.lo < of@.len(),
            !word.made.star,
            !(word.start && word.end && word.made.blank),
        ensures
            final(self).same_but_cuts(*old(self)),
            within(old(self).session.cuts(), final(self).session.cuts()),
            words_said(*old(self), final(self).session.cuts(), *table, r, of@, large, case),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names them")
    )]
    fn words_plain(
        &mut self,
        table: &Table,
        read: Term,
        of: &str,
        word: Shape,
        large: bool,
        case: Case,
    ) -> Predicate {
        proof! { reveal(shaped); }
        proof! { old(self).lemma_same_self(); }
        proof_decl! { let ghost (lo, hi) = (word.lo as int, word.hi as int); }
        let Shape {
            inner,
            start,
            end,
            made:
                Marks {
                    all_blank,
                    unbroken: marks,
                    ..
                },
            ..
        } = word;
        proof_decl! { let ghost (raw, v) = (read, inner@); }
        // White space alone is no word, and is looked for as it is (measured).
        if start && end || all_blank {
            let r = words_in(read, inner.as_str(), case);
            proof! {
                lemma_contains_branch(self.session.cuts(), *old(self),
                    *table,
                    r,
                    raw,
                    of@,
                    large,
                    case,
                    lo,
                    hi,
                );
            }
            return r;
        }
        proof! {
            lemma_parts_of(of@, v, lo, hi, start, end, marks, large);
        }
        let cut = Cut::of(large, start, marks);
        let part = part_for(start, end);
        let r = self.words_cut(read, inner.as_str(), case, cut, part);
        proof! {
            lemma_words_branch(self.session.cuts(), *old(self),
                *table,
                r,
                raw,
                cut,
                part,
                case,
                of@,
                large,
                lo,
                hi,
            );
        }
        r
    }

    /// `TERM(x)` and `CASE(x)`.
    #[verus_spec(r =>
        requires
        ensures
            final(self).same_but_cuts(*old(self)),
            within(old(self).session.cuts(), final(self).session.cuts()),
            forall|on: On, w: World, at: Scope|
                old(self).fits(*table, on, w, at) && heard_directive(final(self).session.cuts(), on, w, *of)
                    ==> #[trigger] true_when(w, r, at, directive_holds(on, *of, old(self).loose)),
    )]
    pub(super) fn directive(&mut self, of: &Directive, at: &At, table: &Table) -> Predicate {
        let whole = of.is_term;
        let inside = Self::inside(of);
        proof_decl! {
            let ghost me = *old(self);
            let ghost read = if inside is Some {
                Some(inside->0@)
            } else {
                None
            };
        }
        // No word of an event has a major breaker in it, so Splunk finds nothing; `NOT TERM(a b)`
        // drops what has the phrase all the same (measured). Neither is a test of a word.
        let Some(inside) = inside else {
            let r = self.unread(&of.text, at);
            proof! { old(self).lemma_same_self(); lemma_said_boxed(self.session.cuts(), me, *table, r, *of, read); }
            return r;
        };
        if whole && is_cut(inside.as_str()) {
            let r = self.unread(&of.text, at);
            proof! { old(self).lemma_same_self(); lemma_said_boxed(self.session.cuts(), me, *table, r, *of, read); }
            return r;
        }
        proof_decl! { let ghost held = inside@; }
        if !whole || !has_minor_mark(inside.as_str()) {
            let case = if whole { Case::Ascii } else { Case::Exact };
            let r = self.words(inside.as_str(), table, false, case);
            proof! { reveal(Lowering::same_but_cuts); lemma_said_word(self.session.cuts(), me, *table, r, *of, held, case); }
            return r;
        }
        // With a `*` inside it is Splunk's to say.
        let parts = shape(inside.as_str());
        proof! {
            lemma_shape_facts(held, parts);
            lemma_between_stars(held, parts.lo as int, parts.hi as int);
        }
        if parts.made.star {
            let r = self.unread(&of.text, at);
            proof! {
                old(self).lemma_same_self();
                reveal(Lowering::same_but_cuts);
                lemma_said_boxed(self.session.cuts(), me, *table, r, *of, read);
            }
            return r;
        }
        // With a `*` at an end it finds one or the other, by how the events were indexed
        // (measured).
        let term = self.words(inside.as_str(), table, true, Case::Ascii);
        proof_decl! { let ghost first_cuts = self.session.cuts(); }
        proof_decl! { let ghost first_part = term; }
        let chars = characters(inside.as_str());
        proof! { lemma_not_empty(held); }
        let (start, end) = (chars[0] == '*', chars[chars.len() - 1] == '*');
        if start && end || !(self.loose || start || end) {
            proof! { reveal(Lowering::same_but_cuts); lemma_said_term(self.session.cuts(), me, *table, term, *of, held); }
            return term;
        }
        // Under a `NOT` or an `OR` it finds what the phrase does (measured), and further
        // down too, unless Splunk moves it into the search that reads the index.
        proof_decl! { let ghost second = *self; }
        proof! { second.lemma_same_but_cuts(me); }
        let phrase = self.words(inside.as_str(), table, false, Case::Ascii);
        proof_decl! { let ghost third = *self; }
        proof! { third.lemma_same_but_cuts(second); }
        let only_splunk = self.unread(&of.text, at);
        proof_decl! { let ghost (second_part, boxed_part) = (phrase, only_splunk); }
        let both = vec![phrase, only_splunk];
        proof_decl! { let ghost pair = both@; }
        let both = Predicate::all(both);
        proof_decl! { let ghost all_part = both; }
        let either = vec![term, both];
        proof_decl! { let ghost outer = either@; }
        let r = Predicate::some_of(either);
        proof! {
            reveal(Lowering::same_but_cuts);
            assert(pair[0] == second_part && pair[1] == boxed_part);
            assert(outer[0] == first_part && outer[1] == all_part);
            lemma_words_grown(
                me,
                first_cuts,
                self.session.cuts(),
                *table,
                first_part,
                held,
                true,
                Case::Ascii,
            );
            lemma_said_either(self.session.cuts(), me,
                second,
                *table,
                *of,
                held,
                r,
                all_part,
                first_part,
                second_part,
                boxed_part,
            );
        }
        r
    }
}

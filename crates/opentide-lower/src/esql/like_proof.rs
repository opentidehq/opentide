//! The proofs of `LIKE` and `RLIKE`: what the patterns of one are, and what the
//! lowering does with them before it makes a test.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cased_proof::{agrees_cased, cased_said, casing_of, in_case_of, reads_under};
#[cfg(verus_keep_ghost)]
use super::compared_proof::{lemma_one_twice, single_test, terms_of, tests_these};
#[cfg(verus_keep_ghost)]
use super::condition_proof::{lemma_kept, lemma_stays_present};
#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    covered, everywhere, fits, gives_constant, gives_expr, keeps, proved, said_of, steady,
    steady_under, truth_of, worth_of, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Constant, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, each, lemma_plain_options, lemma_test, lemma_usual, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{as_known, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_regex_op, there, value_in, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Truth as Word;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Expr, Like, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_plain, tested_as};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Piece, fold, glob, pieces, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Elements, Quantor, Span, Wildcards};

verus! {

/// A character that a pattern of `LIKE` gives a meaning.
pub(super) open spec fn glob_special(c: char) -> bool {
    c == '*' || c == '?' || c == '\\'
}

/// A character that a pattern of `RLIKE` gives a meaning (Lucene's `RegExp`).
pub(super) open spec fn regex_special(c: char) -> bool {
    c == '.' || c == '?' || c == '+' || c == '*' || c == '|' || c == '{' || c == '}' || c == '['
        || c == ']' || c == '(' || c == ')' || c == '"' || c == '\\' || c == '#' || c == '@' || c
        == '&' || c == '<' || c == '>' || c == '~'
}

/// A character that a pattern gives a meaning.
pub(super) open spec fn special(c: char, regex: bool) -> bool {
    if regex {
        regex_special(c)
    } else {
        glob_special(c)
    }
}

/// Whether a pattern is a text of itself: no character of it has a meaning.
pub(super) open spec fn plain_text(p: Text, regex: bool) -> bool {
    forall|i: int| 0 <= i < p.len() ==> !special(#[trigger] p[i], regex)
}

/// A plain pattern with one more character.
pub(super) proof fn lemma_plain_push(s: Text, c: char, regex: bool)
    ensures
        plain_text(s.push(c), regex) == (plain_text(s, regex) && !special(c, regex)),
{
    if plain_text(s.push(c), regex) {
        assert(s.push(c)[s.len() as int] == c);
        assert forall|i: int| 0 <= i < s.len() implies !special(#[trigger] s[i], regex) by {
            assert(s.push(c)[i] == s[i]);
        }
    }
    if plain_text(s, regex) && !special(c, regex) {
        assert forall|i: int| 0 <= i < s.push(c).len() implies !special(
            #[trigger] s.push(c)[i],
            regex,
        ) by {
            if i < s.len() {
                assert(s.push(c)[i] == s[i]);
            }
        }
    }
}

/// A text of stars alone, and not empty: what `LIKE` of it asks is whether there
/// is a value.
pub(super) open spec fn stars_only(p: Text) -> bool {
    p.len() > 0 && forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]) == '*'
}

/// A text of stars alone with one more character.
pub(super) proof fn lemma_stars_push(s: Text, c: char)
    ensures
        (forall|i: int| 0 <= i < s.push(c).len() ==> (#[trigger] s.push(c)[i]) == '*') == ((forall|
            i: int,
        |
            0 <= i < s.len() ==> (#[trigger] s[i]) == '*') && c == '*'),
{
    if forall|i: int| 0 <= i < s.push(c).len() ==> (#[trigger] s.push(c)[i]) == '*' {
        assert(s.push(c)[s.len() as int] == c);
        assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]) == '*' by {
            assert(s.push(c)[i] == s[i]);
        }
    }
    if (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) == '*') && c == '*' {
        assert forall|i: int| 0 <= i < s.push(c).len() implies (#[trigger] s.push(c)[i]) == '*' by {
            if i < s.len() {
                assert(s.push(c)[i] == s[i]);
            }
        }
    }
}

/// The texts that some strings are.
pub(super) open spec fn views(of: Seq<String>) -> Seq<Text> {
    of.map_values(|s: String| s@)
}

/// The texts among some that are in the case that a call puts a text in.
pub(super) open spec fn in_the_case_of(of: Seq<Text>, lower: bool) -> Seq<Text> {
    of.filter(|p: Text| in_case_of(p, lower))
}

/// Filtering one more text.
pub(super) proof fn lemma_filter_push(s: Seq<Text>, x: Text, f: spec_fn(Text) -> bool)
    ensures
        s.push(x).filter(f) == s.filter(f) + (if f(x) {
            seq![x]
        } else {
            Seq::empty()
        }),
{
    reveal(Seq::filter);
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

/// Whether a pattern is of ASCII alone, each of some are.
pub(super) open spec fn each_ascii(of: Seq<String>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> super::cased_proof::ascii_text((#[trigger] of[i])@)
}

/// What the engine's automaton for a regular expression says of whether it
/// matches every text; `None` where it tells none.
pub uninterp spec fn regex_all(pattern: Text) -> Option<bool>;

/// What one pattern says of whether it asks only for a value.
pub(super) open spec fn asks_a_value(pattern: Text, regex: bool) -> Option<bool> {
    if regex {
        regex_all(pattern)
    } else {
        Some(stars_only(pattern))
    }
}

/// What a pattern adds to what the patterns before it said.
pub(super) open spec fn every_step(every: Option<bool>, one: Option<bool>) -> Option<bool> {
    if every == Some(true) || one == Some(true) {
        Some(true)
    } else if every == Some(false) && one == Some(false) {
        Some(false)
    } else {
        None
    }
}

/// Whether one of the first `n` patterns asks only for a value: `Some(false)`
/// where none does, `None` where nobody reads that of a regular expression.
pub(super) open spec fn every_of(patterns: Seq<Text>, regex: bool, n: nat) -> Option<bool>
    decreases n,
{
    if n == 0 {
        Some(false)
    } else {
        every_step(every_of(patterns, regex, (n - 1) as nat), asks_a_value(patterns[n - 1], regex))
    }
}

/// A `LIKE` whose patterns are one plain text, said again or not.
pub(super) open spec fn plain_like(l: Like) -> bool {
    &&& meaning::patterns_read(l)
    &&& l.patterns@.len() > 0
    &&& plain_text(meaning::pattern_texts(l)[0], l.is_regex)
    &&& forall|i: int|
        0 <= i < l.patterns@.len() ==> (#[trigger] meaning::pattern_texts(l)[i])
            == meaning::pattern_texts(l)[0]
}

/// What the lowering takes of a `LIKE`.
///
/// - It is of something that has a value: Elasticsearch refuses `* LIKE "a"`.
/// - Of the automaton the engine builds for a regular expression: it says
///   whether it matches every text, `Some(true)` only where the pattern does and
///   `Some(false)` only where the pattern is read and does not. The test
///   `the_automaton_of_a_regular_expression_is_told_by_its_words` holds it to a
///   few patterns.
/// - Of a plain text that is a regular expression: it matches that text and no
///   other (`TO_LOWER(s) RLIKE "k"` is `==`).
/// - Of a casing with a plain text: what `agrees_cased` says of it, and, where the
///   engine joins it with other parts of an `OR` and so computes the casing
///   (`CombineDisjunctions.java`), that the test of the lowering says what it does.
/// - `LIKE` has no empty pattern: `WHERE s LIKE ""` and `LIKE ("", "a")` find no empty text in
///   Elasticsearch 9.5.6, where `EVAL x = s LIKE ""` does.
pub(super) open spec fn agrees_like(q: Asked, of: Expr) -> bool {
    of.says matches Says::Like(l) ==> {
        &&& !written_only(*l.of)
        &&& !l.is_regex ==> forall|i: int|
            0 <= i < l.patterns@.len() ==> meaning::text_literal(#[trigger] l.patterns@[i]) != Some(
                Seq::<char>::empty(),
            )
        &&& l.is_regex ==> forall|i: int|
            0 <= i < l.patterns@.len() ==> {
                meaning::text_literal(#[trigger] l.patterns@[i]) matches Some(t) ==> {
                    &&& regex_all(t) == Some(true) ==> meaning::matches_all(t, true)
                    &&& regex_all(t) == Some(false) ==> meaning::pattern_read(t, Case::Exact)
                        && !meaning::matches_all(t, true)
                }
            }
        &&& plain_like(l) && l.is_regex ==> meaning::spells(
            meaning::pattern_texts(l)[0],
            true,
            meaning::pattern_texts(l)[0],
        )
        &&& plain_like(l) && meaning::is_casing(*l.of) ==> {
            &&& forall|lower: bool|
                casing_of(*l.of, lower) ==> agrees_cased(
                    q,
                    *l.of,
                    meaning::uncased(q, *l.of),
                    meaning::pattern_texts(l)[0],
                    lower,
                )
            &&& meaning::cased_test(of) is Some ==> meaning::like_plain(
                q,
                meaning::value(q, *l.of),
                meaning::pattern_texts(l),
                l.is_regex,
            ) == meaning::computed_equals(q, of)
        }
    }
}

/// Whether the engine is asked of a `LIKE`, of patterns that are no texts and of
/// a regular expression that its automaton does not tell.
pub(super) open spec fn like_open(l: Like) -> bool {
    !meaning::patterns_read(l) || (l.is_regex && exists|i: int|
        0 <= i < l.patterns@.len() && regex_all(
            meaning::text_literal(#[trigger] l.patterns@[i])->0,
        ) is None)
}

/// What `constant` of `condition` works out before a row is read, which the proofs of
/// the connectives leave out for now: a `LIKE` of what reads nothing of the row.
pub(super) open spec fn like_edge(l: Like) -> bool {
    meaning::row_free(*l.of)
}

/// Whether a `LIKE` waits: those above, a casing, and `like_edge`. A casing is
/// proved here (`like_ready`) for patterns that are one plain text, but the
/// connectives do not yet: a test of a casing is one that `NOT` and `AND` of
/// `condition` read as a whole (`meaning::one_test`), which `lemma_proved_kind`
/// leaves out.
pub(super) open spec fn like_waits(l: Like) -> bool {
    meaning::is_casing(*l.of) || like_open(l) || like_edge(l)
}

/// A `LIKE` that `like` gives a predicate that says what `meaning` does: it waits for
/// nothing but a casing with one plain text.
pub(super) open spec fn like_ready(expr: Expr) -> bool {
    expr.says matches Says::Like(l) && !like_open(l) && (meaning::is_casing(*l.of) ==> plain_like(
        l,
    )) && proved(*l.of)
}

/// A `LIKE` that waits for nothing is ready.
pub(super) proof fn lemma_like_ready(expr: Expr, l: Like)
    requires
        expr.says == Says::Like(l),
        proved(expr),
    ensures
        like_ready(expr),
{
}

/// What a `LIKE` that does not wait is.
pub(super) proof fn lemma_like_proved(expr: Expr, l: Like)
    requires
        expr.says == Says::Like(l),
        like_ready(expr),
    ensures
        meaning::is_casing(*l.of) ==> plain_like(l),
        meaning::patterns_read(l),
        l.is_regex ==> forall|i: int|
            0 <= i < l.patterns@.len() ==> regex_all(
                meaning::text_literal(#[trigger] l.patterns@[i])->0,
            ) is Some,
        proved(*l.of),
{
}

/// Where the patterns say they ask for nothing but a value, one of them does.
pub(super) proof fn lemma_every_none(patterns: Seq<Text>, regex: bool, n: nat)
    requires
        every_of(patterns, regex, n) is None,
    ensures
        regex,
        exists|i: int| 0 <= i < n && regex_all(#[trigger] patterns[i]) is None,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        if every_of(patterns, regex, m) is None {
            lemma_every_none(patterns, regex, m);
        } else {
            reveal_with_fuel(every_of, 2);
            let before = every_of(patterns, regex, m);
            let one = asks_a_value(patterns[n - 1], regex);
            assert(every_of(patterns, regex, n) == every_step(before, one));
            assert(before is Some);
            assert(before == Some(false)) by {
                if before == Some(true) {
                    assert(every_step(before, one) == Some(true));
                }
            }
            assert(one != Some(true)) by {
                if one == Some(true) {
                    assert(every_step(before, one) == Some(true));
                }
            }
            assert(one != Some(false)) by {
                if one == Some(false) {
                    assert(every_step(before, one) == Some(false));
                }
            }
            assert(one is None) by {
                if let Some(b) = one {
                    if b {
                        assert(one == Some(true));
                    } else {
                        assert(one == Some(false));
                    }
                }
            }
            if !regex {
                assert(one == Some(stars_only(patterns[n - 1])));
            }
            assert(regex_all(patterns[n - 1]) is None);
        }
    }
}

/// What the patterns that ask only for a value say, as `meaning` has it.
pub(super) proof fn lemma_every_says(patterns: Seq<Text>, regex: bool, n: nat)
    requires
        forall|i: int|
            0 <= i < n ==> regex ==> (regex_all(#[trigger] patterns[i]) == Some(true)
                ==> meaning::matches_all(patterns[i], true)) && (regex_all(patterns[i]) == Some(
                false,
            ) ==> meaning::pattern_read(patterns[i], Case::Exact) && !meaning::matches_all(
                patterns[i],
                true,
            )),
    ensures
        every_of(patterns, regex, n) == Some(true) ==> exists|i: int|
            0 <= i < n && meaning::matches_all(#[trigger] patterns[i], regex),
        every_of(patterns, regex, n) == Some(false) ==> forall|i: int|
            0 <= i < n ==> !meaning::matches_all(#[trigger] patterns[i], regex) && (regex
                ==> meaning::pattern_read(patterns[i], Case::Exact)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_every_says(patterns, regex, m);
        let one = asks_a_value(patterns[n - 1], regex);
        if !regex {
            assert(meaning::matches_all(patterns[n - 1], false) == stars_only(patterns[n - 1]));
        }
        if every_of(patterns, regex, n) == Some(true) {
            if every_of(patterns, regex, m) != Some(true) {
                assert(one == Some(true));
                assert(meaning::matches_all(patterns[n - 1], regex));
            }
        }
        if every_of(patterns, regex, n) == Some(false) {
            assert(every_of(patterns, regex, m) == Some(false) && one == Some(false));
            assert(!meaning::matches_all(patterns[n - 1], regex));
            assert forall|i: int| 0 <= i < n implies !meaning::matches_all(
                #[trigger] patterns[i],
                regex,
            ) && (regex ==> meaning::pattern_read(patterns[i], Case::Exact)) by {
                if i < m {
                } else {
                    assert(i == n - 1);
                }
            }
        }
    }
}

/// `LIKE` of a value that is no casing, as `meaning` says it of the patterns.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_like_said(q: Asked, expr: Expr, l: Like, stands: super::expr::Stands)
    requires
        expr.says == Says::Like(l),
        !meaning::is_casing(*l.of),
        meaning::patterns_read(l),
    ensures
        said_of(q, expr, stands) == meaning::negate_if(
            l.is_not,
            meaning::like_plain(q, meaning::value(q, *l.of), meaning::pattern_texts(l), l.is_regex),
        ),
{
    let plain = meaning::like_plain(
        q,
        meaning::value(q, *l.of),
        meaning::pattern_texts(l),
        l.is_regex,
    );
    let said = meaning::negate_if(l.is_not, plain);
    assert(meaning::cased_test(expr) is None);
    assert(meaning::tested_casing(expr) is None);
    assert(meaning::like_truth(q, l, meaning::value(q, *l.of), meaning::uncased(q, *l.of), l.is_not)
        == said) by {
        reveal(meaning::like_truth);
    }
    assert(meaning::holds(q, expr) == said);
    if stands.under_not {
        assert(meaning::one_test(q, expr) is None) by {
            reveal(meaning::one_test);
        }
        assert(meaning::negation_truth(q, expr) == meaning::like_truth(
            q,
            l,
            meaning::value(q, *l.of),
            meaning::uncased(q, *l.of),
            !l.is_not,
        ));
        assert(meaning::like_truth(
            q,
            l,
            meaning::value(q, *l.of),
            meaning::uncased(q, *l.of),
            !l.is_not,
        ) == meaning::negate_if(!l.is_not, plain)) by {
            reveal(meaning::like_truth);
        }
        assert(not(meaning::negate_if(!l.is_not, plain)) == said);
    } else if stands.choosing {
        assert(meaning::filtered(q, expr) == meaning::holds(q, expr));
    }
}

/// Where a `LIKE` stands, what `covered` and `steady_under` ask of it they ask of
/// what it reads.
pub(super) proof fn lemma_like_reads(
    q: Asked,
    choosing: bool,
    stands: super::expr::Stands,
    expr: Expr,
    l: Like,
)
    requires
        expr.says == Says::Like(l),
        covered(q, choosing, expr),
        steady_under(q, stands, expr),
    ensures
        covered(q, choosing, *l.of),
        steady(q, stands, *l.of),
        !written_only(*l.of),
        agrees_like(q, expr),
        stands.several ==> meaning::cased_test(expr) is Some,
{
    assert(super::fits::typed(q.cols, expr));
    assert(agrees_like(q, expr));
}

// What a test of patterns says ------------------------------------------------------
/// What one pattern says of a value that a test compares it with, each of the
/// test's options as the lowering writes it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_like_one(
    e: Env,
    own: Map<Text, Text>,
    q: Asked,
    p: means::Test,
    regex: bool,
    a: Value,
    t: Text,
)
    requires
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        regex ==> p.op == means::Op::Regex(
            means::Choice::Set(Dialect::Lucene),
            "s"@,
            means::Choice::Set(Span::Whole),
        ) && meaning::pattern_read(t, Case::Exact),
        !regex ==> p.op == means::Op::Glob(means::Choice::Set(Wildcards::StarMark)),
        !(one(a) is List) || one(a) == Value::List(Seq::empty()),
    ensures
        compare(e, own, p, a, Value::Str(t)) == meaning::matches_one(q, a, t, regex, Case::Exact),
{
    reveal(opentide_semantics::test::on_texts);
    reveal(opentide_semantics::text::regex_matches);
    reveal(opentide_semantics::text::read_pattern);
    let x = one(a);
    assert(one(Value::Str(t)) == Value::Str(t));
    assert(opentide_semantics::text::are_flags(Dialect::Lucene, Seq::empty()));
    if regex {
        reveal_strlit("s");
        assert("s"@.len() == 1);
        assert(opentide_semantics::text::are_flags(Dialect::Lucene, "s"@)) by {
            assert forall|i: int| 0 <= i < "s"@.len() implies "s"@[i] == 's' by {
                assert(i == 0);
            }
        }
    }
    if let Value::Str(s) = x {
        if regex {
            let found = regex_matches(Dialect::Lucene, t, "s"@, Case::Exact, Asks::Whole, s);
            assert(found == regex_matches(
                Dialect::Lucene,
                t,
                Seq::empty(),
                Case::Exact,
                Asks::Whole,
                s,
            ));
        }
    }
}

/// What a test of these patterns says of a value, each of its options as the
/// lowering writes it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_like_test_says(
    w: World,
    q: Asked,
    p: means::Test,
    regex: bool,
    single: bool,
    v: Value,
    patterns: Seq<Text>,
)
    requires
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        p.elements == means::Choice::Set(
            if single {
                Elements::Single
            } else {
                Elements::Any
            },
        ),
        p.matches == means::Choice::Set(Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::Unknown),
        p.both_missing == p.missing,
        regex ==> p.op == means::Op::Regex(
            means::Choice::Set(Dialect::Lucene),
            "s"@,
            means::Choice::Set(Span::Whole),
        ) && forall|i: int|
            0 <= i < patterns.len() ==> meaning::pattern_read(#[trigger] patterns[i], Case::Exact),
        !regex ==> p.op == means::Op::Glob(means::Choice::Set(Wildcards::StarMark)),
        !single ==> !(one(v) is List),
    ensures
        opentide_semantics::test::test(
            w.env,
            w.module.tokenizers,
            p,
            v,
            patterns.map_values(|t: Text| Value::Str(t)),
        ) == any(patterns.map_values(|t: Text| meaning::matches_one(q, v, t, regex, Case::Exact))),
{
    hide(compare);
    reveal(opentide_semantics::test::test);
    let e = w.env;
    let own = w.module.tokenizers;
    let how = if single {
        Elements::Single
    } else {
        Elements::Any
    };
    let vs = patterns.map_values(|t: Text| Value::Str(t));
    assert forall|i: int| 0 <= i < vs.len() implies !((#[trigger] vs[i]) is List) by {}
    lemma_compared_plain(vs, how);
    let against = compared_with(vs, how);
    assert(against == vs);
    let tested = tested_as(v, how);
    let ours = patterns.map_values(|t: Text| meaning::matches_one(q, v, t, regex, Case::Exact));
    assert forall|i: int| 0 <= i < vs.len() implies compare(
        e,
        own,
        p,
        tested,
        #[trigger] against[i],
    ) == ours[i] by {
        lemma_one_twice(v);
        match one(v) {
            Value::List(items) => if items.len() == 0 {
                assert(items =~= Seq::<Value>::empty());
            },
            _ => {},
        }
        assert(!(one(tested) is List) || one(tested) == Value::List(Seq::empty()));
        lemma_like_one(e, own, q, p, regex, tested, patterns[i]);
        assert(meaning::matches_one(q, tested, patterns[i], regex, Case::Exact)
            == meaning::matches_one(q, v, patterns[i], regex, Case::Exact));
    }
    assert forall|f: spec_fn(Value) -> Truth|
        (forall|i: int|
            0 <= i < against.len() ==> f(#[trigger] against[i])
                == ours[i]) implies #[trigger] against.map_values(f) == ours by {
        assert(against.map_values(f) =~= ours);
    }
    assert forall|i: int| 0 <= i < against.len() implies !((#[trigger] against[i]) is Missing) by {}
}

/// Whether an operator is the test of `LIKE` (`regex` false) or of `RLIKE`, as the
/// lowering writes it.
pub(super) open spec fn like_op(op: Op, regex: bool) -> bool {
    if regex {
        op matches Op::Regex(c, d, f, s) && c.formal() == Case::Exact.formal() && d
            == Dialect::Lucene && f@ == "s"@ && s == Span::Whole
    } else {
        op matches Op::Glob(c, wl) && c.formal() == Case::Exact.formal() && wl
            == Wildcards::StarMark
    }
}

/// What a test of patterns says of the values that its terms are worth.
pub(super) proof fn lemma_like_tests_say(
    w: World,
    q: Asked,
    r: Predicate,
    first: Predicate,
    of: Term,
    op: Op,
    regex: bool,
    values: Seq<Term>,
    single: bool,
    at: Scope,
    v: Value,
    patterns: Seq<Text>,
)
    requires
        tests_these(r, first, of, op, values, single),
        like_op(op, regex),
        stays_worth(w, of, at, v),
        patterns.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> stays_worth(
                w,
                #[trigger] values[i],
                at,
                Value::Str(patterns[i]),
            ),
        !single ==> !(one(v) is List),
        regex ==> forall|i: int|
            0 <= i < patterns.len() ==> meaning::pattern_read(#[trigger] patterns[i], Case::Exact),
    ensures
        stays_truth(
            w,
            r,
            at,
            any(patterns.map_values(|t: Text| meaning::matches_one(q, v, t, regex, Case::Exact))),
        ),
{
    reveal_strlit("elements");
    reveal_strlit("match");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("as");
    let vs = patterns.map_values(|t: Text| Value::Str(t));
    let t = any(patterns.map_values(|t: Text| meaning::matches_one(q, v, t, regex, Case::Exact)));
    let listed = each(values);
    let missing = Word::Unknown.formal();
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) implies crate::told::exact::comes_to(w, p, here, only(t)) by {
            lemma_plain_options(first.formal(), of.formal(), op, listed, missing);
            if single {
                lemma_test(first.formal(), r.formal(), of.formal(), op, listed, missing, p);
                Elements::Single.lemma_reads();
            } else {
                lemma_usual(r.formal(), of.formal(), op, listed, missing, p);
            }
            Word::Unknown.lemma_reads();
            Case::Exact.lemma_reads();
            let test = p->Test_0;
            assert(worth(w, of, here, v));
            assert(says_term(of.formal(), test.test));
            assert(test.values.len() == values.len());
            assert forall|i: int| 0 <= i < vs.len() implies crate::told::gives(
                w,
                #[trigger] test.values[i],
                here,
                vs[i],
            ) by {
                assert(stays_worth(w, values[i], at, vs[i]));
                assert(worth(w, values[i], here, vs[i]));
                assert(listed->List_0[i] == values[i].formal());
                assert(says_term(listed->List_0[i], test.values[i]));
            }
            crate::told::exact::lemma_test_comes(w, test, here, v, vs);
            if regex {
                lemma_regex_op(Case::Exact, op, test);
                Dialect::Lucene.lemma_reads();
                Span::Whole.lemma_reads();
            } else {
                Wildcards::StarMark.lemma_reads();
            }
            lemma_like_test_says(w, q, test, regex, single, v, patterns);
        }
    }
}

/// What the patterns of a `LIKE` are, as the lowering has them.
pub(super) open spec fn read_as(l: Like, pats: Seq<Text>) -> bool {
    &&& pats.len() == l.patterns@.len()
    &&& forall|i: int|
        0 <= i < pats.len() ==> meaning::text_literal(#[trigger] l.patterns@[i]) == Some(pats[i])
}

/// The patterns are read.
pub(super) proof fn lemma_read_as(l: Like, pats: Seq<Text>)
    requires
        read_as(l, pats),
    ensures
        meaning::patterns_read(l),
        meaning::pattern_texts(l) == pats,
{
    assert(meaning::pattern_texts(l) =~= pats) by {
        assert forall|i: int| 0 <= i < pats.len() implies meaning::pattern_texts(l)[i]
            == pats[i] by {
            assert(l.patterns@.map_values(
                |p: Expr|
                    match meaning::text_literal(p) {
                        Some(s) => s,
                        None => Seq::empty(),
                    },
            )[i] == pats[i]);
        }
    }
}

/// What the value that a `LIKE` reads is worth.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_like_held(
    before: Lower<'_>,
    held: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    given: Val,
)
    requires
        keeps(before, held),
        expr.says == Says::Like(l),
        like_ready(expr),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        gives_expr(held, given, *l.of, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        !written_only(expr),
    ensures
        stays_worth(w, given.term, at, meaning::value(q, *l.of)),
        given.one ==> !(meaning::value(q, *l.of) is List),
        agrees_like(q, expr),
        stands.several ==> meaning::cased_test(expr) is Some,
{
    hide(covered);
    hide(steady_under);
    hide(fits);
    lemma_like_proved(expr, l);
    lemma_like_reads(q, whole.choosing, whole, expr, l);
    lemma_kept(before, held, q, w, at);
    assert(fits(held, q, w, at));
    assert(steady(q, stands, *l.of));
    assert(covered(q, stands.choosing, *l.of));
    assert(worth_of(held, given, *l.of, stands));
    let v = meaning::value(q, *l.of);
    assert(stays_worth(w, given.term, at, v));
    assert(given.one ==> !(v is List));
}

/// What a `LIKE` of what is no casing says, and what is taken of the automaton
/// of its patterns.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_like_facts(q: Asked, expr: Expr, l: Like, whole: Stands, pats: Seq<Text>)
    requires
        expr.says == Says::Like(l),
        !meaning::is_casing(*l.of) || (whole.several && !whole.under_not && meaning::cased_test(
            expr,
        ) is Some && plain_like(l)),
        read_as(l, pats),
        agrees_like(q, expr),
    ensures
        said_of(q, expr, whole) == meaning::negate_if(
            l.is_not,
            meaning::like_plain(q, meaning::value(q, *l.of), pats, l.is_regex),
        ),
        l.is_regex ==> forall|i: int|
            0 <= i < pats.len() ==> (regex_all(#[trigger] pats[i]) == Some(true)
                ==> meaning::matches_all(pats[i], true)) && (regex_all(pats[i]) == Some(false)
                ==> meaning::pattern_read(pats[i], Case::Exact) && !meaning::matches_all(
                pats[i],
                true,
            )),
{
    lemma_read_as(l, pats);
    if !meaning::is_casing(*l.of) {
        lemma_like_said(q, expr, l, whole);
    } else {
        lemma_like_computed(q, expr, l, whole);
    }
    if l.is_regex {
        assert forall|i: int| 0 <= i < pats.len() implies (regex_all(#[trigger] pats[i]) == Some(
            true,
        ) ==> meaning::matches_all(pats[i], true)) && (regex_all(pats[i]) == Some(false)
            ==> meaning::pattern_read(pats[i], Case::Exact) && !meaning::matches_all(
            pats[i],
            true,
        )) by {
            assert(meaning::text_literal(l.patterns@[i]) == Some(pats[i]));
        }
    }
}

/// A `LIKE` of a casing that the engine joins with other parts of an `OR` says
/// what the test of the computed casing does.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_like_computed(q: Asked, expr: Expr, l: Like, whole: Stands)
    requires
        expr.says == Says::Like(l),
        meaning::is_casing(*l.of),
        plain_like(l),
        whole.several,
        !whole.under_not,
        meaning::cased_test(expr) is Some,
        agrees_like(q, expr),
    ensures
        said_of(q, expr, whole) == meaning::negate_if(
            l.is_not,
            meaning::like_plain(q, meaning::value(q, *l.of), meaning::pattern_texts(l), l.is_regex),
        ),
{
    assert(!l.is_not);
    assert(meaning::cased_test(expr) is Some);
}

/// What a `LIKE` that does not wait is, of the value it reads and the patterns.
pub(super) proof fn lemma_like_value(
    before: Lower<'_>,
    held: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    given: Val,
    pats: Seq<Text>,
)
    requires
        keeps(before, held),
        expr.says == Says::Like(l),
        like_ready(expr),
        read_as(l, pats),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        !meaning::is_casing(*l.of) || (whole.several && !whole.under_not),
        gives_expr(held, given, *l.of, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        !written_only(expr),
    ensures
        stays_worth(w, given.term, at, meaning::value(q, *l.of)),
        given.one ==> !(meaning::value(q, *l.of) is List),
        said_of(q, expr, whole) == meaning::negate_if(
            l.is_not,
            meaning::like_plain(q, meaning::value(q, *l.of), pats, l.is_regex),
        ),
        l.is_regex ==> forall|i: int|
            0 <= i < pats.len() ==> (regex_all(#[trigger] pats[i]) == Some(true)
                ==> meaning::matches_all(pats[i], true)) && (regex_all(pats[i]) == Some(false)
                ==> meaning::pattern_read(pats[i], Case::Exact) && !meaning::matches_all(
                pats[i],
                true,
            )),
{
    lemma_like_proved(expr, l);
    lemma_like_held(before, held, q, w, at, expr, l, whole, stands, given);
    lemma_like_facts(q, expr, l, whole, pats);
}

/// A `LIKE` of patterns that ask only for a value says whether there is one.
pub(super) proof fn lemma_like_present(
    before: Lower<'_>,
    held: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    given: Val,
    present: Predicate,
    r: Predicate,
    pats: Seq<Text>,
    every: Option<bool>,
)
    requires
        !meaning::is_casing(*l.of) || (whole.several && !whole.under_not),
        keeps(before, held),
        expr.says == Says::Like(l),
        like_ready(expr),
        read_as(l, pats),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        gives_expr(held, given, *l.of, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        !written_only(expr),
        every == every_of(pats, l.is_regex, pats.len() as nat),
        every == Some(true),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(given.term.formal(), x) && empty == means::Choice::Set(false)),
        forall|w2: World, at2: Scope, t: Truth| #[trigger]
            stays_truth(w2, present, at2, t) ==> stays_truth(
                w2,
                r,
                at2,
                meaning::negate_if(l.is_not, t),
            ),
    ensures
        stays_truth(w, r, at, said_of(q, expr, whole)),
{
    lemma_like_value(before, held, q, w, at, expr, l, whole, stands, given, pats);
    let v = meaning::value(q, *l.of);
    lemma_every_says(pats, l.is_regex, pats.len() as nat);
    assert(exists|i: int|
        0 <= i < pats.len() && meaning::matches_all(#[trigger] pats[i], l.is_regex));
    assert(meaning::like_plain(q, v, pats, l.is_regex) == meaning::said(there(v)));
    lemma_stays_present(w, present, given.term, at, v);
    assert(as_known(there(v)) == meaning::said(there(v)));
}

/// A `LIKE` of patterns that ask for more than a value says what its test says.
pub(super) proof fn lemma_like_tested(
    before: Lower<'_>,
    held: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    given: Val,
    made: Predicate,
    r: Predicate,
    asked_for: Op,
    vals: Seq<Val>,
    patterns: Seq<String>,
    every: Option<bool>,
)
    requires
        !meaning::is_casing(*l.of) || (whole.several && !whole.under_not),
        keeps(before, held),
        expr.says == Says::Like(l),
        like_ready(expr),
        read_as(l, views(patterns)),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        gives_expr(held, given, *l.of, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        !written_only(expr),
        every == every_of(views(patterns), l.is_regex, patterns.len()),
        every == Some(false),
        like_op(asked_for, l.is_regex),
        vals.len() == patterns.len(),
        forall|i: int|
            0 <= i < patterns.len() ==> gives_constant(
                #[trigger] vals[i],
                Constant::Text(patterns[i]),
                Ty::Text,
            ),
        exists|first: Predicate| #[trigger]
            tests_these(
                made,
                first,
                given.term,
                asked_for,
                terms_of(vals),
                single_test(given, vals),
            ),
        forall|w2: World, at2: Scope, t: Truth| #[trigger]
            stays_truth(w2, made, at2, t) ==> stays_truth(
                w2,
                r,
                at2,
                meaning::negate_if(l.is_not, t),
            ),
    ensures
        stays_truth(w, r, at, said_of(q, expr, whole)),
{
    let pats = views(patterns);
    lemma_like_value(before, held, q, w, at, expr, l, whole, stands, given, pats);
    let v = meaning::value(q, *l.of);
    lemma_every_says(pats, l.is_regex, pats.len() as nat);
    assert forall|i: int| 0 <= i < pats.len() implies !meaning::matches_all(
        #[trigger] pats[i],
        l.is_regex,
    ) by {}
    assert(meaning::like_plain(q, v, pats, l.is_regex) == any(
        pats.map_values(|t: Text| meaning::matches_one(q, v, t, l.is_regex, Case::Exact)),
    ));
    let first = choose|first: Predicate| #[trigger]
        tests_these(made, first, given.term, asked_for, terms_of(vals), single_test(given, vals));
    assert forall|i: int| 0 <= i < terms_of(vals).len() implies stays_worth(
        w,
        #[trigger] terms_of(vals)[i],
        at,
        Value::Str(pats[i]),
    ) by {
        assert(value_in(Constant::Text(patterns[i])) == Some(Value::Str(patterns[i]@)));
    }
    if !single_test(given, vals) {
        assert(given.one);
    }
    lemma_like_tests_say(
        w,
        q,
        made,
        first,
        given.term,
        asked_for,
        l.is_regex,
        terms_of(vals),
        single_test(given, vals),
        at,
        v,
        pats,
    );
}

/// The same of every question, run and row: what a `LIKE` of patterns that ask for
/// no more than a value says of the predicate that the lowering made.
pub(super) proof fn lemma_like_present_all(
    before: Lower<'_>,
    held: Lower<'_>,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    given: Val,
    present: Predicate,
    r: Predicate,
    pats: Seq<Text>,
    every: Option<bool>,
)
    requires
        !meaning::is_casing(*l.of) || (whole.several && !whole.under_not),
        keeps(before, held),
        expr.says == Says::Like(l),
        like_ready(expr),
        read_as(l, pats),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        gives_expr(held, given, *l.of, stands),
        every == every_of(pats, l.is_regex, pats.len() as nat),
        every == Some(true),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(given.term.formal(), x) && empty == means::Choice::Set(false)),
        forall|w2: World, at2: Scope, t: Truth| #[trigger]
            stays_truth(w2, present, at2, t) ==> stays_truth(
                w2,
                r,
                at2,
                meaning::negate_if(l.is_not, t),
            ),
    ensures
        truth_of(before, r, expr, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        lemma_like_present(
            before,
            held,
            q,
            w,
            at,
            expr,
            l,
            whole,
            stands,
            given,
            present,
            r,
            pats,
            every,
        );
    }
}

/// The same of the test of the patterns that ask for more than a value.
pub(super) proof fn lemma_like_tested_all(
    before: Lower<'_>,
    held: Lower<'_>,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    given: Val,
    made: Predicate,
    r: Predicate,
    asked_for: Op,
    vals: Seq<Val>,
    patterns: Seq<String>,
    every: Option<bool>,
)
    requires
        !meaning::is_casing(*l.of) || (whole.several && !whole.under_not),
        keeps(before, held),
        expr.says == Says::Like(l),
        like_ready(expr),
        read_as(l, views(patterns)),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        gives_expr(held, given, *l.of, stands),
        every == every_of(views(patterns), l.is_regex, patterns.len()),
        every == Some(false),
        like_op(asked_for, l.is_regex),
        vals.len() == patterns.len(),
        forall|i: int|
            0 <= i < patterns.len() ==> gives_constant(
                #[trigger] vals[i],
                Constant::Text(patterns[i]),
                Ty::Text,
            ),
        exists|first: Predicate| #[trigger]
            tests_these(
                made,
                first,
                given.term,
                asked_for,
                terms_of(vals),
                single_test(given, vals),
            ),
        forall|w2: World, at2: Scope, t: Truth| #[trigger]
            stays_truth(w2, made, at2, t) ==> stays_truth(
                w2,
                r,
                at2,
                meaning::negate_if(l.is_not, t),
            ),
    ensures
        truth_of(before, r, expr, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        lemma_like_tested(
            before,
            held,
            q,
            w,
            at,
            expr,
            l,
            whole,
            stands,
            given,
            made,
            r,
            asked_for,
            vals,
            patterns,
            every,
        );
    }
}

// `LIKE` of a casing and one plain text ---------------------------------------------
/// What a plain text is to a pattern of `LIKE`: its pieces are its characters.
proof fn lemma_pieces_plain(p: Text)
    requires
        plain_text(p, false),
    ensures
        pieces(p, Wildcards::StarMark, Case::Exact) == p.map_values(|c: char| Piece::Is(seq![c])),
    decreases p.len(),
{
    if p.len() > 0 {
        let rest = p.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies !special(#[trigger] rest[i], false) by {
            assert(rest[i] == p[i + 1]);
        }
        lemma_pieces_plain(rest);
        assert(!special(p[0], false));
        assert(fold(Case::Exact, seq![p[0]]) == seq![p[0]]);
        assert(p.map_values(|c: char| Piece::Is(seq![c])) =~= seq![Piece::Is(seq![p[0]])]
            + rest.map_values(|c: char| Piece::Is(seq![c])));
    } else {
        assert(p =~= Seq::<char>::empty());
        assert(p.map_values(|c: char| Piece::Is(seq![c])) =~= Seq::<Piece>::empty());
    }
}

/// A text starts with one character.
proof fn lemma_starts_one(s: Text, c: char)
    ensures
        opentide_semantics::text::starts(s, seq![c]) == (s.len() > 0 && s[0] == c),
{
    assert(seq![c].len() == 1);
    if s.len() > 0 && s[0] == c {
        assert(s.take(1) =~= seq![c]);
    }
    if opentide_semantics::text::starts(s, seq![c]) {
        assert(s.len() >= 1);
        assert(s.take(1)[0] == c);
    }
}

/// What `LIKE` of a plain text matches: that text.
proof fn lemma_glob_plain(s: Text, p: Text)
    requires
        plain_text(p, false),
    ensures
        glob(s, p.map_values(|c: char| Piece::Is(seq![c]))) == (s == p),
    decreases p.len(),
{
    let each = |c: char| Piece::Is(seq![c]);
    if p.len() == 0 {
        assert(p =~= Seq::<char>::empty());
        assert(p.map_values(each) =~= Seq::<Piece>::empty());
        if s.len() == 0 {
            assert(s =~= p);
        }
    } else {
        let rest = p.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies !special(#[trigger] rest[i], false) by {
            assert(rest[i] == p[i + 1]);
        }
        assert(p.map_values(each) =~= seq![each(p[0])] + rest.map_values(each));
        assert(p.map_values(each).skip(1) =~= rest.map_values(each));
        reveal_with_fuel(glob, 2);
        lemma_starts_one(s, p[0]);
        assert(seq![p[0]].len() == 1);
        if s.len() > 0 {
            lemma_glob_plain(s.skip(1), rest);
            assert(s.skip(seq![p[0]].len() as int) == s.skip(1));
        }
        assert(glob(s, p.map_values(each)) == (s.len() > 0 && s[0] == p[0] && s.skip(1) == rest));
        if s == p {
            assert(s.skip(1) == rest);
        }
        if s.len() > 0 && s[0] == p[0] && s.skip(1) == rest {
            assert(s.len() == p.len());
            assert forall|i: int| 0 <= i < s.len() implies s[i] == p[i] by {
                if i > 0 {
                    assert(s.skip(1)[i - 1] == s[i]);
                    assert(rest[i - 1] == p[i]);
                }
            }
            assert(s =~= p);
        }
    }
}

/// A plain text is the one text that its pattern matches, and no pattern that is
/// one matches every text.
pub(super) proof fn lemma_plain_spells(l: Like)
    requires
        plain_like(l),
        l.is_regex ==> meaning::spells(
            meaning::pattern_texts(l)[0],
            true,
            meaning::pattern_texts(l)[0],
        ),
    ensures
        meaning::spells(meaning::pattern_texts(l)[0], l.is_regex, meaning::pattern_texts(l)[0]),
        meaning::one_text(meaning::pattern_texts(l), l.is_regex) == Some(
            meaning::pattern_texts(l)[0],
        ),
        forall|i: int|
            0 <= i < l.patterns@.len() ==> !meaning::matches_all(
                #[trigger] meaning::pattern_texts(l)[i],
                l.is_regex,
            ),
{
    let texts = meaning::pattern_texts(l);
    let t = texts[0];
    assert(texts.len() == l.patterns@.len());
    if !l.is_regex {
        assert forall|s: Text| #[trigger] meaning::glob_matches(t, Case::Exact, s) <==> s == t by {
            lemma_pieces_plain(t);
            lemma_glob_plain(s, t);
        }
    }
    meaning::lemma_only_text(t, l.is_regex, t);
    assert forall|i: int| 0 <= i < texts.len() implies meaning::only_text(
        #[trigger] texts[i],
        l.is_regex,
    ) == meaning::only_text(texts[0], l.is_regex) by {
        assert(texts[i] == texts[0]);
    }
    assert(meaning::only_text(texts[0], l.is_regex) == Some(t));
    assert forall|i: int| 0 <= i < texts.len() implies !meaning::matches_all(
        #[trigger] texts[i],
        l.is_regex,
    ) by {
        assert(texts[i] == t);
        if l.is_regex {
            let other = t.push('x');
            assert(other != t) by {
                assert(other.len() == t.len() + 1);
            }
            assert(!meaning::lucene_matches(t, Case::Exact, other));
        } else {
            assert(!stars_only(t)) by {
                if t.len() > 0 {
                    assert(!special(t[0], false));
                }
            }
        }
    }
}

/// What `meaning` says of a `LIKE` of a casing and one plain text.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_like_cased_says(q: Asked, expr: Expr, l: Like, whole: Stands)
    requires
        expr.says == Says::Like(l),
        meaning::is_casing(*l.of),
        plain_like(l),
        l.is_regex ==> meaning::spells(
            meaning::pattern_texts(l)[0],
            true,
            meaning::pattern_texts(l)[0],
        ),
        whole.under_not || !whole.several,
    ensures
        said_of(q, expr, whole) == cased_said(
            q,
            *l.of,
            meaning::uncased(q, *l.of),
            meaning::pattern_texts(l)[0],
            l.is_not,
            whole.under_not,
        ),
{
    lemma_plain_spells(l);
    let s = meaning::pattern_texts(l)[0];
    let x = meaning::uncased(q, *l.of);
    let casing = *l.of;
    let said = meaning::cased_equals(q, casing, x, s, l.is_not);
    assert(meaning::like_truth(q, l, meaning::value(q, *l.of), x, l.is_not) == said) by {
        reveal(meaning::like_truth);
        assert(!exists|i: int|
            0 <= i < meaning::pattern_texts(l).len() && meaning::matches_all(
                #[trigger] meaning::pattern_texts(l)[i],
                l.is_regex,
            ));
    }
    meaning::lemma_truth_of_value(said);
    assert(meaning::holds(q, expr) == said);
    if whole.under_not {
        reveal(meaning::one_test);
        let test = meaning::test_of(
            q,
            casing,
            x,
            Value::Str(s),
            if l.is_not {
                1nat
            } else {
                0nat
            },
        );
        assert(meaning::one_test(q, expr) == Some(test));
        assert(meaning::negation_truth(q, expr) == meaning::casing_truth(
            q,
            meaning::under_not(test),
        ));
        assert(meaning::casing_truth(q, meaning::under_not(test)) == meaning::cased_equals(
            q,
            casing,
            x,
            s,
            !l.is_not,
        ));
    } else {
        assert(meaning::filtered(q, expr) == meaning::holds(q, expr));
    }
}

/// What stands under the casings of a `LIKE` is covered and steady where it is.
proof fn lemma_side_of_like(
    q: Asked,
    choosing: bool,
    stands: Stands,
    expr: Expr,
    l: Like,
    read: Expr,
)
    requires
        expr.says == Says::Like(l),
        reads_under(*l.of, read),
        covered(q, choosing, expr),
        steady_under(q, stands, expr),
    ensures
        covered(q, choosing, read),
        steady(q, stands, read),
        !written_only(read),
{
    lemma_like_reads(q, choosing, stands, expr, l);
    assert(super::fits::typed(q.cols, *l.of));
    assert(covered(q, choosing, *l.of));
    assert(steady(q, stands, *l.of));
}

/// A `LIKE` of a casing and one plain text, as `equal_in_case` makes it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_like_cased_one(
    before: Lower<'_>,
    expr: Expr,
    l: Like,
    whole: Stands,
    stands: Stands,
    read: Expr,
    lower: bool,
    r: Predicate,
)
    requires
        expr.says == Says::Like(l),
        like_ready(expr),
        whole.choosing == stands.choosing,
        whole.several == stands.several,
        whole.under_not || !whole.several,
        meaning::is_casing(*l.of),
        plain_like(l),
        casing_of(*l.of, lower),
        reads_under(*l.of, read),
        !meaning::is_casing(read),
        proved(read) ==> forall|q: Asked, w: World, at: Scope, casing: Expr|
            #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, read), meaning::pattern_texts(l)[0], l.is_not, whole.under_not))]
            fits(before, q, w, at) && covered(q, stands.choosing, read) && steady(q, stands, read)
                && !written_only(read) && casing_of(casing, lower) && agrees_cased(
                q,
                casing,
                meaning::value(q, read),
                meaning::pattern_texts(l)[0],
                lower,
            ) ==> stays_truth(
                w,
                r,
                at,
                cased_said(
                    q,
                    casing,
                    meaning::value(q, read),
                    meaning::pattern_texts(l)[0],
                    l.is_not,
                    whole.under_not,
                ),
            ),
    ensures
        truth_of(before, r, expr, whole),
{
    lemma_like_proved(expr, l);
    assert(proved(read)) by {
        assert(everywhere(*l.of, |e: Expr| !super::fits::waits(e)));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        lemma_side_of_like(q, whole.choosing, whole, expr, l, read);
        lemma_like_reads(q, whole.choosing, whole, expr, l);
        lemma_like_cased_says(q, expr, l, whole);
        let x = meaning::value(q, read);
        assert(meaning::uncased(q, *l.of) == meaning::uncased(q, read));
        assert(meaning::uncased(q, read) == x);
        assert(agrees_cased(q, *l.of, x, meaning::pattern_texts(l)[0], lower));
        assert(steady(q, stands, read));
        assert(covered(q, stands.choosing, read));
        assert(stays_truth(
            w,
            r,
            at,
            cased_said(q, *l.of, x, meaning::pattern_texts(l)[0], l.is_not, whole.under_not),
        ));
    }
}

} // verus!

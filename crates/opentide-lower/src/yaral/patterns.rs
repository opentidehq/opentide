//! Regular expressions: a test of one, and what `re.*` reads of its pattern
//! and its replacement.
//!
//! What is proved: where [`covered`] holds, `=` with a regular expression is true
//! exactly when it is found in the value's text, and `!=` exactly when it is not.
//!
//! Verus: proved in #5246
use opentide_core::ByteSpan;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, lemma_compared_ones, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Sign;
use opentide_yaral::reading::{Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_simple_has_no_each;
use super::compare::Compare;
#[cfg(verus_keep_ghost)]
use super::compare::{lemma_same_enum, sided, single};
use super::expr::regex_literal;
#[cfg(verus_keep_ghost)]
use super::expr::{covered_plain, gives_truth, ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::funcs::one_text;
#[cfg(verus_keep_ghost)]
use super::gathering::side;
use super::kinds::pattern_cased;
#[cfg(verus_keep_ghost)]
use super::kinds::{case_taken, is_read, without_letters};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::found_in;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    atom, case_of_sides, depth_limit, eaches_of, holds, literal_found, tested as holds_tested,
    typing, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, says};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{against, asking, lemma_made_so_tells, passes};
use crate::texts::behind_flag;
#[cfg(verus_keep_ghost)]
use crate::told::{tells, true_when, worth};
use crate::words::{Case, Dialect, Span, Truth};

#[verus_verify]
impl Lowering<'_, '_> {
    /// A regular expression test, with the case that is given. A leading `(?i)` is
    /// its case before any other. `negated` where it is to find nothing, which it
    /// also does in a missing value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, by: Case|
                #![trigger worth(w, of, s, v), literal_found(readings@[0]@, v, by)]
                worth(w, of, s, v) && single(v) && readings@.len() == 1 && (is_read(case)
                    ==> case_taken(case, w.env) == by) ==> true_when(
                    w,
                    r,
                    s,
                    literal_found(readings@[0]@, v, by) != negated,
                ),
    )]
    pub(super) fn pattern(
        &self,
        of: Term,
        readings: &[String],
        case: Option<Choice<Case>>,
        at: ByteSpan,
        negated: bool,
    ) -> Predicate {
        // The readings of a text have the same letters.
        let first = if readings.is_empty() {
            ""
        } else {
            readings[0].as_str()
        };
        proof_decl! { let ghost given = case; }
        let case = if behind_flag(first).is_some() {
            Choice::of(Case::Simple)
        } else {
            match case {
                Some(case) => case,
                None => Choice::of(Case::Exact),
            }
        };
        let mut texts: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= readings@.len(),
                texts@.len() == i,
                forall|k: int| 0 <= k < i ==> texts@[k]@ == bare(#[trigger] readings@[k]@),
            decreases readings@.len() - i,
        ))]
        while i < readings.len() {
            let written = readings[i].as_str();
            let bare = match behind_flag(written) {
                Some(rest) => rest,
                None => written,
            };
            texts.push(bare.to_owned());
            i += 1;
        }
        let pattern = self.text_of(texts.as_slice(), at);
        proof_decl! { let ghost (tested_term, letters, written) = (of, case, pattern); }
        let op = Op::Regex(case, Dialect::Re2, "", Span::Part);
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated,
            missing: if negated { Truth::True } else { Truth::False },
        };
        let values = vec![pattern];
        proof! { assert(values@ =~= seq![written]); }
        let r = tested(of, op, values, how);
        proof! {
            assert forall|w: World, s: Scope, v: Value, asked: Case|
                #![trigger worth(w, tested_term, s, v), literal_found(readings@[0]@, v, asked)]
                worth(w, tested_term, s, v) && single(v) && readings@.len() == 1 && (is_read(given) ==> case_taken(given, w.env) == asked)
                    implies true_when(w, r, s, literal_found(readings@[0]@, v, asked) != negated) by {
                let written_as = readings@[0]@;
                let pattern = bare(written_as);
                let by = if unflagged(written_as) { asked } else { Case::Simple };
                let u = Value::Str(pattern);
                assert(texts@[0]@ == pattern);
                assert(literal_found(written_as, v, asked) == found_in(pattern, v, by));
                assert(worth(w, written, s, u));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, found_in(pattern, v, by) != negated) by {
                    let t = p->Test_0;
                    Case::Exact.lemma_reads();
                    Case::Simple.lemma_reads();
                    Dialect::Re2.lemma_reads();
                    Span::Part.lemma_reads();
                    assert(op_says(op, t.op));
                    assert(case_says(op, t.case));
                    reveal_strlit("");
                    assert(""@ =~= Seq::<char>::empty());
                    lemma_made_so_tells(w, p, tested_term, op, seq![written], how, s, v, seq![u]);
                    assert(taken(w.env, t.case) == by);
                    lemma_pattern_passes(w.env, w.module.tokenizers, t.op, by, how, v, pattern);
                }
            }
        }
        r
    }

    /// A comparison with a regular expression on one side. Proved where
    /// [`covered`] holds.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 4nat,
    )]
    pub(super) fn compared_to_pattern(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let Kind::Compare(left, sign, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (left, right): (&Part, &Part) = (left, right);
        let (pattern, other) = if let Some(pattern) = regex_literal(right) {
            (pattern, left)
        } else if let Some(pattern) = regex_literal(left) {
            (pattern, right)
        } else {
            return self.boxed_truth(expr, ctx);
        };
        let (op, nocase, at) = (Compare::read(*sign), *nocase, expr.at);
        if !matches!(op, Compare::Eq | Compare::Ne) {
            return self.boxed_truth(expr, ctx);
        }
        if self.is_grouped_word(other) {
            return self.word_among(expr, ctx);
        }
        proof! {
            lemma_child_below(*expr, 0);
            lemma_child_below(*expr, 1);
            assert(children(*expr)[0] == *left && children(*expr)[1] == *right);
        }
        let case = if pattern_cased(pattern) {
            self.case_beside(nocase, other)
        } else {
            None
        };
        proof_decl! { let ghost letters = case; }
        let value = self.value(other, ctx, depth + 1);
        proof_decl! { let ghost read = value; }
        // `!=` is `not =`: it holds where the value is missing.
        let written = [pattern.clone()];
        let negated = matches!(op, Compare::Ne);
        let r = self.pattern(value, &written, case, at, negated);
        proof! {
            if covered(*expr, depth as nat) && proved_in(*old(self)) {
                let below = depth as nat + 1;
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    assert(ready(*old(self), ctx, q, *left, below));
                    assert(ready(*old(self), ctx, q, *right, below));
                    assert(worth(w, read, s, meant(q, *other, below, None)));
                    lemma_fits_fewer(*old(self), *self, ctx, q, w, s);
                    lemma_same_enum(*old(self), ctx, q, w, s, *other);
                    lemma_holds_pattern(q, *expr, depth as nat);
                    let asked = case_of_sides(q, nocase, typing(q, *other), Typing::Unknown);
                    let v = meant(q, *other, below, None);
                    let by = if without_letters(pattern@) { Case::Exact } else { asked };
                    assert(is_read(letters) ==> case_taken(letters, w.env) == by);
                    assert(literal_found(pattern@, v, by) == literal_found(pattern@, v, asked));
                    assert(true_when(w, r, s, literal_found(pattern@, v, by) != negated));
                }
            }
        }
        r
    }
}

verus! {

/// Whether a pattern does not start with `(?i)`, which the lowering takes off
/// and says as the case of the test.
pub(super) open spec fn unflagged(pattern: Text) -> bool {
    !"(?i)"@.is_prefix_of(pattern)
}

/// The pattern and the other side of a comparison with a regular expression.
pub(super) open spec fn pattern_and_other(left: Part, right: Part) -> Option<(Text, Part)> {
    match (left.is, right.is) {
        (_, Kind::Regex(pattern)) => Some((pattern@, left)),
        (Kind::Regex(pattern), _) => Some((pattern@, right)),
        _ => None,
    }
}

/// A pattern without the `(?i)` that it may start with.
spec fn bare(pattern: Text) -> Text {
    if unflagged(pattern) {
        pattern
    } else {
        pattern.skip(4)
    }
}

/// Whether a pattern that the lowering says has no letters ([`pattern_cased`]) is found in
/// the same values by every case.
pub(super) open spec fn found_alike(pattern: Text) -> bool {
    without_letters(pattern) ==> forall|v: Value, c: Case, d: Case|
        !(c is Full) && !(d is Full) ==> #[trigger] literal_found(pattern, v, c)
            == #[trigger] literal_found(pattern, v, d)
}

/// What a comparison with a regular expression needs ([`found_alike`]).
pub(super) open spec fn pattern_ready(left: Part, right: Part) -> bool {
    match pattern_and_other(left, right) {
        Some((pattern, _)) => found_alike(pattern),
        None => true,
    }
}

/// Whether [`Lowering::compared_to_pattern`] is proved of a part: `=` or `!=`
/// of a side that [`sided`] has and whose value is proved.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 2nat,
{
    part.is matches Kind::Compare(left, sign, right, _) && {
        &&& sign is Eq || sign is Ne
        &&& side(*left) && side(*right)
        &&& pattern_and_other(*left, *right) matches Some((_, other)) && sided(other)
            && covered_plain(other, depth + 1)
    }
}

/// Such a comparison is one test: no `any` or `all` is in it.
proof fn lemma_one_test(q: Asked, part: Part, depth: nat)
    requires
        covered(part, depth),
        depth < depth_limit(),
    ensures
        holds(q, part, depth) == atom(q, part, depth, None),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        reveal_with_fuel(holds, 3);
        reveal_with_fuel(holds_tested, 3);
        lemma_child_below(part, 0);
        lemma_child_below(part, 1);
        lemma_simple_has_no_each(children(part)[0]);
        lemma_simple_has_no_each(children(part)[1]);
        assert(eaches_of(part) =~= Seq::<Part>::empty());
    }
}

/// The meaning of such a comparison: whether the pattern is found in
/// the other side.
#[verifier::spinoff_prover]
proof fn lemma_holds_pattern(q: Asked, part: Part, depth: nat)
    requires
        covered(part, depth),
        depth < depth_limit(),
    ensures
        part.is matches Kind::Compare(left, sign, right, nocase) && (pattern_and_other(
            *left,
            *right,
        ) matches Some((pattern, other)) && holds(q, part, depth) == (literal_found(
            pattern,
            meant(q, other, depth + 1, None),
            case_of_sides(q, nocase, typing(q, other), Typing::Unknown),
        ) != (sign is Ne))),
{
    hide(literal_found);
    hide(side);
    hide(covered_plain);
    lemma_one_test(q, part, depth);
    reveal_with_fuel(atom, 2);
}

/// What a test of a regular expression says of one value: whether the pattern
/// is found in its text, or is not where the test is negated.
proof fn lemma_pattern_passes(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    how: How,
    v: Value,
    pattern: Text,
)
    requires
        single(v),
        op == means::Op::Regex(
            means::Choice::Set(Dialect::Re2),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
        !how.all,
        how.every is None,
        how.converted is None,
        how.missing == if how.negated {
            Truth::True
        } else {
            Truth::False
        },
    ensures
        passes(e, own, op, case, how, v, seq![Value::Str(pattern)]) == (found_in(pattern, v, case)
            != how.negated),
{
    let u = Value::Str(pattern);
    let values = seq![u];
    lemma_one_is_settled(v);
    lemma_compared_ones(values, opentide_semantics::words::Elements::Any);
    assert(against(values) =~= values);
    assert(values[0] == u);
    assert(listed(one(v)) =~= seq![one(v)]);
    assert(listed(one(v))[0] == one(v));
    let said = compare(e, own, asking(op, case, None), one(v), u);
    reveal(compare);
    reveal(on_texts);
    assert(said is True == found_in(pattern, v, case));
}

} // verus!

/// The texts a pattern may be, written as a string or between slashes.
#[verus_spec(r =>
    ensures
        one_text(*part) matches Some(text) ==> (r matches Some(of) && of@.len() == 1 && of@[0]@ == text),
)]
pub(super) fn patterns_of(part: &Part) -> Option<Vec<String>> {
    if let Some(pattern) = regex_literal(part) {
        return Some(vec![pattern.clone()]);
    }
    match &part.is {
        Kind::Text(readings) => {
            if readings.is_empty() {
                None
            } else if readings.len() == 1 {
                Some(vec![readings[0].clone()])
            } else {
                Some(readings.clone())
            }
        }
        _ => None,
    }
}

verus! {

/// Whether the group that a `(` opens captures, by what follows it from `i`: every one
/// that no `?` follows, and of those after a `?` the named ones, `(?<` and `(?P<`.
pub(super) open spec fn captures_at(t: Seq<char>, i: int) -> bool {
    ||| !(i < t.len() && t[i] == '?')
    ||| i + 1 < t.len() && t[i + 1] == '<'
    ||| i + 2 < t.len() && t[i + 1] == 'P' && t[i + 2] == '<'
}

/// How many groups of a RE2 text capture, from `i` on, `class` where a class is open: a
/// `\` takes the character after it, `[` opens a class and `]` closes it, and a `(`
/// outside a class counts where it captures ([`captures_at`]).
pub(super) open spec fn groups_from(t: Seq<char>, i: int, class: bool) -> nat
    decreases t.len() + 1 - i,
{
    if i < 0 || i >= t.len() {
        0
    } else if t[i] == '\\' {
        groups_from(t, i + 2, class)
    } else if t[i] == '[' {
        groups_from(t, i + 1, true)
    } else if t[i] == ']' {
        groups_from(t, i + 1, false)
    } else {
        (if t[i] == '(' && !class && captures_at(t, i + 1) {
            1nat
        } else {
            0nat
        }) + groups_from(t, i + 1, class)
    }
}

} // verus!
/// How many capture groups a RE2 pattern has, counted in its text ([`groups_from`]): for
/// a pattern that the evaluator does not read.
#[verus_spec(r =>
    ensures
        r == groups_from(pattern@, 0, false),
)]
pub(super) fn groups(pattern: &str) -> usize {
    let all = characters(pattern);
    let (mut i, mut count, mut class) = (0, 0, false);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == pattern@,
            i <= all@.len(),
            count <= i,
            count + groups_from(all@, i as int, class) == groups_from(all@, 0, false),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        match all[i] {
            '\\' => {
                proof! {
                    if i + 1 >= all@.len() {
                        assert(groups_from(all@, i + 2, class) == 0);
                    }
                }
                if i + 1 < all.len() {
                    i += 1;
                }
            }
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                // `(?:`, `(?i)` capture nothing; `(?P<name>` and `(?<name>` do.
                let at = i + 1;
                let captures = !(at < all.len() && all[at] == '?')
                    || (at + 1 < all.len() && all[at + 1] == '<')
                    || (at + 1 < all.len()
                        && all[at + 1] == 'P'
                        && at + 2 < all.len()
                        && all[at + 2] == '<');
                if captures {
                    count += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    count
}

#[cfg(test)]
mod tests {
    use super::super::captures::groups_in;
    use super::groups;

    /// The count is the evaluator's where it reads the pattern.
    #[test]
    fn the_groups_counted_are_those_the_evaluator_reads() {
        for pattern in [
            "a",
            "(a)",
            "(a)(b(c))",
            "(?:a)(b)",
            "(?i)(a)",
            "(?P<name>a)",
            "(?<name>a)",
            r"\((a)\)",
            r"a\\(b)",
            "[(](a)",
            r"[\]](a)",
        ] {
            assert_eq!(Some(groups(pattern)), groups_in(pattern, true), "{pattern}");
        }
    }
}

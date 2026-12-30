//! Regular expressions: a test of one, and what `re.*` reads of its pattern
//! and its replacement.
//!
//! What is proved: where [`covered`] holds, `=` with a regular expression is true
//! exactly when it is found in the value's text, and `!=` exactly when it is not.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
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
use super::boxes::simple;
use super::compare::Compare;
#[cfg(verus_keep_ghost)]
use super::compare::{sided, single};
use super::expr::regex_literal;
#[cfg(verus_keep_ghost)]
use super::expr::{covered_plain, gives_truth, ready};
#[cfg(verus_keep_ghost)]
use super::fits::fits;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::found_in;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    atom, depth_limit, eaches, eaches_of, holds, tested as holds_tested, typing, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, says};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{against, asking, lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::{tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{Dialect, Span, Truth};

#[verus_verify]
impl Lowering<'_, '_> {
    /// A regular expression test. A leading `(?i)` is its case. `negated` where
    /// it is to find nothing, which it also does in a missing value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, of, s, v)]
                worth(w, of, s, v) && single(v) && readings@.len() == 1 && unflagged(readings@[0]@)
                    && !nocase && !self.search ==> true_when(
                    w,
                    r,
                    s,
                    found_in(readings@[0]@, v, Case::Exact) != negated,
                ),
    )]
    pub(super) fn pattern(
        &self,
        of: Term,
        readings: &[String],
        nocase: bool,
        at: ByteSpan,
        negated: bool,
    ) -> Predicate {
        // The readings of a text have the same letters.
        let first = if readings.is_empty() {
            ""
        } else {
            readings[0].as_str()
        };
        let (_, case) = self.case_of_pattern(first, nocase);
        let mut texts: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= readings@.len(),
                texts@.len() == i,
                forall|k: int| 0 <= k < i && unflagged(#[trigger] readings@[k]@) ==> texts@[k]@ == readings@[k]@,
            decreases readings@.len() - i,
        ))]
        while i < readings.len() {
            texts.push(
                self.case_of_pattern(readings[i].as_str(), nocase)
                    .0
                    .to_owned(),
            );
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
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, tested_term, s, v)]
                worth(w, tested_term, s, v) && single(v) && readings@.len() == 1 && unflagged(readings@[0]@)
                    && !nocase && !self.search implies true_when(w, r, s, found_in(readings@[0]@, v, Case::Exact) != negated) by {
                let u = Value::Str(readings@[0]@);
                assert(texts@[0]@ == readings@[0]@);
                assert(worth(w, written, s, u));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, found_in(readings@[0]@, v, Case::Exact) != negated) by {
                    let t = p->Test_0;
                    Case::Exact.lemma_reads();
                    Dialect::Re2.lemma_reads();
                    Span::Part.lemma_reads();
                    assert(op_says(op, t.op));
                    assert(case_says(op, t.case));
                    reveal_strlit("");
                    assert(""@ =~= Seq::<char>::empty());
                    lemma_made_so_tells(w, p, tested_term, op, seq![written], how, s, v, seq![u]);
                    lemma_pattern_passes(w.env, w.module.tokenizers, t.op, how, v, readings@[0]@);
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
        decreases *expr, 5nat,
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
        proof! {
            lemma_child_below(*expr, 0);
            lemma_child_below(*expr, 1);
            assert(children(*expr)[0] == *left && children(*expr)[1] == *right);
        }
        let value = self.value(other, ctx, depth + 1);
        proof_decl! { let ghost (between, read) = (*self, value); }
        // `!=` is `not =`: it holds where the value is missing.
        let written = [pattern.clone()];
        let negated = matches!(op, Compare::Ne);
        let r = self.pattern(value, &written, nocase, at, negated);
        proof! {
            if covered(*expr, depth as nat) && old(self).quantified is None {
                let below = depth as nat + 1;
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    assert(ready(*old(self), ctx, q, *left, below));
                    assert(ready(*old(self), ctx, q, *right, below));
                    assert(worth(w, read, s, meant(q, *other, below, None)));
                    assert(q.search == self.search);
                    lemma_holds_pattern(q, *expr, depth as nat);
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

/// Whether [`Lowering::compared_to_pattern`] is proved of a part: `=` or `!=`,
/// without `nocase`, of a side that [`sided`] has and whose value is proved, and
/// a pattern that is [`unflagged`].
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    part.is matches Kind::Compare(left, sign, right, nocase) && {
        &&& !nocase
        &&& sign is Eq || sign is Ne
        &&& simple(part)
        &&& pattern_and_other(*left, *right) matches Some((pattern, other)) && unflagged(pattern)
            && sided(other) && covered_plain(other, depth + 1)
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
        assert(eaches(*left) =~= Seq::<Part>::empty());
        assert(eaches(*right) =~= Seq::<Part>::empty());
        assert(eaches_of(part) =~= Seq::<Part>::empty());
    }
}

/// The meaning of such a comparison in a rule: whether the pattern is found in
/// the other side.
#[verifier::spinoff_prover]
proof fn lemma_holds_pattern(q: Asked, part: Part, depth: nat)
    requires
        covered(part, depth),
        depth < depth_limit(),
        !q.search,
    ensures
        part.is matches Kind::Compare(left, sign, right, _) && (pattern_and_other(
            *left,
            *right,
        ) matches Some((pattern, other)) && holds(q, part, depth) == (found_in(
            pattern,
            meant(q, other, depth + 1, None),
            Case::Exact,
        ) != (sign is Ne))),
{
    hide(found_in);
    hide(simple);
    hide(covered_plain);
    hide(typing);
    lemma_one_test(q, part, depth);
    reveal_with_fuel(atom, 2);
}

/// What a test of a regular expression says of one value: whether the pattern
/// is found in its text, or is not where the test is negated.
proof fn lemma_pattern_passes(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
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
        passes(e, own, op, Case::Exact, how, v, seq![Value::Str(pattern)]) == (found_in(
            pattern,
            v,
            Case::Exact,
        ) != how.negated),
{
    let u = Value::Str(pattern);
    let values = seq![u];
    lemma_one_is_settled(v);
    lemma_compared_ones(values, opentide_semantics::words::Elements::Any);
    assert(against(values) =~= values);
    assert(values[0] == u);
    assert(listed(one(v)) =~= seq![one(v)]);
    assert(listed(one(v))[0] == one(v));
    let said = compare(e, own, asking(op, Case::Exact, None), one(v), u);
    reveal(compare);
    reveal(on_texts);
    assert(said is True == found_in(pattern, v, Case::Exact));
}

} // verus!

/// The texts a pattern may be, written as a string or between slashes.
// unproved(pending #5246)
pub(super) fn patterns_of(part: &Part) -> Option<Vec<String>> {
    if let Some(pattern) = regex_literal(part) {
        return Some(vec![pattern.clone()]);
    }
    let Kind::Text(readings) = &part.is else {
        return None;
    };
    Some(readings.clone()).filter(|texts| !texts.is_empty())
}

/// How many capture groups a RE2 pattern has.
pub(super) fn groups(pattern: &str) -> usize {
    let mut chars = pattern.chars().peekable();
    let (mut count, mut class) = (0, false);
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                // `(?:`, `(?i)` capture nothing; `(?P<name>` and `(?<name>` do.
                let rest: String = chars.clone().take(3).collect();
                if !rest.starts_with('?') || rest == "?P<" || rest.starts_with("?<") {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    count
}

/// A YARA-L replacement as the core's: `\1` is `${1}`, and `$` is itself.
pub(super) fn replacement(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '$' => out.push_str("$$"),
            '\\' => match chars.next() {
                Some(d) if d.is_ascii_digit() => {
                    out.push_str("${");
                    out.push(d);
                    out.push('}');
                }
                Some(other) => out.push(other),
                None => out.push('\\'),
            },
            c => out.push(c),
        }
    }
    out
}

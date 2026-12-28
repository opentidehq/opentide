//! Comparisons and patterns of what `TO_LOWER` and `TO_UPPER` give, which the
//! engine reads without computing the call, and `LIKE` and `RLIKE`.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Compare, Expr, Like, Says};

use super::compared::test;
use super::condition::negated_if;
use super::expr::{Lower, Stands, constant, pure};
#[cfg(verus_keep_ghost)]
use super::fits::{compare_of, keeps, truth_of};
use super::value::{Ty, Val};
use crate::eql::value::{Folded, folded};
use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why};
use crate::words::{Case, Dialect, Span, Truth, Wildcards};
use vstd::prelude::*;

/// Why what `TO_LOWER` or `TO_UPPER` reads is left out.
const IN_THE_OTHER_CASE: &str = "no text in one letter case is equal to one in the other";

#[verus_verify]
impl Lower<'_> {
    /// What a call of `TO_LOWER` or `TO_UPPER` reads under every such call, and
    /// whether the outer one is the first: the engine compares that
    /// (`unwrapCase`).
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn cased<'e>(&self, of: &'e Expr) -> Option<(&'e Expr, bool)> {
        let (mut read, lower) = self.casing(of)?;
        while let Some((inner, _)) = self.casing(read) {
            read = inner;
        }
        Some((read, lower))
    }

    /// The argument of a call of `TO_LOWER` or `TO_UPPER`, and whether it is the
    /// first.
    // unproved(pending #5242)
    #[expect(clippy::unused_self, reason = "one of the conditions")]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn casing<'e>(&self, of: &'e Expr) -> Option<(&'e Expr, bool)> {
        let Says::Call(call) = &of.says else {
            return None;
        };
        if call.args.len() != 1 || call.is_quoted {
            return None;
        }
        let name = call.name.as_str();
        if name == "to_lower" {
            Some((&call.args[0], true))
        } else if name == "to_upper" {
            Some((&call.args[0], false))
        } else {
            None
        }
    }

    /// The call of `TO_LOWER` or `TO_UPPER` that a part of an `OR` tests for
    /// equality, and the texts: `==`, `IN`, and patterns that are each one same
    /// text, which the engine writes as `==` before any other rule
    /// (`ReplaceRegexMatch.java`).
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn tested<'e>(&self, part: &'e Expr) -> Option<(&'e Expr, Vec<String>)> {
        match &part.says {
            Says::Compare(Compare::Eq, left, right) => {
                if self.cased(left).is_some()
                    && let Some(text) = self.string(right)
                {
                    return Some((left, vec![text]));
                }
                if self.cased(right).is_some()
                    && let Some(text) = self.string(left)
                {
                    return Some((right, vec![text]));
                }
                None
            }
            Says::In(of, false, values) => {
                self.cased(of)?;
                Some((of, self.strings(values)?))
            }
            Says::Like(like) if !like.is_not => {
                self.cased(&like.of)?;
                let text = one_plain(&self.strings(&like.patterns)?, like.is_regex)?;
                Some((&like.of, vec![text]))
            }
            _ => None,
        }
    }

    /// `TO_LOWER(x) == "a"`, which the engine does not compute: it compares
    /// `x` and ignores the letter case of ASCII, and where the text is in the
    /// other case it answers without a comparison: `==` is false, and `!=`, which
    /// it makes of a `NOT` before that, asks whether `x` has a value.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r matches Some(p) ==> (compare_of(*expr, operator, *left, *right) ==> truth_of(*old(self), p, *expr, Stands { under_not, ..stands })),
    )]
    pub(super) fn recased(
        &mut self,
        expr: &Expr,
        operator: Compare,
        left: &Expr,
        right: &Expr,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        if stands.several || !matches!(operator, Compare::Eq | Compare::Ne) {
            return None;
        }
        let (read, lower, says) = match (self.cased(left), self.cased(right)) {
            (Some((read, lower)), None) => (read, lower, right),
            (None, Some((read, lower))) => (read, lower, left),
            _ => return None,
        };
        let differ = matches!(operator, Compare::Ne);
        let of = match self.string(says) {
            Some(text) => self.equal_in_case(read, lower, &text, differ, under_not, stands),
            // One it computes first, from no column.
            None if !matches!(says.says, Says::Null) && !says.has_name => {
                let left = self.value(left, stands).term;
                let right = self.value(right, stands).term;
                let sign = if differ { "!=" } else { "==" };
                Predicate::truth(Term::boxed(pure(sign, vec![left, right])))
            }
            None => return None,
        };
        Some(of.at(self.s.place(expr.at), self.s.via()))
    }

    /// Whether what `read` gives, in the case the call puts it in, is a text.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn equal_in_case(
        &mut self,
        read: &Expr,
        lower: bool,
        says: &str,
        differ: bool,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        let place = read.outer;
        let read = self.value(read, stands);
        if !in_case(says, lower) {
            // What `under_not` gives stands under a `not`.
            return match (differ, under_not) {
                (true, false) => Predicate::present(read.term),
                (false, true) => Predicate::not(Predicate::present(read.term)),
                (differ, _) => {
                    self.s.leave_out(place, IN_THE_OTHER_CASE);
                    Predicate::literal(if differ { Truth::True } else { Truth::False })
                }
            };
        }
        let of = if says.is_ascii() {
            let says = constant(Constant::Text(says.to_owned()), Ty::Text);
            test(read, Op::Eq(Some(Choice::of(Case::Ascii))), vec![says])
        } else {
            let args = vec![read.term, Term::text(says)];
            Predicate::truth(Term::boxed(pure("equal in any case", args)))
        };
        match (differ, says.is_ascii()) {
            (false, _) => of,
            (true, true) => of.negated(),
            // Only a test has a flag for it.
            (true, false) => Predicate::not(of),
        }
    }

    /// `LIKE` and `RLIKE`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            (expr.says matches Says::Like(l) && l == *like) ==> truth_of(*old(self), r, *expr, Stands { under_not, ..stands }),
    )]
    pub(super) fn like(
        &mut self,
        expr: &Expr,
        like: &Like,
        under_not: bool,
        stands: Stands,
    ) -> Predicate {
        let patterns = self.strings(&like.patterns);
        if let Some(of) = self.like_cased(like, patterns.as_ref(), under_not, stands) {
            return of;
        }
        let of = self.value(&like.of, stands);
        let Some(patterns) = patterns else {
            return self.like_computed(expr, like, of, stands);
        };
        let every = every_text(&patterns, like.is_regex);
        if every.is_none() {
            let mut args = vec![of.term];
            let mut i = 0;
            while i < patterns.len() {
                args.push(Term::text(&patterns[i]));
                i += 1;
            }
            let of = Predicate::truth(Term::boxed(pure("RLIKE", args)));
            return negated_if(like.is_not, of);
        }
        if matches!(every, Some(true)) {
            return negated_if(like.is_not, Predicate::present(of.term));
        }
        let op = if like.is_regex {
            let case = Choice::of(Case::Exact);
            Op::Regex(case, Dialect::Lucene, "s", Span::Whole)
        } else {
            Op::Glob(Choice::of(Case::Exact), Wildcards::StarMark)
        };
        let of = test(of, op, texts(&patterns));
        if like.is_not { of.negated() } else { of }
    }

    /// The texts that some expressions are, where each is one.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn strings(&self, parts: &[Expr]) -> Option<Vec<String>> {
        let mut texts = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            texts.push(self.string(&parts[i])?);
            i += 1;
        }
        Some(texts)
    }

    /// A `LIKE` of patterns that the engine cannot read: a box.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn like_computed(&mut self, expr: &Expr, like: &Like, of: Val, stands: Stands) -> Predicate {
        let mut args = vec![of.term];
        let mut i = 0;
        while i < like.patterns.len() {
            args.push(self.value(&like.patterns[i], stands).term);
            i += 1;
        }
        let of = pure(if like.is_regex { "RLIKE" } else { "LIKE" }, args);
        let place = self.s.place(expr.at);
        let of = Predicate::truth(Term::boxed(of).at(place, self.s.via()));
        negated_if(like.is_not, of)
    }

    /// `LIKE` of a `TO_LOWER` or a `TO_UPPER` with patterns the query writes.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn like_cased(
        &mut self,
        like: &Like,
        patterns: Option<&Vec<String>>,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        let patterns = patterns?;
        // An `IN` of several texts computes the call.
        if stands.several && one_plain(patterns, like.is_regex).is_some() {
            return None;
        }
        let (read, lower) = self.cased(&like.of)?;
        self.like_in_case(read, lower, patterns, like, under_not, stands)
    }

    /// `LIKE` and `RLIKE` of a `TO_LOWER` or a `TO_UPPER`. `None` where the
    /// engine computes the call.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn like_in_case(
        &mut self,
        read: &Expr,
        lower: bool,
        patterns: &[String],
        like: &Like,
        under_not: bool,
        stands: Stands,
    ) -> Option<Predicate> {
        let (negated, regex) = (like.is_not, like.is_regex);
        if all_in_other_case(patterns, lower) {
            // A pattern of plain characters is `==`.
            if patterns.len() == 1 && is_plain(&patterns[0], regex) {
                let only = &patterns[0];
                return Some(self.equal_in_case(read, lower, only, negated, under_not, stands));
            }
            // Nothing reads what the letters are changed of.
            self.s.leave_out(read.outer, IN_THE_OTHER_CASE);
            return Some(negated_if(negated, Predicate::literal(Truth::False)));
        }
        // The engine drops the patterns in the other case, and reads the rest
        // with no regard to case.
        let kept = in_the_case(patterns, lower);
        if !matches!(every_text(&kept, regex), Some(false)) {
            return None;
        }
        let read = self.value(read, stands);
        let said = if regex {
            regex_ignoring_case(&kept)
        } else {
            glob_ignoring_case(kept.clone(), patterns.len() == 1)
        };
        let of = if let Some((op, kept)) = said {
            test(read, op, texts(&kept))
        } else {
            let name = if regex { "RLIKE" } else { "LIKE" };
            let mut args = vec![Argument::Of(read.term)];
            let mut i = 0;
            while i < kept.len() {
                args.push(Argument::Of(Term::text(&kept[i])));
                i += 1;
            }
            let of = Boxed::new(name, Why::Unsupported, args);
            Predicate::truth(Term::boxed(of))
        };
        Some(if negated { of.negated() } else { of })
    }
}

/// The one text that each of some patterns is, where each is that same text of
/// itself.
// unproved(pending #5242)
fn one_plain(patterns: &[String], regex: bool) -> Option<String> {
    if patterns.is_empty() || !is_plain(&patterns[0], regex) {
        return None;
    }
    let mut i = 1;
    while i < patterns.len() {
        if patterns[i] != patterns[0] {
            return None;
        }
        i += 1;
    }
    Some(patterns[0].clone())
}

/// The patterns that are in the case that the call puts a text in.
// unproved(pending #5242)
fn in_the_case(patterns: &[String], lower: bool) -> Vec<String> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < patterns.len() {
        if in_case(&patterns[i], lower) {
            kept.push(patterns[i].clone());
        }
        i += 1;
    }
    kept
}

/// Whether every pattern is of ASCII alone.
// unproved(pending #5242)
fn all_ascii(patterns: &[String]) -> bool {
    let mut i = 0;
    while i < patterns.len() {
        if !patterns[i].is_ascii() {
            return false;
        }
        i += 1;
    }
    true
}

/// Each pattern as a constant.
// unproved(pending #5242)
fn texts(patterns: &[String]) -> Vec<Val> {
    let mut values = Vec::new();
    let mut i = 0;
    while i < patterns.len() {
        values.push(constant(Constant::Text(patterns[i].clone()), Ty::Text));
        i += 1;
    }
    values
}

/// How regular expressions are said so that they ignore the case of their
/// letters as the index does: not that of a range. `None` where nothing says it.
// unproved(pending #5242)
fn regex_ignoring_case(patterns: &[String]) -> Option<(Op, Vec<String>)> {
    let (case, texts) = match folded(patterns)? {
        Folded::Every(texts) => (Case::Simple, texts),
        Folded::Written(texts) => (Case::Exact, texts),
    };
    let op = Op::Regex(Choice::of(case), Dialect::Lucene, "s", Span::Whole);
    Some((op, texts))
}

/// The same of the patterns of `LIKE`, for ASCII alone. One pattern is a query of
/// the index's own, which folds ASCII. A list is an automaton, which folds as a
/// regular expression.
// unproved(pending #5242)
fn glob_ignoring_case(patterns: Vec<String>, alone: bool) -> Option<(Op, Vec<String>)> {
    if !all_ascii(&patterns) {
        return None;
    }
    let case = if alone { Case::Ascii } else { Case::Simple };
    Some((Op::Glob(Choice::of(case), Wildcards::StarMark), patterns))
}

/// Whether one of some patterns asks only for a value; `None` where nobody
/// reads that of a regular expression.
// unproved(pending #5242)
fn every_text(patterns: &[String], regex: bool) -> Option<bool> {
    let mut every = Some(false);
    let mut i = 0;
    while i < patterns.len() {
        let one = if regex {
            every_of_regex(&patterns[i])
        } else {
            Some(any_text(&patterns[i]))
        };
        every = match (every, one) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        };
        i += 1;
    }
    every
}

/// Whether a regular expression matches every text, where that is read.
fn every_of_regex(pattern: &str) -> Option<bool> {
    opentide_lucene::regexp::matches_everything(pattern)
}

/// Whether `LIKE` of this pattern asks only for a value.
// unproved(pending #5242)
fn any_text(pattern: &str) -> bool {
    let bytes = pattern.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'*' {
            return false;
        }
        i += 1;
    }
    !bytes.is_empty()
}

/// Whether no pattern is in the case that the call puts a text in.
// unproved(pending #5242)
fn all_in_other_case(patterns: &[String], lower: bool) -> bool {
    let mut i = 0;
    while i < patterns.len() {
        if in_case(&patterns[i], lower) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a pattern is a text of itself: no character of it has a meaning.
// unproved(pending #5242)
fn is_plain(pattern: &str, regex: bool) -> bool {
    if regex {
        !pattern.contains([
            '.', '?', '+', '*', '|', '{', '}', '[', ']', '(', ')', '"', '\\', '#', '@', '&', '<',
            '>', '~',
        ])
    } else {
        !pattern.contains(['*', '?', '\\'])
    }
}

/// Whether a text is in lower case, or in upper case.
// unproved(pending #5242)
fn in_case(says: &str, lower: bool) -> bool {
    if lower {
        says.to_lowercase() == says
    } else {
        says.to_uppercase() == says
    }
}

//! `join` and `lookup`.
//!
//! A `join` that keeps the rows of one side that have a match on the other, or have none, is
//! proved to give those ([`crate::kql::matched`]). The rest is not yet.
//!
//! Verus: pending #5243

use super::union::fresh;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, From, Keys, Limit, Order, Plan, Term, Why};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::matched::{
    all_compare, compares, keeps_by, keeps_one, keeps_right, keys_say, lemma_join_open,
    lemma_join_past, lemma_joined, lemma_more_keys, lemma_no_join, lemma_pairs_lost,
    lemma_pairs_next, lemma_pairs_of_all, walks_join, word_of_kind,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::joined::{Kind, every, kind_of, pair_of, pairs_of};
use crate::kql::tree::{Expr, Join, Says};
use crate::kql::types::{Table, Type};
use crate::words::{BoxRows, JoinKind, MissingKey};
use opentide_core::ByteSpan;
use std::collections::BTreeSet;
use vstd::prelude::*;

/// `$left.a`: whether it is the left's, and its name.
#[verus_spec(r =>
    ensures
        match r {
            Some((left, name)) => of.says matches Says::Side(l, n) && l == left && n@ == name@,
            None => !(of.says is Side),
        },
)]
fn sided(of: &Expr) -> Option<(bool, &str)> {
    match &of.says {
        Says::Side(left, name) => Some((*left, name.as_str())),
        _ => None,
    }
}

/// The kind of a `join` that keeps the rows of one side as they are, and whether that is the
/// right one.
#[verus_spec(r =>
    ensures
        match r {
            Some((join, right)) => kind_of(*of) matches Some(kind) && keeps_one(kind)
                && join == word_of_kind(kind) && right == keeps_right(kind),
            None => !(kind_of(*of) matches Some(kind) && keeps_one(kind)),
        },
)]
fn keeps_side(of: &Join) -> Option<(JoinKind, bool)> {
    let Some(kind) = &of.kind else {
        return None;
    };
    let kind = kind.as_str();
    if of.looks_up
        || kind == "innerunique"
        || kind == "inner"
        || kind == "leftouter"
        || kind == "rightouter"
        || kind == "fullouter"
    {
        None
    } else if kind == "leftsemi" {
        Some((JoinKind::Semi, false))
    } else if kind == "leftanti" || kind == "anti" || kind == "leftantisemi" {
        Some((JoinKind::Anti, false))
    } else if kind == "rightsemi" {
        Some((JoinKind::Semi, true))
    } else if kind == "rightanti" || kind == "rightantisemi" {
        Some((JoinKind::Anti, true))
    } else {
        None
    }
}

/// The keys of a pair of columns, that of the side that is kept first (`swapped`: the right
/// one). None where they are not of one type.
#[verus_spec(r =>
    ensures
        match r {
            Some(keys) => compares(known(left.columns@), known(right.columns@), (on_left@, on_right@))
                && keys_say(keys@, seq![(on_left@, on_right@)], swapped),
            None => !compares(known(left.columns@), known(right.columns@), (on_left@, on_right@)),
        },
)]
fn key_of(
    on_left: &str,
    on_right: &str,
    left: &Table,
    right: &Table,
    swapped: bool,
) -> Option<Vec<(Term, Term)>> {
    let (Some(ty), Some(other)) = (left.find(on_left), right.find(on_right)) else {
        return None;
    };
    if ty.is_loose() || !ty.is(other) {
        return None;
    }
    let (first, second) = (Term::field(on_left, None), Term::field(on_right, None));
    Some(vec![if swapped {
        (second, first)
    } else {
        (first, second)
    }])
}

/// The keys of one condition of an `on`. None where it is not of columns of one type each.
#[verus_spec(r =>
    ensures
        match r {
            Some(keys) => all_compare(known(left.columns@), known(right.columns@), pair_of(*of))
                && keys_say(keys@, pair_of(*of)->0, swapped),
            None => !all_compare(known(left.columns@), known(right.columns@), pair_of(*of)),
        },
    decreases *of,
)]
fn keys_in(of: &Expr, left: &Table, right: &Table, swapped: bool) -> Option<Vec<(Term, Term)>> {
    let (a, b): (&str, &str) = match &of.says {
        Says::Name(name) => (&name.text, &name.text),
        Says::All(parts) => {
            proof! {
                lemma_pairs_of_all(*of, parts@.len());
                assert(parts@.take(parts@.len() as int) =~= parts@);
            }
            return keys_of(parts, left, right, swapped);
        }
        Says::Compare(written, a, b) if written.as_str() == "==" => match (sided(a), sided(b)) {
            (Some((true, a)), Some((false, b))) | (Some((false, b)), Some((true, a))) => (a, b),
            _ => return None,
        },
        _ => return None,
    };
    let r = key_of(a, b, left, right, swapped);
    proof! {
        assert(pair_of(*of) == Some(seq![(a@, b@)]));
        assert(seq![(a@, b@)][0] == (a@, b@));
    }
    r
}

/// The keys of the conditions of an `on`.
#[verus_spec(r =>
    ensures
        match r {
            Some(keys) => all_compare(known(left.columns@), known(right.columns@), pairs_of(on@))
                && keys_say(keys@, pairs_of(on@)->0, swapped),
            None => !all_compare(known(left.columns@), known(right.columns@), pairs_of(on@)),
        },
    decreases *on,
)]
#[expect(clippy::ptr_arg, reason = "a proof that the walk ends reads the `Vec`")]
#[expect(
    clippy::question_mark,
    reason = "the proof has more to say where there is none"
)]
fn keys_of(
    on: &Vec<Expr>,
    left: &Table,
    right: &Table,
    swapped: bool,
) -> Option<Vec<(Term, Term)>> {
    let mut keys: Vec<(Term, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost (l, r) = (known(left.columns@), known(right.columns@)); }
    proof! { assert(on@.take(0) =~= Seq::<Expr>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= on@.len(),
            l == known(left.columns@),
            r == known(right.columns@),
            all_compare(l, r, pairs_of(on@.take(i as int))),
            keys_say(keys@, pairs_of(on@.take(i as int))->0, swapped),
        decreases on@.len() - i,
    ))]
    while i < on.len() {
        let Some(mut more) = keys_in(&on[i], left, right, swapped) else {
            proof! {
                lemma_pairs_lost(l, r, on@, i as int, on@.len());
                assert(on@.take(on@.len() as int) =~= on@);
            }
            return None;
        };
        proof! {
            lemma_pairs_next(on@, i as int);
            lemma_more_keys(
                l, r, keys@, more@, pairs_of(on@.take(i as int))->0, pair_of(on@[i as int])->0, swapped,
            );
        }
        keys.append(&mut more);
        i += 1;
    }
    proof! { assert(on@.take(on@.len() as int) =~= on@); }
    Some(keys)
}

#[verus_verify]
impl Kql<'_> {
    /// `join` and `lookup`.
    #[verus_spec(r =>
        ensures
            walks_join(*old(self), left, *final(self), r, *of),
        decreases *of, 2nat,
    )]
    #[expect(
        clippy::manual_unwrap_or_default,
        reason = "Verus has no contract of `unwrap_or_default`"
    )]
    pub(super) fn joined(&mut self, left: Table, of: &Join, at: ByteSpan) -> Table {
        proof_decl! { let ghost from = left; }
        let left = Self::unordered(left);
        let Some(source) = &of.right else {
            let r = self.with_no_other(left, at);
            proof! { lemma_no_join(*old(self), from, *self, r, *of); }
            return r;
        };
        // What was too large for a module stays so, whatever the right side does.
        let large = self.s.take_large();
        proof_decl! { let ghost clean = *self; }
        let right = self.source(source);
        proof_decl! { let ghost (done, other) = (*self, right); }
        self.s.again_large(large);
        proof_decl! { let ghost now = *self; }
        if self.is_too_much() {
            let r = Self::nowhere(Plan::values(Vec::new(), Vec::new()));
            proof! { lemma_join_past(*old(self), from, clean, done, other, now, r, *of); }
            return r;
        }
        let right = Self::unordered(right);
        let (Some((join, swapped)), Some(on)) = (keeps_side(of), &of.on) else {
            let r = self.beside_each_other(left, right, of, at);
            proof! { lemma_no_join(*old(self), from, *self, r, *of); }
            return r;
        };
        // Without a key no two rows are said to match.
        let keys = match keys_of(on, &left, &right, swapped) {
            Some(keys) => keys,
            None => Vec::new(),
        };
        if keys.is_empty() {
            let large = self.s.take_large();
            let r = self.beside_each_other(left, right, of, at);
            self.s.again_large(large);
            proof! {
                lemma_join_open(*old(self), from, clean, done, other, now, *self, r, *of);
            }
            return r;
        }
        proof_decl! { let ghost said = keys@; }
        let (kept, by) = if swapped {
            (right, left)
        } else {
            (left, right)
        };
        let plan = Plan::join(join, kept.plan, by.plan, Keys::by(keys, MissingKey::Same));
        let r = Table { plan, ..kept };
        proof! {
            lemma_joined(
                *old(self), from, clean, done, other, now, r, *of, kind_of(*of)->0, said,
            );
        }
        r
    }

    /// One with no right side.
    // unproved(pending #5243): a stage that is not lowered
    #[verus_verify(external_body)]
    fn with_no_other(&mut self, left: Table, at: ByteSpan) -> Table {
        self.unlowered("join", at, left, BoxRows::Any)
    }

    /// The rows of both sides as the kind says, with the columns of each: what is not
    /// covered.
    // unproved(pending #5243): the kinds that give the columns of both sides, `lookup`, and an
    // `on` of other than columns of one type
    #[verus_verify(external_body)]
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn beside_each_other(&mut self, left: Table, right: Table, of: &Join, at: ByteSpan) -> Table {
        let looks_up = of.looks_up;
        let kind = of.kind.as_deref().or(looks_up.then_some("leftouter"));
        let mut pairs: Vec<(Term, Term)> = Vec::new();
        let mut same: Vec<(String, String)> = Vec::new();
        let paired = of.on.as_ref().is_some_and(|on| {
            on.iter()
                .all(|of| self.pairs(of, &left, &right, &mut pairs, &mut same))
        });
        if !paired {
            let name = if looks_up { "lookup" } else { "join" };
            let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
            let plan = Plan::boxed(of, vec![left.plan, right.plan], BoxRows::Any);
            return Self::nowhere(plan);
        }
        let flavour = kind.unwrap_or("innerunique");
        let (join, swapped) = match flavour {
            "innerunique" | "inner" => (JoinKind::Inner, false),
            "leftouter" => (JoinKind::Left, false),
            "rightouter" => (JoinKind::Right, false),
            "fullouter" | "outer" => (JoinKind::Full, false),
            "leftsemi" => (JoinKind::Semi, false),
            "rightsemi" => (JoinKind::Semi, true),
            "leftanti" | "anti" | "leftantisemi" => (JoinKind::Anti, false),
            "rightanti" | "rightantisemi" => (JoinKind::Anti, true),
            _ => return self.unlowered("join", at, left, BoxRows::Any),
        };
        let flip = |pairs: Vec<(Term, Term)>| pairs.into_iter().map(|(a, b)| (b, a)).collect();
        if matches!(join, JoinKind::Semi | JoinKind::Anti) {
            let (of, other, pairs) = if swapped {
                (right, left, flip(pairs))
            } else {
                (left, right, pairs)
            };
            return of.with(|plan| {
                Plan::join(join, plan, other.plan, Keys::by(pairs, MissingKey::Same))
            });
        }
        let mut left = left;
        if flavour == "innerunique" {
            // Of the left rows with one key, the engine keeps one.
            let per: Vec<Term> = pairs.iter().map(|(l, _)| l.again()).collect();
            let one = if kind.is_some() {
                Limit::stated(1)
            } else {
                Limit::by(From::Default, 1)
            };
            left =
                left.with(|plan| plan.keep(one, Keys::by(per, MissingKey::Same), Order::default()));
        }
        // Each of the right's columns is looked for among the left's.
        self.takes(right.columns.len() * left.columns.len().div_ceil(64));
        if self.is_too_much() {
            return left;
        }
        let on_left = |name: &str| left.find(name).is_some() || same.iter().any(|(l, _)| l == name);
        // The right's columns, those its keys name with them.
        let mut rights = right.columns.clone();
        for (_, r) in &same {
            if !rights.iter().any(|(n, _)| n == r) {
                rights.push((r.clone(), Type::Unknown));
            }
        }
        let mut columns = left.columns.clone();
        for (l, _) in &same {
            if !columns.iter().any(|(n, _)| n == l) {
                columns.push((l.clone(), Type::Unknown));
            }
        }
        // The names in use, as a set: `n` joins of one table try `n` names for
        // each of its columns.
        // A name of the right's own counts wherever it stands: beside `a`, its `a` and
        // `a1` are `a2` and `a1`, as measured.
        let mut taken: BTreeSet<String> = columns
            .iter()
            .chain(&rights)
            .map(|(c, _)| c.clone())
            .collect();
        let mut names = Vec::new();
        let mut gone = Vec::new();
        for (name, ty) in rights {
            let key = same.iter().any(|(_, r)| *r == name);
            if looks_up && key {
                if on_left(&name) {
                    if !same.iter().any(|(l, r)| *r == name && *l == name) {
                        let hidden = format!("key::{name}");
                        names.push((name, hidden.clone()));
                        gone.push(hidden);
                    }
                } else {
                    gone.push(name);
                }
                continue;
            }
            let new = if on_left(&name) {
                let new = fresh(&name, |n| taken.contains(n));
                names.push((name, new.clone()));
                new
            } else {
                name
            };
            taken.insert(new.clone());
            columns.push((new, ty));
        }
        // A column of two tables nobody knows the columns of, by the name it has
        // after a join.
        if left.open && right.open {
            for name in &self.names {
                if let Some(base) = name.strip_suffix('1')
                    && !base.is_empty()
                    && self.names.contains(base)
                    && !columns.iter().any(|(n, _)| n == name)
                    && !names.iter().any(|(old, _)| old == base)
                    && left.find(base).is_none()
                    && right.find(base).is_none()
                {
                    names.push((base.to_owned(), name.clone()));
                    columns.push((name.clone(), Type::Unknown));
                }
            }
        }
        let open = left.open || right.open;
        let plan = Plan::join(
            join,
            left.plan,
            right.plan,
            Keys::by(pairs, MissingKey::Same),
        );
        let plan = if names.is_empty() {
            plan
        } else {
            plan.renamed(names)
        };
        let plan = if gone.is_empty() {
            plan
        } else {
            plan.without(gone)
        };
        // A text of the right is known to be there by its own name, which the query may not
        // say: of `… | where a1 == ""` only the new one.
        self.never_missing(Table::new(plan, columns, open))
    }

    /// The columns a condition of a join compares. `false` where it is none.
    // unproved(pending #5243): an `on` of other than columns of one type
    #[verus_verify(external_body)]
    fn pairs(
        &mut self,
        of: &Expr,
        left: &Table,
        right: &Table,
        out: &mut Vec<(Term, Term)>,
        same: &mut Vec<(String, String)>,
    ) -> bool {
        match &of.says {
            Says::Name(name) => {
                let name = name.text.clone();
                // A text beside a column of any type is compared as one.
                let texts = [left.find(&name), right.find(&name)].contains(&Some(Type::Str));
                let side = |kql: &mut Self, table: &Table| {
                    let term = Term::field(&name, None);
                    match table.find(&name) {
                        Some(ty) if texts && ty.is_loose() => kql.converted(term, ty, Type::Str),
                        None if texts => kql.converted(term, Type::Unknown, Type::Str),
                        _ => term,
                    }
                };
                let pair = (side(self, left), side(self, right));
                out.push(pair);
                same.push((name.clone(), name));
                true
            }
            Says::All(parts) => {
                let mut all = true;
                for part in parts {
                    all &= self.pairs(part, left, right, out, same);
                }
                all
            }
            Says::Compare(written, a, b) if written == "==" => {
                let ((Some((true, a)), Some((false, b))) | (Some((false, b)), Some((true, a)))) =
                    (sided(a), sided(b))
                else {
                    return false;
                };
                let (at, bt) = (
                    left.find(a).unwrap_or(Type::Unknown),
                    right.find(b).unwrap_or(Type::Unknown),
                );
                let to = match (at.is_loose(), bt.is_loose()) {
                    (true, false) => bt,
                    (false, true) => at,
                    _ => Type::Unknown,
                };
                let l = self.converted(Term::field(a, None), at, to);
                let r = self.converted(Term::field(b, None), bt, to);
                out.push((l, r));
                same.push((a.to_owned(), b.to_owned()));
                true
            }
            _ => false,
        }
    }
}

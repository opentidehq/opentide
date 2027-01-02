//! `join` and `lookup`.
//!
//! A `join` that keeps the rows of one side that have a match on the other, or have none, is
//! proved to give those ([`crate::kql::matched`]), and so is one that gives the columns of both
//! sides, of tables whose columns are all known ([`crate::kql::abreast`]).
//!
//! Verus: pending #5243

use super::beside::{Beside, beside, gives_both, side_by_side};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, From, Keys, Limit, Plan, Term, Why};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::MOST_WORK;
#[cfg(verus_keep_ghost)]
use crate::kql::abreast::{is_abreast, is_one, is_side_by_side};
use crate::kql::copies::Copies;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::matched::{
    all_compare, compares, is_both, keeps_by, keeps_right, keys_say, lemma_both_joined,
    lemma_join_open, lemma_join_past, lemma_joined, lemma_more_keys, lemma_no_join, lemma_no_pairs,
    lemma_pairs_lost, lemma_pairs_next, lemma_pairs_of_all, walks_join, word_of_kind,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::joined::{Kind, keeps_one, kind_of, pair_of, pairs_of};
#[cfg(verus_keep_ghost)]
use crate::kql::naming::texts_of;
#[cfg(verus_keep_ghost)]
use crate::kql::paired::word_beside;
use crate::kql::tree::{Expr, Join, Says};
use crate::kql::types::{Table, Type};
use crate::words::{BoxRows, JoinKind, MissingKey};
use opentide_core::ByteSpan;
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

/// The names of the columns that an `on` pairs, the left's first.
type Pairs = Vec<(String, String)>;

/// The names of the columns that one condition of an `on` pairs, the left's first.
#[verus_spec(r =>
    ensures
        match r {
            Some(names) => pair_of(*of) == Some(texts_of(names@)),
            None => pair_of(*of) is None,
        },
    decreases *of,
)]
fn named_in(of: &Expr) -> Option<Vec<(String, String)>> {
    let (a, b): (&str, &str) = match &of.says {
        Says::Name(name) => (&name.text, &name.text),
        Says::All(parts) => {
            proof! {
                lemma_pairs_of_all(*of, parts@.len());
                assert(parts@.take(parts@.len() as int) =~= parts@);
            }
            return named_by(parts);
        }
        Says::Compare(written, a, b) if written.as_str() == "==" => match (sided(a), sided(b)) {
            (Some((true, a)), Some((false, b))) | (Some((false, b)), Some((true, a))) => (a, b),
            _ => return None,
        },
        _ => return None,
    };
    let r = vec![(a.to_owned(), b.to_owned())];
    proof! { assert(texts_of(r@) =~= seq![(a@, b@)]); }
    Some(r)
}

/// The names of the columns that the conditions of an `on` pair.
#[verus_spec(r =>
    ensures
        match r {
            Some(names) => pairs_of(on@) == Some(texts_of(names@)),
            None => pairs_of(on@) is None,
        },
    decreases *on,
)]
#[expect(clippy::ptr_arg, reason = "a proof that the walk ends reads the `Vec`")]
#[expect(
    clippy::question_mark,
    reason = "the proof has more to say where there is none"
)]
fn named_by(on: &Vec<Expr>) -> Option<Vec<(String, String)>> {
    let mut names: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    proof! {
        assert(on@.take(0) =~= Seq::<Expr>::empty());
        assert(texts_of(names@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= on@.len(),
            pairs_of(on@.take(i as int)) == Some(texts_of(names@)),
        decreases on@.len() - i,
    ))]
    while i < on.len() {
        let Some(mut more) = named_in(&on[i]) else {
            proof! {
                lemma_no_pairs(on@, i as int, on@.len());
                assert(on@.take(on@.len() as int) =~= on@);
            }
            return None;
        };
        proof! {
            lemma_pairs_next(on@, i as int);
            assert(texts_of(names@ + more@) =~= texts_of(names@) + texts_of(more@));
        }
        names.append(&mut more);
        i += 1;
    }
    proof! { assert(on@.take(on@.len() as int) =~= on@); }
    Some(names)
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
            let (Some(kind), Some(on)) = (gives_both(of), &of.on) else {
                let r = self.beside_each_other(left, right, of, at);
                proof! { lemma_no_join(*old(self), from, *self, r, *of); }
                return r;
            };
            let keys = match (keys_of(on, &left, &right, false), named_by(on)) {
                (Some(keys), Some(same)) if !keys.is_empty() && !left.open && !right.open => {
                    (keys, same)
                }
                _ => {
                    let large = self.s.take_large();
                    let r = self.beside_each_other(left, right, of, at);
                    self.s.again_large(large);
                    proof! {
                        lemma_join_open(*old(self), from, clean, done, other, now, *self, r, *of);
                    }
                    return r;
                }
            };
            proof_decl! {
                let ghost said = keys.0@;
            }
            proof_with! {
                Ghost(kind_of(*of)->0)
            }
            let r = self.both_sides(left, right, keys, kind, of.looks_up);
            proof! {
                lemma_both_joined(
                    *old(self), from, clean, done, other, now, *self, r, *of, kind_of(*of)->0, said,
                );
            }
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

    /// The rows of both sides, of tables whose columns are all known.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with
            Ghost(kind): Ghost<Kind>,
        requires
            by.0 == word_beside(kind),
            (by.1 is Some) == (kind is InnerUnique),
            by.1 matches Some(n) ==> is_one(n.formal()),
            keys.0@.len() > 0,
        ensures
            *final(self) == (Kql { work: final(self).work, ..*old(self) }),
            final(self).work >= old(self).work,
            final(self).work < MOST_WORK ==> is_both(
                *old(self), left, right, r, looks_up, kind, keys.0@, texts_of(keys.1@),
            ),
    ))]
    fn both_sides(
        &mut self,
        left: Table,
        right: Table,
        keys: (Vec<(Term, Term)>, Pairs),
        by: (JoinKind, Option<Limit<u32>>),
        looks_up: bool,
    ) -> Table {
        // Each of the right's columns is looked for among the left's.
        self.takes_looked_up(right.columns.len(), left.columns.len());
        if self.is_too_much() {
            return left;
        }
        let (pairs, same) = keys;
        let ours = left.columns.len();
        let made = beside(left.columns, right.columns, &same, looks_up);
        proof_decl! { let ghost (named, went) = (made.names@, made.gone@); }
        let copies = Copies::beside(
            &left.copies,
            &right.copies,
            &made.columns,
            ours,
            &made.names,
        );
        let plan = side_by_side(by, left.plan, right.plan, pairs, made.names, made.gone);
        // A text of the right is known to be there by its own name, which the query may not
        // say: of `… | where a1 == ""` only the new one.
        proof_decl! { let ghost c = plan.formal(); }
        let mut r = self.never_missing(Table::new(plan, made.columns, false));
        r.copies = copies;
        proof! {
            assert(is_side_by_side(
                c, kind, left.plan.formal(), right.plan.formal(), keys.0@, named, went,
            ));
            assert(is_abreast(
                *self.names, r.plan.formal(), kind, left.plan.formal(), right.plan.formal(), keys.0@,
                named, went, known(r.columns@),
            ));
        }
        r
    }

    /// One with no right side. No query that parses has one: the tree only allows for it.
    // unproved(pending #5243): a stage that is not lowered
    #[verus_verify(external_body)]
    fn with_no_other(&mut self, left: Table, at: ByteSpan) -> Table {
        eprintln!("UNCOV join with_no_other ::: {}", at.start);
        self.unlowered("join", at, left, BoxRows::Any)
    }

    /// The rows of both sides as the kind says, with the columns of each: what is not
    /// covered.
    // unproved(pending #5243): tables of which not all columns are known, an `on` of other
    // than columns of one type, a `where` in its place, and kinds that Kusto refuses
    #[verus_verify(external_body)]
    fn beside_each_other(&mut self, left: Table, right: Table, of: &Join, at: ByteSpan) -> Table {
        eprintln!("UNCOV join beside_each_other ::: {}", at.start);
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
        let one = (flavour == "innerunique").then(|| {
            if kind.is_some() {
                Limit::stated(1)
            } else {
                Limit::by(From::Default, 1)
            }
        });
        // Each of the right's columns is looked for among the left's.
        self.takes_looked_up(right.columns.len(), left.columns.len());
        if self.is_too_much() {
            return left;
        }
        // The columns of each side, those its keys name with them.
        let with_keys = |table: &Table, keys: &mut dyn Iterator<Item = &String>| {
            let mut columns = table.columns.clone();
            for key in keys {
                if !columns.iter().any(|(name, _)| name == key) {
                    columns.push((key.clone(), Type::Unknown));
                }
            }
            columns
        };
        let mine = with_keys(&left, &mut same.iter().map(|(l, _)| l));
        let ours = mine.len();
        let Beside {
            mut columns,
            mut names,
            gone,
        } = beside(
            mine,
            with_keys(&right, &mut same.iter().map(|(_, r)| r)),
            &same,
            looks_up,
        );
        // A column of two tables nobody knows the columns of, by the name it has
        // after a join.
        if left.open && right.open {
            for name in self.names.iter() {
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
        let copies = Copies::beside(&left.copies, &right.copies, &columns, ours, &names);
        let plan = side_by_side((join, one), left.plan, right.plan, pairs, names, gone);
        let mut r = self.never_missing(Table::new(plan, columns, open));
        r.copies = copies;
        r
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

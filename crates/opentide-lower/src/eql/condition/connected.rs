//! A lowered condition, and how `not`, `and` and `or` join them.

use super::Lower;
use super::planned::{Part, Planned, Settled};
#[cfg(verus_keep_ghost)]
use super::planned::{and_answer, knows, lowered, lowered_parts, or_answer};
#[cfg(verus_keep_ghost)]
use super::truth_of;
use crate::form::Predicate;
use crate::index::{any_of, negated};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, lemma_dressed, says};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_all_tells, lemma_any_tells, lemma_literal_tells, lemma_not_tells, lemma_one_of_tells,
    lemma_settle_tells, one_of, tells, true_when,
};
use crate::words::Truth;
use opentide_eql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

/// A condition, and whether it has an answer.
///
/// `null` in the query, or an optional field no index has, leaves a condition
/// with none before any event is read: `and` with one has none, `or` leaves it
/// out, `not` of one has none, and what has none selects nothing.
#[verus_verify]
pub struct Cond {
    /// Whether it holds, where it has an answer. Never unknown.
    pub(super) holds: Predicate,
    /// Whether it has one; it always does where this is `None`.
    pub(super) has: Option<Predicate>,
    /// Whether what has no answer does not hold either.
    pub(super) safe: bool,
}

#[verus_verify]
impl Cond {
    #[verus_spec(r => ensures r.holds == holds, r.has is None, r.safe)]
    pub(super) const fn sure(holds: Predicate) -> Self {
        Self {
            holds,
            has: None,
            safe: true,
        }
    }

    /// One that never has an answer.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
    )]
    pub(super) fn none() -> Self {
        let r = Self {
            holds: Predicate::literal(Truth::False),
            has: Some(Predicate::literal(Truth::False)),
            safe: true,
        };
        proof! {
            assert forall|w: World, at: Scope| #[trigger] answers(w, r, at, None) by {
                lemma_is(w, r.holds, at, false);
                lemma_is(w, r.has->0, at, false);
            }
        }
        r
    }

    /// Whether it selects an event.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, answer: Option<bool>|
                #[trigger] answers(w, self, at, answer) ==> true_when(w, r, at, answer == Some(true)),
    )]
    pub(super) fn selects(self) -> Predicate {
        proof_decl! { let ghost was = self; }
        match self.has {
            Some(has) if !self.safe => {
                proof_decl! { let ghost of = seq![self.holds, has]; }
                let r = Predicate::all(vec![self.holds, has]);
                proof! {
                    assert forall|w: World, at: Scope, answer: Option<bool>|
                        #[trigger] answers(w, was, at, answer) implies true_when(w, r, at, answer == Some(true)) by {
                        let h = held(w, was, at, answer);
                        let hold = seq![h, answer is Some];
                        lemma_is_true(w, was, at, answer);
                        assert forall|i: int| 0 <= i < of.len() implies true_when(w, #[trigger] of[i], at, hold[i]) by {
                            if i == 1 {
                                assert(true_when(w, was.has->0, at, answer is Some));
                            }
                        }
                        lemma_every_of(w, r, of, at, hold);
                        assert(every(hold) == (answer == Some(true))) by {
                            if every(hold) {
                                assert(hold[0]);
                                assert(hold[1]);
                            }
                        }
                    }
                }
                r
            }
            _ => {
                proof! {
                    assert forall|w: World, at: Scope, answer: Option<bool>|
                        #[trigger] answers(w, was, at, answer) implies true_when(w, self.holds, at, answer == Some(true)) by {}
                }
                self.holds
            }
        }
    }

    /// The same, of a condition that is still needed.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, answer: Option<bool>|
                #[trigger] answers(w, *self, at, answer) ==> true_when(w, r, at, answer == Some(true)),
    )]
    #[expect(clippy::manual_map, reason = "Verus reads a match, not a closure")]
    pub(super) fn selected(&self) -> Predicate {
        let copy = Self {
            holds: self.holds.again(),
            has: match &self.has {
                Some(has) => Some(has.again()),
                None => None,
            },
            safe: self.safe,
        };
        proof! {
            assert forall|w: World, at: Scope, answer: Option<bool>|
                #[trigger] answers(w, *self, at, answer) implies answers(w, copy, at, answer) by {
                if let Some(has) = self.has {
                    assert(true_when(w, copy.has->0, at, answer is Some));
                }
                if answer is None && !self.safe {
                    let b = choose|b: bool| true_when(w, self.holds, at, b);
                    assert(true_when(w, copy.holds, at, b));
                }
            }
        }
        copy.selects()
    }
}

/// The parts of an `and`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Seq<Option<bool>>, yes: Seq<bool>, no: Seq<bool>|
            #[trigger] lowered_parts(w, parts@, at, a, yes, no) ==> {
                &&& answers(w, r.0, at, and_answer(a, no))
                &&& knows(w, r.1, at, every(yes), one_of_them(no))
            },
)]
#[expect(clippy::too_many_lines, reason = "most of them are its proof")]
pub(super) fn all(parts: &[Part]) -> (Cond, Planned) {
    let mut holds: Vec<Predicate> = Vec::new();
    let mut yes: Vec<Predicate> = Vec::new();
    let mut no: Vec<Predicate> = Vec::new();
    let mut has: Vec<Predicate> = Vec::new();
    let (mut safe, mut decided) = (true, false);
    // The part that each of `has` is from.
    proof_decl! { let ghost mut has_of = Seq::<int>::empty(); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            holds@.len() == n, yes@.len() == n, no@.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] holds@[i]).formal() == parts@[i].cond.holds.formal(),
            forall|i: int| 0 <= i < n ==> (#[trigger] yes@[i]).formal() == parts@[i].known.holds.formal(),
            forall|i: int| 0 <= i < n ==> (#[trigger] no@[i]).formal() == parts@[i].known.fails.formal(),
            safe == forall|i: int| 0 <= i < n ==> (#[trigger] parts@[i]).cond.safe,
            decided == exists|i: int| 0 <= i < n && (#[trigger] parts@[i]).mark == Settled::Is(false),
            has_of.len() == has@.len(),
            forall|j: int| 0 <= j < has@.len() ==> 0 <= #[trigger] has_of[j] < n && parts@[has_of[j]].cond.has is Some
                && has@[j].formal() == parts@[has_of[j]].cond.has->0.formal(),
            forall|i: int| 0 <= i < n && (#[trigger] parts@[i]).cond.has is Some ==> has_of.contains(i),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        let part = &parts[n];
        proof_decl! { let ghost had = has_of; }
        safe = safe && part.cond.safe;
        if matches!(part.mark, Settled::Is(false)) {
            decided = true;
        }
        holds.push(part.cond.holds.again());
        if let Some(of) = &part.cond.has {
            has.push(of.again());
            proof! { has_of = has_of.push(n as int); }
        }
        yes.push(part.known.holds.again());
        no.push(part.known.fails.again());
        proof! {
            assert forall|i: int| 0 <= i < n + 1 && (#[trigger] parts@[i]).cond.has is Some implies has_of.contains(i) by {
                if i < n {
                    let j = choose|j: int| 0 <= j < had.len() && had[j] == i;
                    assert(has_of[j] == i);
                } else {
                    assert(has_of[has_of.len() - 1] == i);
                }
            }
        }
        n += 1;
    }
    proof_decl! { let ghost (yes_of, no_of, holds_of) = (yes@, no@, holds@); }
    let known = Planned {
        holds: Predicate::all(yes),
        fails: any_of(no),
    };
    proof! {
        assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
            #[trigger] lowered_parts(w, parts@, at, a, y, x) implies knows(w, known, at, every(y), one_of_them(x)) by {
            lemma_every_of(w, known.holds, yes_of, at, y);
            lemma_some_of(w, known.fails, no_of, at, x);
        }
    }
    let holds = Predicate::all(holds);
    // Elasticsearch asks nothing where one is false for every event.
    if decided {
        let r = Cond::sure(holds);
        proof! {
            assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                #[trigger] lowered_parts(w, parts@, at, a, y, x) implies answers(w, r, at, and_answer(a, x)) by {
                lemma_and_holds(w, parts@, holds_of, r.holds, at, a, x, y);
                let i = choose|i: int| 0 <= i < parts@.len() && (#[trigger] parts@[i]).mark == Settled::Is(false);
                assert(x[i]);
            }
        }
        return (r, known);
    }
    let has = if has.is_empty() {
        None
    } else {
        proof_decl! { let ghost all_of = has@; }
        let told = has.len();
        let mut either = vec![Predicate::all(has)];
        proof_decl! {
            let ghost each_is = either@[0];
            let ghost mut late_of = Seq::<int>::empty();
        }
        // A part that may be false when the query is planned answers for the
        // whole, also where another part has no answer.
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                told == all_of.len(),
                either@.len() == late_of.len() + 1,
                either@[0] == each_is,
                forall|j: int| 0 <= j < late_of.len() ==> 0 <= #[trigger] late_of[j] < n && parts@[late_of[j]].mark is Unsure
                    && either@[j + 1].formal() == parts@[late_of[j]].known.fails.formal(),
                forall|i: int| 0 <= i < n && (#[trigger] parts@[i]).mark is Unsure
                    && (parts@[i].cond.has is None || told > 1) ==> late_of.contains(i),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            let part = &parts[n];
            proof_decl! { let ghost had = late_of; }
            // The one part that may have no answer has one where it is false.
            if matches!(part.mark, Settled::Unsure) && (part.cond.has.is_none() || told > 1) {
                either.push(part.known.fails.again());
                proof! { late_of = late_of.push(n as int); }
            }
            proof! {
                assert forall|i: int| 0 <= i < n + 1 && (#[trigger] parts@[i]).mark is Unsure
                    && (parts@[i].cond.has is None || told > 1) implies late_of.contains(i) by {
                    if i < n {
                        let j = choose|j: int| 0 <= j < had.len() && had[j] == i;
                        assert(late_of[j] == i);
                    } else {
                        assert(late_of[late_of.len() - 1] == i);
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost either_of = either@; }
        let r = any_of(either);
        proof! {
            assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                #[trigger] lowered_parts(w, parts@, at, a, y, x) implies true_when(w, r, at, and_answer(a, x) is Some) by {
                lemma_and_has(w, parts@, at, a, x, y, all_of, has_of, late_of, either_of, r);
            }
        }
        Some(r)
    };
    let r = Cond { holds, has, safe };
    proof! {
        assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
            #[trigger] lowered_parts(w, parts@, at, a, y, x) implies answers(w, r, at, and_answer(a, x)) by {
            lemma_and_holds(w, parts@, holds_of, r.holds, at, a, x, y);
            if r.has is None {
                assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]) is Some by {
                    if parts@[i].cond.has is Some {
                        assert(has_of.contains(i));
                    }
                    assert(answers(w, parts@[i].cond, at, a[i]));
                }
            }
        }
    }
    (r, known)
}

#[verus_verify]
impl Lower<'_> {
    /// What `!=`, `not in` and `not` give: the answer turned around.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, a: Option<bool>|
                #[trigger] answers(w, of, at, a) ==> answers(w, r, at, turned_answer(a, negate)),
    )]
    pub(super) fn turned(of: Cond, negate: bool) -> Cond {
        if !negate {
            return of;
        }
        proof_decl! { let ghost was = of; }
        let r = Cond {
            holds: negated(of.holds),
            safe: of.has.is_none(),
            has: of.has,
        };
        proof! {
            assert forall|w: World, at: Scope, a: Option<bool>|
                #[trigger] answers(w, was, at, a) implies answers(w, r, at, turned_answer(a, negate)) by {
                lemma_turned(w, was, r, at, a);
            }
        }
        r
    }

    /// The parts of an `or`.
    #[verus_spec(r =>
        requires
            parts@.len() == of@.len(),
        ensures
            forall|w: World, at: Scope, a: Seq<Option<bool>>, yes: Seq<bool>, no: Seq<bool>|
                #[trigger] lowered_parts(w, parts@, at, a, yes, no) ==> {
                    &&& answers(w, r.0, at, or_answer(a, no))
                    &&& knows(w, r.1, at, one_of_them(yes), every(no))
                },
    )]
    #[expect(clippy::manual_map, reason = "Verus reads a match, not a closure")]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    pub(super) fn either(&self, parts: &[Part], of: &[Expr]) -> (Cond, Planned) {
        let mut holds: Vec<Predicate> = Vec::new();
        let mut yes: Vec<Predicate> = Vec::new();
        let mut no: Vec<Predicate> = Vec::new();
        let mut has: Vec<Predicate> = Vec::new();
        let mut late: Vec<Predicate> = Vec::new();
        // Whether an asked part says if it has an answer, one always has, and
        // every one may be left out when the query is planned.
        let (mut told, mut always, mut unsure_only) = (false, false, true);
        // How many parts are asked, and the last of them.
        let (mut asked, mut last) = (0_usize, 0);
        // The part that each of `has` and of `late` is from.
        proof_decl! {
            let ghost mut has_of = Seq::<int>::empty();
            let ghost mut late_of = Seq::<int>::empty();
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@.len() == of@.len(),
                holds@.len() == n, yes@.len() == n, no@.len() == n,
                forall|i: int| 0 <= i < n ==> picks(#[trigger] holds@[i], parts@[i]),
                forall|i: int| 0 <= i < n ==> (#[trigger] yes@[i]).formal() == parts@[i].known.holds.formal(),
                forall|i: int| 0 <= i < n ==> (#[trigger] no@[i]).formal() == parts@[i].known.fails.formal(),
                has_of.len() == has@.len(),
                forall|j: int| 0 <= j < has@.len() ==> 0 <= #[trigger] has_of[j] < n
                    && parts@[has_of[j]].mark != Settled::Is(false) && tells_of(has@[j], parts@[has_of[j]]),
                forall|i: int| 0 <= i < n && (#[trigger] parts@[i]).mark != Settled::Is(false) ==> has_of.contains(i)
                    || (always && parts@[i].cond.has is None),
                late_of.len() == late@.len(),
                forall|j: int| 0 <= j < late@.len() ==> 0 <= #[trigger] late_of[j] < n && parts@[late_of[j]].mark is Unsure
                    && late@[j].formal() == parts@[late_of[j]].known.fails.formal(),
                forall|i: int| 0 <= i < n && (#[trigger] parts@[i]).mark is Unsure ==> late_of.contains(i),
                unsure_only == forall|i: int| 0 <= i < n ==> left_out_later(#[trigger] parts@[i]),
                !told ==> forall|i: int| 0 <= i < n && (#[trigger] parts@[i]).mark != Settled::Is(false) ==> parts@[i].cond.has is None,
                always ==> exists|i: int| 0 <= i < n && answered_always(#[trigger] parts@[i]),
                asked <= n,
                asked == 1 ==> last < n && forall|i: int| 0 <= i < n && i != last ==> (#[trigger] parts@[i]).mark == Settled::Is(false),
                asked == 0 ==> forall|i: int| 0 <= i < n ==> (#[trigger] parts@[i]).mark == Settled::Is(false),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            let part = &parts[n];
            proof_decl! { let ghost (had, late_had, asked_had) = (has_of, late_of, asked); }
            let selects = part.cond.selected();
            proof_decl! { let ghost bare = selects; }
            let selected = self.placed(selects, of[n].at);
            proof! { lemma_picks(selected, bare, *part); }
            holds.push(selected);
            yes.push(part.known.holds.again());
            no.push(part.known.fails.again());
            // Elasticsearch leaves out what is false for every event.
            if !matches!(part.mark, Settled::Is(false)) {
                asked += 1;
                last = n;
                let unsure = matches!(part.mark, Settled::Unsure);
                if !unsure {
                    unsure_only = false;
                }
                let mut tell = None;
                if let Some(answered) = &part.cond.has {
                    told = true;
                    if unsure {
                        let left = negated(part.known.fails.again());
                        proof_decl! { let ghost left_is = left; }
                        let of = vec![answered.again(), left];
                        proof_decl! { let ghost given = of@; }
                        let each = Predicate::all(of);
                        proof! { lemma_tells_both(each, given, left_is, *part); }
                        tell = Some(each);
                    } else {
                        let one = answered.again();
                        proof! { lemma_tells_has(one, *part); }
                        tell = Some(one);
                    }
                } else if unsure {
                    let left = negated(part.known.fails.again());
                    proof! { lemma_tells_left(left, *part); }
                    tell = Some(left);
                } else {
                    always = true;
                    proof! { assert(answered_always(parts@[n as int])); }
                }
                if let Some(tell) = tell {
                    has.push(tell);
                    proof! { has_of = has_of.push(n as int); }
                }
                if unsure {
                    late.push(part.known.fails.again());
                    proof! { late_of = late_of.push(n as int); }
                }
            }
            proof! {
                assert forall|i: int| 0 <= i < n + 1 && (#[trigger] parts@[i]).mark != Settled::Is(false) implies has_of.contains(i)
                    || (always && parts@[i].cond.has is None) by {
                    if i < n {
                        if had.contains(i) {
                            let j = choose|j: int| 0 <= j < had.len() && had[j] == i;
                            assert(has_of[j] == i);
                        }
                    } else if parts@[i].cond.has is Some || parts@[i].mark is Unsure {
                        assert(has_of[has_of.len() - 1] == i);
                    }
                }
                assert forall|i: int| 0 <= i < n + 1 && (#[trigger] parts@[i]).mark is Unsure implies late_of.contains(i) by {
                    if i < n {
                        let j = choose|j: int| 0 <= j < late_had.len() && late_had[j] == i;
                        assert(late_of[j] == i);
                    } else {
                        assert(late_of[late_of.len() - 1] == i);
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost (yes_of, no_of, holds_of) = (yes@, no@, holds@); }
        let known = Planned {
            holds: any_of(yes),
            fails: Predicate::all(no),
        };
        proof! {
            assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                #[trigger] lowered_parts(w, parts@, at, a, y, x) implies knows(w, known, at, one_of_them(y), every(x)) by {
                lemma_some_of(w, known.holds, yes_of, at, y);
                lemma_every_of(w, known.fails, no_of, at, x);
            }
        }
        let holds = Predicate::some_of(holds);
        proof_decl! { let ghost holds_is = holds; }
        let has = if asked == 1 {
            // The others are false: there is an answer where this one has one.
            let has = match &parts[last].cond.has {
                Some(has) => Some(has.again()),
                None => None,
            };
            proof! {
                assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                    #[trigger] lowered_parts(w, parts@, at, a, y, x) implies match has {
                        Some(has) => true_when(w, has, at, or_answer(a, x) is Some),
                        None => or_answer(a, x) is Some,
                    } by {
                    lemma_or_alone(w, parts@, at, a, y, x, last as int);
                    assert(lowered(w, parts@[last as int], at, a[last as int], y[last as int], x[last as int]));
                    if let Some(of) = parts@[last as int].cond.has {
                        assert(true_when(w, of, at, a[last as int] is Some));
                    }
                }
            }
            has
        } else if told && !always {
            proof_decl! { let ghost (told_of, late_all) = (has@, late@); }
            if unsure_only {
                let each = Predicate::all(late);
                proof_decl! { let ghost each_is = each; }
                has.push(each);
            }
            proof_decl! { let ghost either_of = has@; }
            let r = any_of(has);
            proof! {
                assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                    #[trigger] lowered_parts(w, parts@, at, a, y, x) implies true_when(w, r, at, or_answer(a, x) is Some) by {
                    lemma_or_has(w, parts@, at, a, y, x, told_of, has_of, late_all, late_of, either_of, unsure_only, r);
                }
            }
            Some(r)
        } else {
            proof! {
                assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                    #[trigger] lowered_parts(w, parts@, at, a, y, x) implies or_answer(a, x) is Some by {
                    lemma_or_answered(w, parts@, at, a, y, x, told, always);
                }
            }
            None
        };
        let r = Cond {
            holds,
            has,
            safe: true,
        };
        proof! {
            assert forall|w: World, at: Scope, a: Seq<Option<bool>>, y: Seq<bool>, x: Seq<bool>|
                #[trigger] lowered_parts(w, parts@, at, a, y, x) implies answers(w, r, at, or_answer(a, x)) by {
                lemma_or_holds(w, parts@, holds_of, holds_is, at, a, y, x);
            }
        }
        (r, known)
    }
}

verus! {

// Predicates -----------------------------------------------------------------
pub(super) proof fn lemma_is(w: World, p: Predicate, at: Scope, holds: bool)
    requires
        forall|r: means::Predicate| #[trigger]
            says(p.formal(), r) ==> r == means::Predicate::Lit(truth_of(holds)),
    ensures
        true_when(w, p, at, holds),
{
    assert forall|r: means::Predicate| #[trigger] says(p.formal(), r) implies tells(
        w,
        r,
        at,
        holds,
    ) by {
        lemma_literal_tells(w, truth_of(holds), at);
    }
}

pub(super) proof fn lemma_negated(w: World, r: Predicate, of: Predicate, at: Scope, holds: bool)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(s)
                && *s matches means::Predicate::Settle(q) && says(of.formal(), *q)),
        true_when(w, of, at, holds),
    ensures
        true_when(w, r, at, !holds),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        !holds,
    ) by {
        let inner = *(*p->Not_0)->Settle_0;
        lemma_not_tells(w, inner, at, holds);
    }
}

pub(super) proof fn lemma_settled(w: World, r: Predicate, of: Predicate, at: Scope, holds: bool)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
        true_when(w, of, at, holds),
    ensures
        true_when(w, r, at, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_settle_tells(w, *p->Settle_0, at, holds);
    }
}

proof fn lemma_dressed_true(w: World, r: Predicate, of: Predicate, at: Scope, holds: bool)
    requires
        dressed(r.formal(), of.formal()),
        true_when(w, of, at, holds),
    ensures
        true_when(w, r, at, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_dressed(r.formal(), of.formal(), p);
    }
}

pub(super) open(super) spec fn every(of: Seq<bool>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i]
}

pub(super) open(super) spec fn one_of_them(of: Seq<bool>) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] of[i]
}

/// `all` of these holds where each does.
pub(super) proof fn lemma_every_of(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, every(hold)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        every(hold),
    ) by {
        let ps = p->All_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(true_when(w, of[i], at, hold[i]));
            assert(says(of[i].formal(), ps[i]));
        }
        lemma_all_tells(w, ps, at, hold);
    }
}

/// The same of `any_of`, where one does.
pub(super) proof fn lemma_some_of(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, of),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, one_of_them(hold)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        one_of_them(hold),
    ) by {
        lemma_one_of_tells(w, p, of, at, hold);
    }
}

pub(super) proof fn lemma_three(first: Seq<bool>, second: Seq<bool>, last: bool)
    ensures
        every(first + second + seq![last]) == (every(first) && every(second) && last),
{
    let all = first + second + seq![last];
    if every(all) {
        assert forall|i: int| 0 <= i < first.len() implies #[trigger] first[i] by {
            assert(all[i]);
        }
        assert forall|i: int| 0 <= i < second.len() implies #[trigger] second[i] by {
            assert(all[first.len() + i]);
        }
        assert(all[first.len() + second.len() as int]);
    }
    if every(first) && every(second) && last {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] by {
            if i < first.len() {
                assert(first[i]);
            } else if i < first.len() + second.len() {
                assert(second[i - first.len()]);
            }
        }
    }
}

// Conditions -----------------------------------------------------------------
/// Whether a lowered condition says what the meaning answers.
pub(in crate::eql) open(super) spec fn answers(
    w: World,
    r: Cond,
    at: Scope,
    answer: Option<bool>,
) -> bool {
    &&& match r.has {
        None => answer is Some,
        Some(has) => true_when(w, has, at, answer is Some),
    }
    &&& match answer {
        Some(b) => true_when(w, r.holds, at, b),
        None => if r.safe {
            true_when(w, r.holds, at, false)
        } else {
            exists|b: bool| true_when(w, r.holds, at, b)
        },
    }
}

/// What a condition that has this answer holds.
pub(super) open(super) spec fn held(w: World, cond: Cond, at: Scope, answer: Option<bool>) -> bool {
    match answer {
        Some(b) => b,
        None => !cond.safe && choose|b: bool| true_when(w, cond.holds, at, b),
    }
}

pub(super) proof fn lemma_is_true(w: World, cond: Cond, at: Scope, answer: Option<bool>)
    requires
        answers(w, cond, at, answer),
    ensures
        true_when(w, cond.holds, at, held(w, cond, at, answer)),
{
}

pub(super) proof fn lemma_placed(w: World, of: Cond, r: Cond, at: Scope, answer: Option<bool>)
    requires
        answers(w, of, at, answer),
        dressed(r.holds.formal(), of.holds.formal()),
        r.has == of.has,
        r.safe == of.safe,
    ensures
        answers(w, r, at, answer),
{
    let h = held(w, of, at, answer);
    lemma_is_true(w, of, at, answer);
    lemma_dressed_true(w, r.holds, of.holds, at, h);
    if answer is None && of.safe {
        lemma_dressed_true(w, r.holds, of.holds, at, false);
    }
}

/// The answer turned around, where `negate` says so.
pub(super) open(super) spec fn turned_answer(answer: Option<bool>, negate: bool) -> Option<bool> {
    match answer {
        Some(b) => Some(b != negate),
        None => None,
    }
}

proof fn lemma_turned(w: World, of: Cond, r: Cond, at: Scope, answer: Option<bool>)
    requires
        answers(w, of, at, answer),
        forall|p: means::Predicate| #[trigger]
            says(r.holds.formal(), p) ==> (p matches means::Predicate::Not(s)
                && *s matches means::Predicate::Settle(q) && says(of.holds.formal(), *q)),
        r.has == of.has,
        r.safe == (of.has is None),
    ensures
        answers(w, r, at, turned_answer(answer, true)),
{
    let h = held(w, of, at, answer);
    lemma_is_true(w, of, at, answer);
    lemma_negated(w, r.holds, of.holds, at, h);
    if answer is None && of.safe {
        lemma_negated(w, r.holds, of.holds, at, false);
    }
}

proof fn lemma_and_holds(
    w: World,
    parts: Seq<Part>,
    holds_of: Seq<Predicate>,
    holds: Predicate,
    at: Scope,
    a: Seq<Option<bool>>,
    no: Seq<bool>,
    yes: Seq<bool>,
)
    requires
        lowered_parts(w, parts, at, a, yes, no),
        holds_of.len() == parts.len(),
        forall|i: int|
            0 <= i < parts.len() ==> (#[trigger] holds_of[i]).formal()
                == parts[i].cond.holds.formal(),
        forall|p: means::Predicate| #[trigger]
            says(holds.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                holds_of,
                ps,
            )),
    ensures
        match and_answer(a, no) {
            Some(b) => true_when(w, holds, at, b),
            None => ((forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).cond.safe)
                ==> true_when(w, holds, at, false)) && exists|b: bool| true_when(w, holds, at, b),
        },
{
    let h = Seq::new(parts.len(), |i: int| held(w, parts[i].cond, at, a[i]));
    assert forall|i: int| 0 <= i < holds_of.len() implies true_when(
        w,
        #[trigger] holds_of[i],
        at,
        h[i],
    ) by {
        assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
        lemma_is_true(w, parts[i].cond, at, a[i]);
    }
    lemma_every_of(w, holds, holds_of, at, h);
    if one_of_them(no) {
        let i = choose|i: int| 0 <= i < no.len() && #[trigger] no[i];
        assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
        assert(!h[i]);
    } else if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None;
        if forall|k: int| 0 <= k < parts.len() ==> (#[trigger] parts[k]).cond.safe {
            assert(parts[i].cond.safe);
            assert(!h[i]);
        }
    } else {
        let all = forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == Some(true);
        assert(every(h) == all) by {
            if every(h) {
                assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == Some(true) by {
                    assert(h[i]);
                    assert(a[i] is Some);
                }
            }
            if all {
                assert forall|i: int| 0 <= i < h.len() implies #[trigger] h[i] by {
                    assert(a[i] == Some(true));
                }
            }
        }
    }
}

proof fn lemma_and_has(
    w: World,
    parts: Seq<Part>,
    at: Scope,
    a: Seq<Option<bool>>,
    no: Seq<bool>,
    yes: Seq<bool>,
    all_of: Seq<Predicate>,
    has_of: Seq<int>,
    late_of: Seq<int>,
    either_of: Seq<Predicate>,
    r: Predicate,
)
    requires
        lowered_parts(w, parts, at, a, yes, no),
        has_of.len() == all_of.len(),
        forall|j: int|
            0 <= j < all_of.len() ==> 0 <= #[trigger] has_of[j] < parts.len()
                && parts[has_of[j]].cond.has is Some && all_of[j].formal()
                == parts[has_of[j]].cond.has->0.formal(),
        forall|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).cond.has is Some ==> has_of.contains(i),
        either_of.len() == late_of.len() + 1,
        forall|j: int|
            0 <= j < late_of.len() ==> 0 <= #[trigger] late_of[j] < parts.len()
                && parts[late_of[j]].mark is Unsure && either_of[j + 1].formal()
                == parts[late_of[j]].known.fails.formal(),
        forall|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).mark is Unsure && (
            parts[i].cond.has is None || all_of.len() > 1) ==> late_of.contains(i),
        forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).mark != Settled::Is(false),
        forall|p: means::Predicate| #[trigger]
            says(either_of[0].formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                all_of,
                ps,
            )),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, either_of),
    ensures
        true_when(w, r, at, and_answer(a, no) is Some),
{
    let answered = Seq::new(all_of.len(), |j: int| a[has_of[j]] is Some);
    assert forall|j: int| 0 <= j < all_of.len() implies true_when(
        w,
        #[trigger] all_of[j],
        at,
        answered[j],
    ) by {
        let i = has_of[j];
        assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
    }
    lemma_every_of(w, either_of[0], all_of, at, answered);
    let values = Seq::new(
        either_of.len(),
        |k: int|
            if k == 0 {
                every(answered)
            } else {
                no[late_of[k - 1]]
            },
    );
    assert forall|k: int| 0 <= k < either_of.len() implies true_when(
        w,
        #[trigger] either_of[k],
        at,
        values[k],
    ) by {
        if k > 0 {
            let i = late_of[k - 1];
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
        }
    }
    lemma_some_of(w, r, either_of, at, values);
    let each = forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Some;
    assert(every(answered) == each) by {
        if every(answered) {
            assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]) is Some by {
                assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
                if parts[i].cond.has is Some {
                    assert(has_of.contains(i));
                    let j = choose|j: int| 0 <= j < has_of.len() && has_of[j] == i;
                    assert(answered[j]);
                }
            }
        }
        if each {
            assert forall|j: int| 0 <= j < answered.len() implies #[trigger] answered[j] by {
                assert(a[has_of[j]] is Some);
            }
        }
    }
    assert(one_of_them(values) == (each || one_of_them(no))) by {
        if one_of_them(values) {
            let k = choose|k: int| 0 <= k < values.len() && #[trigger] values[k];
            if k > 0 {
                assert(no[late_of[k - 1]]);
            }
        }
        if each {
            assert(values[0]);
        }
        if one_of_them(no) {
            let i = choose|i: int| 0 <= i < no.len() && #[trigger] no[i];
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
            assert(parts[i].mark is Unsure);
            if parts[i].cond.has is None || all_of.len() > 1 {
                assert(late_of.contains(i));
                let j = choose|j: int| 0 <= j < late_of.len() && late_of[j] == i;
                assert(values[j + 1]);
            } else {
                // It is the one part that may have no answer, and it has one.
                assert(has_of.contains(i));
                assert(has_of[0] == i);
                assert forall|k: int| 0 <= k < a.len() implies (#[trigger] a[k]) is Some by {
                    assert(lowered(w, parts[k], at, a[k], yes[k], no[k]));
                    if k != i && parts[k].cond.has is Some {
                        assert(has_of.contains(k));
                    }
                }
                assert(values[0]);
            }
        }
    }
    assert((and_answer(a, no) is Some) == (each || one_of_them(no)));
}

// The parts of an `or` -------------------------------------------------------
/// Whether this holds where a part selects an event.
pub(super) open(super) spec fn picks(p: Predicate, part: Part) -> bool {
    forall|w: World, at: Scope, a: Option<bool>, yes: bool, no: bool| #[trigger]
        lowered(w, part, at, a, yes, no) ==> true_when(w, p, at, a == Some(true))
}

/// Whether this holds where a part has an answer and is not planned false.
pub(super) open(super) spec fn tells_of(p: Predicate, part: Part) -> bool {
    forall|w: World, at: Scope, a: Option<bool>, yes: bool, no: bool| #[trigger]
        lowered(w, part, at, a, yes, no) ==> true_when(w, p, at, a is Some && !no)
}

/// Whether a part may be left out when the query is planned.
pub(super) open(super) spec fn left_out_later(part: Part) -> bool {
    part.mark == Settled::Is(false) || part.mark is Unsure
}

pub(super) open(super) spec fn answered_always(part: Part) -> bool {
    part.cond.has is None && !left_out_later(part)
}

proof fn lemma_picks(r: Predicate, of: Predicate, part: Part)
    requires
        dressed(r.formal(), of.formal()),
        forall|w: World, at: Scope, a: Option<bool>| #[trigger]
            answers(w, part.cond, at, a) ==> true_when(w, of, at, a == Some(true)),
    ensures
        picks(r, part),
{
    assert forall|w: World, at: Scope, a: Option<bool>, yes: bool, no: bool| #[trigger]
        lowered(w, part, at, a, yes, no) implies true_when(w, r, at, a == Some(true)) by {
        assert(answers(w, part.cond, at, a));
        lemma_dressed_true(w, r, of, at, a == Some(true));
    }
}

proof fn lemma_tells_both(r: Predicate, of: Seq<Predicate>, left: Predicate, part: Part)
    requires
        part.cond.has is Some,
        of.len() == 2,
        of[0].formal() == part.cond.has->0.formal(),
        of[1] == left,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
        forall|p: means::Predicate| #[trigger]
            says(left.formal(), p) ==> (p matches means::Predicate::Not(s)
                && *s matches means::Predicate::Settle(q) && says(part.known.fails.formal(), *q)),
    ensures
        tells_of(r, part),
{
    assert forall|w: World, at: Scope, a: Option<bool>, yes: bool, no: bool| #[trigger]
        lowered(w, part, at, a, yes, no) implies true_when(w, r, at, a is Some && !no) by {
        lemma_negated(w, left, part.known.fails, at, no);
        let hold = seq![a is Some, !no];
        assert forall|i: int| 0 <= i < of.len() implies true_when(
            w,
            #[trigger] of[i],
            at,
            hold[i],
        ) by {
            if i == 0 {
                assert(true_when(w, part.cond.has->0, at, a is Some));
            }
        }
        lemma_every_of(w, r, of, at, hold);
        assert(every(hold) == (a is Some && !no)) by {
            if every(hold) {
                assert(hold[0]);
                assert(hold[1]);
            }
        }
    }
}

proof fn lemma_tells_has(r: Predicate, part: Part)
    requires
        part.cond.has is Some,
        r.formal() == part.cond.has->0.formal(),
        !left_out_later(part),
    ensures
        tells_of(r, part),
{
    assert forall|w: World, at: Scope, a: Option<bool>, yes: bool, no: bool| #[trigger]
        lowered(w, part, at, a, yes, no) implies true_when(w, r, at, a is Some && !no) by {
        assert(true_when(w, part.cond.has->0, at, a is Some));
    }
}

proof fn lemma_tells_left(r: Predicate, part: Part)
    requires
        part.cond.has is None,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(s)
                && *s matches means::Predicate::Settle(q) && says(part.known.fails.formal(), *q)),
    ensures
        tells_of(r, part),
{
    assert forall|w: World, at: Scope, a: Option<bool>, yes: bool, no: bool| #[trigger]
        lowered(w, part, at, a, yes, no) implies true_when(w, r, at, a is Some && !no) by {
        lemma_negated(w, r, part.known.fails, at, no);
        assert(answers(w, part.cond, at, a));
    }
}

proof fn lemma_or_has(
    w: World,
    parts: Seq<Part>,
    at: Scope,
    a: Seq<Option<bool>>,
    yes: Seq<bool>,
    no: Seq<bool>,
    told_of: Seq<Predicate>,
    has_of: Seq<int>,
    late_all: Seq<Predicate>,
    late_of: Seq<int>,
    either_of: Seq<Predicate>,
    unsure_only: bool,
    r: Predicate,
)
    requires
        lowered_parts(w, parts, at, a, yes, no),
        has_of.len() == told_of.len(),
        forall|j: int|
            0 <= j < told_of.len() ==> 0 <= #[trigger] has_of[j] < parts.len()
                && parts[has_of[j]].mark != Settled::Is(false) && tells_of(
                told_of[j],
                parts[has_of[j]],
            ),
        forall|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).mark != Settled::Is(false)
                ==> has_of.contains(i),
        late_of.len() == late_all.len(),
        forall|j: int|
            0 <= j < late_all.len() ==> 0 <= #[trigger] late_of[j] < parts.len()
                && parts[late_of[j]].mark is Unsure && late_all[j].formal()
                == parts[late_of[j]].known.fails.formal(),
        forall|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).mark is Unsure ==> late_of.contains(i),
        unsure_only == forall|i: int| 0 <= i < parts.len() ==> left_out_later(#[trigger] parts[i]),
        either_of.len() == told_of.len() + if unsure_only {
            1int
        } else {
            0int
        },
        forall|j: int| 0 <= j < told_of.len() ==> either_of[j] == #[trigger] told_of[j],
        unsure_only ==> forall|p: means::Predicate| #[trigger]
            says(either_of[told_of.len() as int].formal(), p) ==> (p matches means::Predicate::All(
                ps,
            ) && each_says(late_all, ps)),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, either_of),
    ensures
        true_when(w, r, at, or_answer(a, no) is Some),
{
    let late = Seq::new(late_all.len(), |j: int| no[late_of[j]]);
    assert forall|j: int| 0 <= j < late_all.len() implies true_when(
        w,
        #[trigger] late_all[j],
        at,
        late[j],
    ) by {
        let i = late_of[j];
        assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
    }
    let values = Seq::new(
        either_of.len(),
        |k: int|
            if k < told_of.len() {
                a[has_of[k]] is Some && !no[has_of[k]]
            } else {
                every(late)
            },
    );
    assert forall|k: int| 0 <= k < either_of.len() implies true_when(
        w,
        #[trigger] either_of[k],
        at,
        values[k],
    ) by {
        if k < told_of.len() {
            let i = has_of[k];
            assert(either_of[k] == told_of[k]);
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
        } else {
            lemma_every_of(w, either_of[k], late_all, at, late);
        }
    }
    lemma_some_of(w, r, either_of, at, values);
    let kept = exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Some && !no[i];
    let each = forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Some;
    assert((or_answer(a, no) is Some) == (kept || each)) by {
        if exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true);
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
            assert(a[i] is Some && !no[i]);
        }
    }
    assert(one_of_them(values) == (kept || each)) by {
        if one_of_them(values) {
            let k = choose|k: int| 0 <= k < values.len() && #[trigger] values[k];
            if k < told_of.len() {
                assert(a[has_of[k]] is Some);
            } else {
                assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]) is Some by {
                    assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
                    if parts[i].mark != Settled::Is(false) {
                        assert(left_out_later(parts[i]));
                        assert(late_of.contains(i));
                        let j = choose|j: int| 0 <= j < late_of.len() && late_of[j] == i;
                        assert(late[j]);
                    }
                }
            }
        }
        if kept {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Some && !no[i];
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
            assert(has_of.contains(i));
            let j = choose|j: int| 0 <= j < has_of.len() && has_of[j] == i;
            assert(values[j]);
        } else if each {
            assert forall|i: int| 0 <= i < parts.len() implies left_out_later(
                #[trigger] parts[i],
            ) by {
                assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
                assert(a[i] is Some);
            }
            assert forall|j: int| 0 <= j < late.len() implies #[trigger] late[j] by {
                let i = late_of[j];
                assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
                assert(a[i] is Some);
            }
            assert(values[told_of.len() as int]);
        }
    }
}

/// Where one part alone is asked, an `or` has an answer where it does.
proof fn lemma_or_alone(
    w: World,
    parts: Seq<Part>,
    at: Scope,
    a: Seq<Option<bool>>,
    yes: Seq<bool>,
    no: Seq<bool>,
    one: int,
)
    requires
        lowered_parts(w, parts, at, a, yes, no),
        0 <= one < parts.len(),
        forall|i: int|
            0 <= i < parts.len() && i != one ==> (#[trigger] parts[i]).mark == Settled::Is(false),
    ensures
        (or_answer(a, no) is Some) == (a[one] is Some),
{
    assert forall|i: int| 0 <= i < a.len() && i != one implies (#[trigger] a[i]) == Some(false)
        && no[i] by {
        assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
    }
    assert(lowered(w, parts[one], at, a[one], yes[one], no[one]));
    if a[one] is None {
        assert(a[one] != Some(true));
    }
}

proof fn lemma_or_answered(
    w: World,
    parts: Seq<Part>,
    at: Scope,
    a: Seq<Option<bool>>,
    yes: Seq<bool>,
    no: Seq<bool>,
    told: bool,
    always: bool,
)
    requires
        lowered_parts(w, parts, at, a, yes, no),
        !told ==> forall|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).mark != Settled::Is(false)
                ==> parts[i].cond.has is None,
        always ==> exists|i: int| 0 <= i < parts.len() && answered_always(#[trigger] parts[i]),
        !told || always,
    ensures
        or_answer(a, no) is Some,
{
    if always {
        let i = choose|i: int| 0 <= i < parts.len() && answered_always(#[trigger] parts[i]);
        assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
        assert(a[i] is Some && !no[i]);
    } else {
        assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]) is Some by {
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
        }
    }
}

proof fn lemma_or_holds(
    w: World,
    parts: Seq<Part>,
    holds_of: Seq<Predicate>,
    holds: Predicate,
    at: Scope,
    a: Seq<Option<bool>>,
    yes: Seq<bool>,
    no: Seq<bool>,
)
    requires
        lowered_parts(w, parts, at, a, yes, no),
        holds_of.len() == parts.len(),
        forall|i: int| 0 <= i < parts.len() ==> picks(#[trigger] holds_of[i], parts[i]),
        forall|p: means::Predicate| #[trigger]
            says(holds.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                holds_of,
                ps,
            )),
    ensures
        true_when(w, holds, at, exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true)),
{
    let h = Seq::new(a.len(), |i: int| a[i] == Some(true));
    let some = exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true);
    assert(some == one_of_them(h)) by {
        if some {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true);
            assert(h[i]);
        }
        if one_of_them(h) {
            let i = choose|i: int| 0 <= i < h.len() && #[trigger] h[i];
            assert(a[i] == Some(true));
        }
    }
    assert forall|p: means::Predicate| #[trigger] says(holds.formal(), p) implies tells(
        w,
        p,
        at,
        some,
    ) by {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, h[i]) by {
            assert(picks(holds_of[i], parts[i]));
            assert(lowered(w, parts[i], at, a[i], yes[i], no[i]));
            assert(says(holds_of[i].formal(), ps[i]));
        }
        lemma_any_tells(w, ps, at, h);
    }
}

} // verus!

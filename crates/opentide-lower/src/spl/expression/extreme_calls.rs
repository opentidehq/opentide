//! The calls of `min` and `max`: every value of every argument, a number before a text. A
//! field's text is a number where it reads as one, and a text that a function makes never is.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
use super::choose::{are_nulls_empty, are_whole, fixed};
#[cfg(verus_keep_ghost)]
use super::chosen_said::{told_vals, types_in};
#[cfg(verus_keep_ghost)]
use super::extremes::two_lists;
use super::extremes::{best_of, one_list};
#[cfg(verus_keep_ghost)]
use super::extremes_said::{
    are_held, by_row, counted, is_extreme, lemma_all_ranks, lemma_all_values, lemma_extreme,
    lemma_extreme_said, lemma_side_counted, lemma_side_itself, lemma_side_text, lemma_side_values,
    picks_one,
};
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, may_be_text, side};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, as_tested, cut_free, lemma_cut_free_chain, made_said, told_val, value_said,
};
use super::{Types, Val};
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_mapped_worth, over_each};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::{candidates, extreme_of as meant_extreme};
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table, whole};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, first_there, work};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed};
use vstd::prelude::*;

/// Whether it is `max`, else `min`.
#[verus_spec(r =>
    ensures
        r matches Some(greatest) ==> name@ == (if greatest { "max"@ } else { "min"@ }) && n >= 1,
        r is None ==> !((name@ == "min"@ || name@ == "max"@) && n >= 1),
)]
pub(super) fn extreme_of(name: &str, n: usize) -> Option<bool> {
    if n == 0 {
        None
    } else if name == "max" {
        Some(true)
    } else if name == "min" {
        Some(false)
    } else {
        None
    }
}

/// What each value of a field or of a number counts as: the number that it reads as, else its
/// text.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v)
            ==> worth(w, r, at, over_each(v, |v: Value| counted(v))),
)]
fn each_counted(of: Term) -> Term {
    let element = Term::element("it");
    proof_decl! { let ghost each = element; }
    let once = whole(1);
    proof_decl! { let ghost one = once; }
    let other = element.again();
    proof_decl! { let ghost twin = other; }
    let read = work(Work::Multiply, other, once);
    proof_decl! { let ghost number = read; }
    let text = as_a(element, crate::words::Kind::Str, None);
    proof_decl! { let ghost shown = text; }
    let make = first_there(read, text);
    proof_decl! { let ghost made = make; }
    let r = mapped(of, "it", make);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v)
            implies worth(w, r, at, over_each(v, |v: Value| counted(v))) by {
            let f = |v: Value| counted(v);
            assert forall|i: int| 0 <= i < listed(v).len() implies worth(
                w, made, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                let x = listed(v)[i];
                let here = at.element(0, "it"@, x);
                assert(here.elements["it"@] == x);
                assert forall|t: means::Term| #[trigger] says_term(each.formal(), t) implies gives(w, t, here, x) by {
                    lemma_plain_gives(w, t, here, x);
                }
                assert(worth(w, each, here, x));
                assert forall|t: means::Term| #[trigger] says_term(twin.formal(), t) implies gives(w, t, here, x) by {
                    lemma_plain_gives(w, t, here, x);
                }
                assert(worth(w, twin, here, x));
                assert(two_worth(w, twin, one, here, x, Value::Int(1)));
                assert(worth(w, number, here, Work::Multiply.gives(x, Value::Int(1))));
                assert(worth(w, shown, here, as_kind(x, crate::words::Kind::Str, None)));
                assert(two_worth(w, number, shown, here, arithmetic(Operation::Multiply, x, Value::Int(1)), as_kind(x, crate::words::Kind::Str, None)));
            }
            lemma_mapped_worth(w, r, of, "it"@, made, at, v, f);
        }
    }
    r
}

/// What the values of an argument count as.
#[verus_spec(r =>
    ensures
        !by_row(*x) ==> forall|w: World, at: Scope, a: Seq<Meant>, i: int| #![trigger told_val(*x, w, at, a[i]), are_held(a)]
            0 <= i < a.len() && told_val(*x, w, at, a[i]) && are_held(a) ==> worth(w, r, at, ranks_of(*x, a[i])),
)]
fn rank_term(x: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost given = own; }
    let r = if !is_its_rank(x) {
        each_counted(own)
    } else if x.textual() && !matches!(x.kind, Kind::Str) {
        as_a(own, crate::words::Kind::Str, None)
    } else {
        own
    };
    proof! {
        assert forall|w: World, at: Scope, a: Seq<Meant>, i: int| #![trigger told_val(*x, w, at, a[i]), are_held(a)]
            0 <= i < a.len() && told_val(*x, w, at, a[i]) && are_held(a) implies worth(w, r, at, ranks_of(*x, a[i])) by {
            lemma_side(*x, w, at, a[i]);
            assert(worth(w, x.term, at, a[i].v));
            assert(worth(w, given, at, side(a[i])));
        }
    }
    r
}

verus! {

/// Whether a value counts as it is, or as its text: one number that is computed, or one text
/// that is made, which may be one of a list of numbers.
spec fn itself(x: Val) -> bool {
    !x.list && !x.types.field && !(may_be_text(x) && super::sides::may_be_number(x))
}

/// What the term of an argument's ranks is worth.
spec fn ranks_of(x: Val, a: Meant) -> Value {
    if itself(x) && may_be_text(x) && !(x.kind is Str) {
        as_kind(side(a), crate::words::Kind::Str, None)
    } else if itself(x) {
        side(a)
    } else {
        over_each(side(a), |v: Value| counted(v))
    }
}

} // verus!

#[verus_spec(r => ensures r == itself(*x))]
fn is_its_rank(x: &Val) -> bool {
    !(x.list || x.types.field || x.textual() && x.numeric())
}

/// Whether only a row says how some value of these is read.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && by_row(#[trigger] of@[i]),
)]
fn any_by_row(of: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> !by_row(#[trigger] of@[j]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let x = &of[i];
        if x.textual() && (x.types.field || x.numeric() || x.list) {
            proof! { assert(by_row(of@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some of these may have several values.
#[verus_spec(r =>
    ensures
        forall|i: int| #![trigger of@[i]] 0 <= i < of@.len() && of@[i].list ==> r,
)]
fn any_list(of: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| #![trigger of@[j]] 0 <= j < i ==> !of@[j].list,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].list {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// The terms of the values and of what they count as, of the first `n` arguments.
spec fn are_terms(vals: Seq<Val>, values: Seq<Term>, ranks: Seq<Term>, n: int) -> bool {
    &&& values.len() == n && ranks.len() == n && n <= vals.len()
    &&& forall|w: World, at: Scope, a: Seq<Meant>, i: int|
        #![trigger told_vals(vals, w, at, a), values[i]]
        #![trigger told_vals(vals, w, at, a), ranks[i]]
        told_vals(vals, w, at, a) && 0 <= i < n ==> {
            &&& worth(w, values[i], at, side(a[i]))
            &&& are_held(a) && !by_row(vals[i]) ==> worth(w, ranks[i], at, ranks_of(vals[i], a[i]))
        }
}

/// What the two lists are worth.
#[verifier::spinoff_prover]
proof fn lemma_two_lists(
    vals: Seq<Val>,
    values: Seq<Term>,
    ranks: Seq<Term>,
    w: World,
    at: Scope,
    a: Seq<Meant>,
    greatest: bool,
)
    requires
        are_terms(vals, values, ranks, vals.len() as int),
        told_vals(vals, w, at, a),
        are_held(a),
        forall|i: int| 0 <= i < vals.len() ==> !by_row(#[trigger] vals[i]),
    ensures
        ({
            let sides = a.map_values(|m: Meant| side(m));
            let counts_as = Seq::new(a.len(), |i: int| ranks_of(vals[i], a[i]));
            let (of, by) = (
                super::extremes::joined_up(sides),
                super::extremes::joined_up(counts_as),
            );
            &&& all_worth(w, values, at, sides)
            &&& all_worth(w, ranks, at, counts_as)
            &&& of.len() == by.len()
            &&& opentide_semantics::text::fits(of.len() as int)
            &&& forall|i: int| 0 <= i < by.len() ==> super::extremes::counts(#[trigger] by[i])
            &&& super::extremes::picked_of(of, by, greatest) == meant_extreme(
                candidates(a),
                greatest,
            ).v
        }),
{
    hide(ranks_of);
    hide(by_row);
    hide(candidates);
    hide(meant_extreme);
    let sides = a.map_values(|m: Meant| side(m));
    let counts_as = Seq::new(a.len(), |i: int| ranks_of(vals[i], a[i]));
    assert forall|i: int| 0 <= i < values.len() implies worth(
        w,
        #[trigger] values[i],
        at,
        sides[i],
    ) by {}
    assert forall|i: int| 0 <= i < ranks.len() implies worth(
        w,
        #[trigger] ranks[i],
        at,
        counts_as[i],
    ) by {
        assert(!by_row(vals[i]));
    }
    assert forall|i: int| 0 <= i < a.len() implies present(listed(#[trigger] sides[i]))
        == super::extremes_said::these_of(a[i]).map_values(
        |m: Meant| crate::spl::meaning::plain(m.v),
    ) by {
        assert(told_val(vals[i], w, at, a[i]));
        lemma_side_values(vals[i], w, at, a[i]);
    }
    assert forall|i: int| 0 <= i < a.len() implies super::extremes_said::alike(
        present(listed(#[trigger] counts_as[i])),
        super::extremes_said::these_of(a[i]),
    ) by {
        assert(told_val(vals[i], w, at, a[i]));
        assert(!by_row(vals[i]));
        reveal(ranks_of);
        reveal(by_row);
        if itself(vals[i]) {
            if may_be_text(vals[i]) && !(vals[i].kind is Str) {
                lemma_side_text(vals[i], w, at, a[i]);
            } else {
                lemma_side_itself(vals[i], w, at, a[i]);
            }
        } else {
            lemma_side_counted(vals[i], w, at, a[i], a, i);
        }
    }
    lemma_all_values(a, sides);
    lemma_all_ranks(a, counts_as);
    lemma_extreme(
        a,
        super::extremes::joined_up(sides),
        super::extremes::joined_up(counts_as),
        greatest,
    );
}

} // verus!

/// The best of the values of some arguments.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        (forall|i: int| 0 <= i < vals@.len() ==> !by_row(#[trigger] vals@[i])) ==> forall|w: World, at: Scope, a: Seq<Meant>| #[trigger]
            told_vals(vals@, w, at, a) && are_held(a) ==> worth(w, r, at, meant_extreme(candidates(a), greatest).v),
)]
fn best_term(vals: &[Val], greatest: bool) -> Term {
    let mut values: Vec<Term> = Vec::new();
    let mut ranks: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= vals@.len(),
            are_terms(vals@, values@, ranks@, i as int),
        decreases vals@.len() - i,
    ))]
    while i < vals.len() {
        proof_decl! { let ghost (had, counted_) = (values@, ranks@); }
        let x = &vals[i];
        let own = x.plain();
        let rank = rank_term(x);
        values.push(own);
        ranks.push(rank);
        proof! {
            assert forall|w: World, at: Scope, a: Seq<Meant>, j: int|
                #![trigger told_vals(vals@, w, at, a), values@[j]]
                #![trigger told_vals(vals@, w, at, a), ranks@[j]]
                told_vals(vals@, w, at, a) && 0 <= j < i + 1 implies {
                &&& worth(w, values@[j], at, side(a[j]))
                &&& are_held(a) && !by_row(vals@[j]) ==> worth(w, ranks@[j], at, ranks_of(vals@[j], a[j]))
            } by {
                assert(told_val(vals@[j], w, at, a[j]));
                if j < i {
                    assert(values@[j] == had[j] && ranks@[j] == counted_[j]);
                } else {
                    lemma_side(*x, w, at, a[j]);
                    assert(worth(w, x.term, at, a[j].v));
                    assert(worth(w, own, at, as_tested(x.kind, a[j].v)));
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost (all, by) = (values@, ranks@); }
    let values = one_list(values);
    proof_decl! { let ghost listed_ = values; }
    let ranks = one_list(ranks);
    proof_decl! { let ghost ranked = ranks; }
    let r = best_of(values, ranks, greatest);
    proof! {
        if forall|i: int| 0 <= i < vals@.len() ==> !by_row(#[trigger] vals@[i]) {
            assert forall|w: World, at: Scope, a: Seq<Meant>| #[trigger] told_vals(vals@, w, at, a) && are_held(a)
                implies worth(w, r, at, meant_extreme(candidates(a), greatest).v) by {
                lemma_two_lists(vals@, all, by, w, at, a, greatest);
                let sides = a.map_values(|m: Meant| side(m));
                let counts_as = Seq::new(a.len(), |i: int| ranks_of(vals@[i], a[i]));
                assert(two_lists(w, listed_, ranked, at, super::extremes::joined_up(sides), super::extremes::joined_up(counts_as)));
            }
        }
    }
    r
}

/// What is known of the value that is picked.
#[verus_spec(r =>
    ensures
        r.term == term,
        picks_one(vals@, r),
)]
fn as_picked(vals: &[Val], term: Term) -> Val {
    let known = fixed(vals);
    let lists = any_list(vals);
    Val {
        term,
        kind: if matches!(known.kind, Kind::Time) {
            Kind::Num
        } else {
            known.kind
        },
        list: false,
        types: Types {
            field: known.types.field || lists,
            num: known.types.num,
            text: known.types.text,
        },
        check: known.check,
        whole: are_whole(vals),
        whole_of: None,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// `min` and `max`.
    #[verus_spec(r =>
        requires
            calls_it(*of, if greatest { "max"@ } else { "min"@ }, args@),
            args@.len() >= 1,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn extreme_call(
        &mut self,
        of: &Expr,
        greatest: bool,
        args: &[Expr],
        table: &Table,
    ) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { old(self).lemma_aside_self(); }
        let mut vals: Vec<Val> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                start == *old(self),
                calls_it(*of, if greatest { "max"@ } else { "min"@ }, args@),
                self.stays_but_aside(start),
                vals@.len() == i,
                cut_free(*self, start) ==> forall|j: int| 0 <= j < i ==> value_said(start, *table, args@[j], #[trigger] vals@[j]),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost (before, had) = (*self, vals@); }
            proof! { lemma_argument_smaller(*of, i as int); }
            let value = self.value(&args[i], table);
            vals.push(value);
            proof! {
                self.lemma_aside_trans(before, start);
                if cut_free(*self, start) {
                    lemma_cut_free_chain(start, before, *self);
                    lemma_value_said_stays(before, start, *table, args@[i as int], value);
                    assert forall|j: int| 0 <= j < i + 1 implies value_said(start, *table, args@[j], #[trigger] vals@[j]) by {
                        if j < i {
                            assert(vals@[j] == had[j]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost before = *self; }
        // Never so of the second: what has the type of `null()` is nothing.
        let unsure = any_by_row(&vals) || !are_nulls_empty(&vals);
        self.guess_where(unsure, of);
        let r = as_picked(&vals, best_term(&vals, greatest));
        proof! {
            self.lemma_aside_trans(before, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, before, *self);
                assert(!unsure);
                assert forall|i: int| 0 <= i < vals@.len() implies !by_row(#[trigger] vals@[i]) by {}
                lemma_extreme_said(start, *table, *of, greatest, args@, vals@, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

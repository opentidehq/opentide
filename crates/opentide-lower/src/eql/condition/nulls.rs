//! Comparisons with `null`, of a condition, and of what reads no field.

#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::connected::{answers, every, lemma_every_of, lemma_settled, lemma_three};
use super::kinds::{factor, has_comparison, has_connective, is_zero};
use super::{
    Cond, Left, Lower, Nulls, constant as reads_none, fields_in, has_null, is_field, is_one_text,
    literal_of, nulls_in, reads_a_field,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    constant, has_null as nulls_within, is_condition as is_truth, is_order, of_condition,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, computed, literal_in, names_a_field, reads, run_names, run_reads, some_names, stops,
    worked,
};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
use crate::index::{any_of, negated};
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_present_tells, tells, there, true_when, worth};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::lemma_parts_smaller;
use opentide_eql::reading::{Calc, Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

impl Lower<'_> {
    /// A sum with `null` in it, or with an optional field beside another. The
    /// planner solves it for the other field, and what comes of that is not
    /// followed.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            !is_truth(*left),
            names_a_field(*left),
            !names_a_field(*right),
            !nulls_within(*right),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *left, sign, *right),
    )]
    pub(super) fn around_null(
        &mut self,
        nulls: &Nulls,
        left: &Expr,
        right: &Expr,
        sign: Sign,
    ) -> Cond {
        let boxed = self.not_followed(left, right, sign);
        let Nulls::Field(name) = nulls else {
            return boxed;
        };
        let literal = literal_of(right);
        let of = self.compared(left, right, sign, literal);
        let there = Predicate::all(vec![
            Predicate::present(self.column(name)),
            of.holds.again(),
        ]);
        let holds = self.by_mapping(name, of.holds, boxed.holds);
        // An event that has the field is in an index.
        Cond::sure(any_of(vec![there, holds]))
    }

    /// The same condition where what it asks reads no field: it has no answer
    /// where one of these is null, nor where it does not hold and is asked of a
    /// list with `null` in it.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            one_names(of@) ==> r == cond,
            !one_names(of@) ==> forall|q: Asked, w: World, at: Scope, hold: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, cond.holds, at, hold)]
                old(self).fits(q, w, at) && true_when(w, cond.holds, at, hold)
                    ==> answers(w, r, at, constant_answer(q, of@, null, hold)),
    )]
    pub(super) fn of_constants(&mut self, cond: Cond, of: &[&Expr], null: bool) -> Cond {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                *self == *old(self),
                forall|i: int| 0 <= i < n ==> !names_a_field(*#[trigger] of@[i]),
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            if reads_a_field(of[n]) {
                proof! { assert(names_a_field(*of@[n as int])); }
                return cond;
            }
            n += 1;
        }
        // None of them reads one, so none is asked of an event.
        self.start(false);
        let mut has = Vec::new();
        // The one that each of `has` is of.
        proof_decl! {
            let ghost mut has_of = Seq::<int>::empty();
            let ghost start = *self;
        }
        proof! { lemma_none_gathered(*old(self), of@); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                !one_names(of@),
                followed(*old(self), start),
                followed(start, *self),
                self.reads.script is None,
                gathered(*old(self), has@, of@, has_of, n as int),
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            let node = of[n];
            proof_decl! { let ghost (had, had_of, mid) = (has@, has_of, *self); }
            match literal_of(node) {
                Some(Literal::Null) => {
                    let r = Cond::none();
                    proof! { lemma_null_among(*old(self), r, cond, of@, n as int, null); }
                    return r;
                }
                Some(_) => {
                    proof! { lemma_gathered_literal(*old(self), has@, of@, has_of, n as int); }
                }
                None => {
                    proof! { assert(!names_a_field(*of@[n as int])); }
                    let value = self.value(node).term;
                    proof_decl! { let ghost term = value; }
                    let there_is = Predicate::present(value);
                    proof_decl! { let ghost present = there_is; }
                    let settled = Predicate::settle(there_is);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope|
                            #[trigger] old(self).fits(q, w, at)
                                implies true_when(w, settled, at, there(constant(q, *node))) by {
                            assert(mid.fits(q, w, at));
                            lemma_folded(q, *node);
                            let v = worked(q, *node, Seq::empty());
                            assert(worth(w, term, at, v));
                            lemma_present_there(w, present, term, at, v);
                            lemma_settled(w, settled, present, at, there(v));
                        }
                    }
                    has.push(settled);
                    proof! {
                        has_of = has_of.push(n as int);
                        lemma_gathered_computed(*old(self), had, settled, of@, had_of, n as int);
                    }
                }
            }
            n += 1;
        }
        // A box may hold of what has no value.
        let safe = has.is_empty();
        proof_decl! { let ghost (values, was) = (has@, cond.holds); }
        let holds = Predicate::settle(cond.holds);
        proof_decl! { let ghost settled = holds; }
        if null {
            has.push(holds.again());
        }
        proof_decl! { let ghost all = has@; }
        proof! { assert(null ==> all.drop_last() =~= values); }
        let r = Cond {
            holds,
            has: if has.is_empty() {
                None
            } else {
                Some(Predicate::all(has))
            },
            safe,
        };
        proof! {
            lemma_constants_answer(*old(self), r, was, settled, values, all, of@, has_of, null);
        }
        r
    }

    /// `x == null` asks whether `x` has no value and `x != null` whether it has one.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            null.says is Null,
            !is_truth(*of),
            followable(*old(self), *of, sign, *null),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *of, sign, *null),
    )]
    pub(super) fn with_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !matches!(sign, Sign::Eq | Sign::Ne) {
            return self.before_null(of, sign, null);
        }
        let negate = sign == Sign::Ne;
        if is_field(of) {
            let has = Predicate::present(self.value(of).term);
            return Cond::sure(if negate { has } else { Predicate::not(has) });
        }
        // A script gives null for a missing field, and where it computes none.
        let mut none = Vec::new();
        for (name, _) in fields_in(of) {
            none.push(Predicate::not(Predicate::present(self.column(&name))));
        }
        self.start(true);
        let computed = Predicate::not(Predicate::present(self.value(of).term));
        none.push(self.answered(computed, false).holds);
        let is = any_of(none);
        Cond::sure(if negate { negated(is) } else { is })
    }

    /// `x < null` and its like ask of a field whether it has a value, for the
    /// index is asked for a range without an end. Elasticsearch takes the whole
    /// numbers of a sum to the other side first, and fails the query where it
    /// would take a factor there. What else is computed is not before or after
    /// `null`.
    // unproved(pending #5241)
    fn before_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !reads_a_field(of) {
            self.unasked(of);
            return Cond::none();
        }
        // A sum with an optional field beside another goes by the mapping.
        if matches!(nulls_in(of), Nulls::Field(_)) {
            return self.not_followed(of, null, sign);
        }
        let left = self.moved(Left::One(of));
        if let Left::One(one) = left
            && let Some(field) = self.asked_field(one, Ty::Text)
        {
            if !is_field(of) {
                self.unasked(of);
            }
            self.start(false);
            let has = Predicate::present(self.value(field).term);
            return self.answered(has, true);
        }
        // Of `string(f)` it goes by the type of `f`.
        let open = matches!(left, Left::One(one) if self.asked_field(one, Ty::Unknown).is_some());
        if open || self.fails_with_null(left) {
            return self.not_followed(of, null, sign);
        }
        self.unasked(of);
        self.start(true);
        self.value(of);
        self.answered(Predicate::literal(Truth::False), true)
    }

    /// The field that the index is asked about, where an expression is one: also
    /// `+f`, and `string(f)` of a field of one type.
    // unproved(pending #5241)
    fn asked_field<'e>(&self, node: &'e Expr, texts: Ty) -> Option<&'e Expr> {
        match &node.says {
            Says::Field { .. } | Says::Unnamed(_) => Some(node),
            Says::Signed { minus: false, of } => self.asked_field(of, texts),
            Says::Call { name, args, .. } if name == "string" => match args.as_slice() {
                [only] => self.asked_field(only, texts).filter(
                    |f| matches!(&f.says, Says::Field { name, .. } if self.ty(name) == texts),
                ),
                _ => None,
            },
            _ => None,
        }
    }

    /// What is left of a side compared with `null` once Elasticsearch has taken
    /// the whole numbers it adds or takes away to the other side.
    // unproved(pending #5241)
    fn moved<'e>(&self, left: Left<'e>) -> Left<'e> {
        match left {
            Left::One(node) => match &node.says {
                Says::Signed { of, .. } if self.asked_field(node, Ty::Text).is_none() => {
                    self.moved(Left::One(of))
                }
                Says::Math(first, rest) => self.moved(Left::Run(first, rest)),
                Says::Call { name, args, .. }
                    if (name == "add" || name == "subtract") && !self.double_typed(node) =>
                {
                    match args.as_slice() {
                        [a, b] if !reads_a_field(b) => self.moved(Left::One(a)),
                        [a, b] if !reads_a_field(a) => self.moved(Left::One(b)),
                        _ => left,
                    }
                }
                _ => left,
            },
            Left::Run(first, rest) => match rest.split_last() {
                None => self.moved(Left::One(first)),
                Some(((Calc::Add | Calc::Subtract, last), before))
                    if !self.double_run(first, rest) =>
                {
                    if !reads_a_field(last) {
                        self.moved(Left::Run(first, before))
                    } else if reads_none(Left::Run(first, before)) {
                        self.moved(Left::One(last))
                    } else {
                        left
                    }
                }
                Some(_) => left,
            },
        }
    }

    /// Whether Elasticsearch would take a factor of it to the other side.
    // unproved(pending #5241)
    fn fails_with_null(&self, left: Left<'_>) -> bool {
        match left {
            Left::Run(first, rest) => rest.split_last().is_some_and(|((calc, last), before)| {
                self.moves_factor(*calc, Left::Run(first, before), last)
            }),
            Left::One(node) => match &node.says {
                Says::Call { name, args, .. } => match (factor(name), args.as_slice()) {
                    (Some(calc), [a, b]) => self.moves_factor(calc, Left::One(a), b),
                    _ => false,
                },
                _ => false,
            },
        }
    }

    /// Whether one operator has a factor that Elasticsearch takes over: a whole
    /// number that is not 0, and of `/` only where the quotient is no whole one.
    // unproved(pending #5241)
    fn moves_factor(&self, calc: Calc, first: Left<'_>, next: &Expr) -> bool {
        let rational = match first {
            Left::One(node) => self.double_typed(node),
            Left::Run(first, rest) => self.double_run(first, rest),
        };
        let double = rational || self.double_typed(next);
        if !reads_a_field(next) {
            let whole = !self.double_typed(next) && !is_zero(next);
            match calc {
                Calc::Multiply => whole,
                Calc::Divide => whole && double,
                _ => false,
            }
        } else if reads_none(first) {
            let zero = matches!(first, Left::One(node) | Left::Run(node, []) if is_zero(node));
            match calc {
                Calc::Multiply => !rational && !zero,
                Calc::Divide => !rational && double,
                _ => false,
            }
        } else {
            false
        }
    }

    /// A condition compared with a literal.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            is_truth(*node),
            !is_order(sign_of(negate)),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope, whole: Expr, other: Expr|
                #![trigger answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && literal_in(other) == Some(literal.means())
                    ==> answers(w, r, at, of_condition(q, whole, old(self).asking, *node, sign_of(negate), other)),
    )]
    pub(super) fn against_truth(&mut self, node: &Expr, literal: &Literal, negate: bool) -> Cond {
        let at = node.at;
        // Whether it computes a truth that is not another's turned around, from
        // parts without `null`, comparisons and connectives.
        let plain = match &node.says {
            Says::Call { .. } => true,
            Says::Compare(_, sign, _) => *sign != Sign::Ne,
            Says::Among { negated, .. } => !negated,
            _ => false,
        } && !node
            .parts()
            .into_iter()
            .any(|part| has_null(part) || has_comparison(part) || has_connective(part));
        let whether = match literal {
            Literal::Bool(whether) => *whether,
            Literal::Null if plain => {
                // It is null where a field it reads has no value; but `==` is
                // false, not null, where no index has the field.
                let definite = match &node.says {
                    Says::Compare(_, sign, _) => *sign == Sign::Eq,
                    Says::Among { how, values, .. } => is_one_text(*how, values),
                    _ => false,
                };
                let mut each = Vec::new();
                for (name, optional) in fields_in(node) {
                    let lacks = Predicate::not(Predicate::present(self.column(&name)));
                    each.push(if definite && optional {
                        Predicate::all(vec![lacks, self.mapped(&[name])])
                    } else {
                        lacks
                    });
                }
                let is = any_of(each);
                return Cond::sure(if negate { negated(is) } else { is });
            }
            _ => {
                let asking = self.asking;
                self.condition(node);
                self.asking = asking;
                let operator = if negate { "!=" } else { "==" };
                return Cond::sure(self.boxed_part(operator));
            }
        };
        let of = self.condition(node);
        // A node of its own, since the comparison has another place.
        let holds = Predicate::settle(self.placed(of.holds, at));
        if matches!(node.says, Says::And(_)) {
            // Without an answer to one of its parts there is none to the whole.
            return Cond {
                holds: if whether == negate {
                    negated(holds)
                } else {
                    holds
                },
                has: of.has,
                safe: false,
            };
        }
        // Without an answer it is neither, so `== false` does not hold.
        let is = if whether {
            Cond {
                holds,
                has: of.has,
                safe: of.safe,
            }
            .selects()
        } else {
            Cond {
                holds: negated(holds),
                safe: of.has.is_none(),
                has: of.has,
            }
            .selects()
        };
        Cond::sure(if negate { negated(is) } else { is })
    }
}

verus! {

/// `!=` or `==`.
pub(super) open spec fn sign_of(negate: bool) -> Sign {
    if negate {
        Sign::Ne
    } else {
        Sign::Eq
    }
}

/// Whether one of some expressions names a field.
pub(super) open spec fn one_names(of: Seq<&Expr>) -> bool {
    exists|i: int| 0 <= i < of.len() && names_a_field(*#[trigger] of[i])
}

/// Whether the constant at a place of these has no value.
pub(super) open spec fn lacking(q: Asked, of: Seq<&Expr>, i: int) -> bool {
    !there(constant(q, *of[i]))
}

/// Whether one of some constants has none.
pub(super) open spec fn some_lack(q: Asked, of: Seq<&Expr>) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] lacking(q, of, i)
}

/// What a condition of constants answers that holds `hold`: nothing where one of
/// them has no value, and, asked of a list with `null` in it, where it does not
/// hold.
pub(super) open spec fn constant_answer(q: Asked, of: Seq<&Expr>, null: bool, hold: bool) -> Option<
    bool,
> {
    if some_lack(q, of) || null && !hold {
        None
    } else {
        Some(hold)
    }
}

/// What `of_constants` has gathered of the first `n`: for each that is no
/// literal, whether it has a value.
#[verifier::opaque]
pub(super) open(super) spec fn gathered(
    old: Lower,
    has: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    n: int,
) -> bool {
    &&& has_of.len() == has.len()
    &&& forall|j: int| 0 <= j < has.len() ==> 0 <= #[trigger] has_of[j] < n
    &&& forall|j: int, q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), has[j]]
        0 <= j < has.len() && old.fits(q, w, at) ==> true_when(
            w,
            has[j],
            at,
            there(constant(q, *of[has_of[j]])),
        )
    &&& forall|i: int| 0 <= i < n ==> literal_stands(*#[trigger] of[i]) || has_of.contains(i)
}

proof fn lemma_none_gathered(old: Lower, of: Seq<&Expr>)
    ensures
        gathered(old, Seq::empty(), of, Seq::empty(), 0),
{
    reveal(gathered);
}

proof fn lemma_gathered_literal(
    old: Lower,
    has: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    n: int,
)
    requires
        gathered(old, has, of, has_of, n),
        literal_stands(*of[n]),
    ensures
        gathered(old, has, of, has_of, n + 1),
{
    reveal(gathered);
}

proof fn lemma_gathered_computed(
    old: Lower,
    had: Seq<Predicate>,
    one: Predicate,
    of: Seq<&Expr>,
    had_of: Seq<int>,
    n: int,
)
    requires
        gathered(old, had, of, had_of, n),
        0 <= n,
        forall|q: Asked, w: World, at: Scope| #[trigger]
            old.fits(q, w, at) ==> true_when(w, one, at, there(constant(q, *of[n]))),
    ensures
        gathered(old, had.push(one), of, had_of.push(n), n + 1),
{
    reveal(gathered);
    let has = had.push(one);
    let has_of = had_of.push(n);
    assert forall|j: int, q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), has[j]]
        0 <= j < has.len() && old.fits(q, w, at) implies true_when(
        w,
        has[j],
        at,
        there(constant(q, *of[has_of[j]])),
    ) by {
        if j < had.len() {
            assert(has[j] == had[j]);
            assert(has_of[j] == had_of[j]);
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies literal_stands(*#[trigger] of[i])
        || has_of.contains(i) by {
        if i < n {
            if had_of.contains(i) {
                let j = had_of.index_of(i);
                assert(has_of[j] == i);
            }
        } else {
            assert(has_of[had_of.len() as int] == i);
        }
    }
}

/// `null` among the constants leaves no answer.
proof fn lemma_null_among(old: Lower, r: Cond, cond: Cond, of: Seq<&Expr>, n: int, null: bool)
    requires
        0 <= n < of.len(),
        literal_in(*of[n]) == Some(Written::Null),
        forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
    ensures
        forall|q: Asked, w: World, at: Scope, hold: bool|
            #![trigger old.fits(q, w, at), true_when(w, cond.holds, at, hold)]
            old.fits(q, w, at) && true_when(w, cond.holds, at, hold) ==> answers(
                w,
                r,
                at,
                constant_answer(q, of, null, hold),
            ),
{
    assert forall|q: Asked, w: World, at: Scope, hold: bool|
        #![trigger old.fits(q, w, at), true_when(w, cond.holds, at, hold)]
        old.fits(q, w, at) && true_when(w, cond.holds, at, hold) implies answers(
        w,
        r,
        at,
        constant_answer(q, of, null, hold),
    ) by {
        assert(constant(q, *of[n]) == Value::Missing);
        assert(lacking(q, of, n));
    }
}

/// Every one gathered has a value where no constant lacks one.
proof fn lemma_every_gathered(
    q: Asked,
    old: Lower,
    has: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    each: Seq<bool>,
)
    requires
        gathered(old, has, of, has_of, of.len() as int),
        each.len() == has.len(),
        forall|j: int|
            0 <= j < each.len() ==> #[trigger] each[j] == there(constant(q, *of[has_of[j]])),
    ensures
        every(each) == !some_lack(q, of),
{
    reveal(gathered);
    lemma_literals(q, of);
    if every(each) {
        assert forall|i: int| 0 <= i < of.len() implies !#[trigger] lacking(q, of, i) by {
            if !literal_stands(*of[i]) {
                let j = has_of.index_of(i);
                assert(each[j]);
            }
        }
    }
    if !some_lack(q, of) {
        assert forall|j: int| 0 <= j < each.len() implies #[trigger] each[j] by {
            assert(!lacking(q, of, has_of[j]));
        }
    }
}

proof fn lemma_constants_answer(
    old: Lower,
    r: Cond,
    was: Predicate,
    settled: Predicate,
    values: Seq<Predicate>,
    all: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    null: bool,
)
    requires
        gathered(old, values, of, has_of, of.len() as int),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(x) && says(
                was.formal(),
                *x,
            )),
        r.holds == settled,
        r.safe == (values.len() == 0),
        null ==> all.len() == values.len() + 1 && all.drop_last() == values && all.last().formal()
            == settled.formal(),
        !null ==> all == values,
        r.has is Some <==> all.len() > 0,
        r.has matches Some(has) ==> forall|p: means::Predicate| #[trigger]
            says(has.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(all, ps)),
    ensures
        forall|q: Asked, w: World, at: Scope, hold: bool|
            #![trigger old.fits(q, w, at), true_when(w, was, at, hold)]
            old.fits(q, w, at) && true_when(w, was, at, hold) ==> answers(
                w,
                r,
                at,
                constant_answer(q, of, null, hold),
            ),
{
    assert forall|q: Asked, w: World, at: Scope, hold: bool|
        #![trigger old.fits(q, w, at), true_when(w, was, at, hold)]
        old.fits(q, w, at) && true_when(w, was, at, hold) implies answers(
        w,
        r,
        at,
        constant_answer(q, of, null, hold),
    ) by {
        lemma_settled(w, settled, was, at, hold);
        let each = Seq::new(values.len(), |j: int| there(constant(q, *of[has_of[j]])));
        lemma_every_gathered(q, old, values, of, has_of, each);
        let hold_of = if null {
            each.push(hold)
        } else {
            each
        };
        assert forall|j: int| 0 <= j < all.len() implies true_when(
            w,
            #[trigger] all[j],
            at,
            hold_of[j],
        ) by {
            if j < values.len() {
                reveal(gathered);
                assert(null ==> all[j] == all.drop_last()[j]);
                assert(all[j] == values[j]);
                assert(old.fits(q, w, at));
            } else {
                assert(all[j] == all.last());
            }
        }
        assert(every(hold_of) == (every(each) && (null ==> hold))) by {
            if null {
                lemma_three(each, Seq::empty(), hold);
                assert(hold_of =~= each + Seq::empty() + seq![hold]);
            }
        }
        if let Some(has) = r.has {
            lemma_every_of(w, has, all, at, hold_of);
        }
    }
}

/// Whether an expression is a literal that has a value.
pub(super) open spec fn literal_stands(of: Expr) -> bool {
    literal_in(of) matches Some(w) && !(w is Null)
}

/// Such a one is a constant that has a value.
proof fn lemma_literals(q: Asked, of: Seq<&Expr>)
    ensures
        forall|i: int|
            0 <= i < of.len() && literal_stands(*of[i]) ==> !#[trigger] lacking(q, of, i),
{
    assert forall|i: int| 0 <= i < of.len() && literal_stands(*of[i]) implies !#[trigger] lacking(
        q,
        of,
        i,
    ) by {
        let one = *of[i];
        assert(!(one.says is Null));
    }
}

/// What names no field reads none.
proof fn lemma_no_reads(of: Expr)
    requires
        !names_a_field(of),
    ensures
        reads(of).len() == 0,
    decreases of,
{
    lemma_parts_smaller(of);
    match of.says {
        Says::Signed { of: x, .. } => lemma_no_reads(*x),
        Says::Math(first, rest) => {
            lemma_no_reads(*first);
            lemma_no_run_reads(rest@);
        },
        Says::Call { args, .. } => lemma_no_all_reads(args@),
        _ => {},
    }
}

proof fn lemma_no_all_reads(of: Seq<Expr>)
    requires
        !some_names(of),
    ensures
        all_reads(of).len() == 0,
    decreases of,
{
    if of.len() > 0 {
        lemma_no_all_reads(of.drop_last());
        lemma_no_reads(of.last());
    }
}

proof fn lemma_no_run_reads(of: Seq<(Calc, Expr)>)
    requires
        !run_names(of),
    ensures
        run_reads(of).len() == 0,
    decreases of,
{
    if of.len() > 0 {
        lemma_no_run_reads(of.drop_last());
        lemma_no_reads(of.last().1);
    }
}

/// A constant that reads no field has a value where the module computes one.
proof fn lemma_folded(q: Asked, of: Expr)
    requires
        !names_a_field(of),
        !(of.says is Null),
    ensures
        there(constant(q, of)) == there(worked(q, of, Seq::empty())),
{
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    lemma_no_reads(of);
    assert(none =~= Seq::<Value>::empty());
    if literal_in(of) is None && !stops(q, of, none, false) {
        lemma_computed_there(q, of);
    }
}

proof fn lemma_computed_there(q: Asked, of: Expr)
    requires
        !names_a_field(of),
        !stops(q, of, Seq::empty(), false),
    ensures
        there(computed(q, of, Seq::empty())) == there(worked(q, of, Seq::empty())),
    decreases of,
{
    if literal_in(of) is None {
        if let Says::Signed { minus, of: x } = of.says {
            if !minus {
                lemma_computed_there(q, *x);
            }
        }
    }
}

/// `present` of what a term gives tells whether that is a value.
proof fn lemma_present_there(w: World, r: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, there(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        there(v),
    ) by {
        lemma_present_tells(w, p->Present_0, at, v);
    }
}

} // verus!

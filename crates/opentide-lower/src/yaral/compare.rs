//! Comparisons.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, each as each_of, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Text, Value, key, keys, lemma_one_is_settled, one, rank, texts, turned,
};
use opentide_yaral::reading::{Call, Kind, Part, Sign};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::boxes::{
    box_value, eachless, lemma_box_value, lemma_eachless, lemma_grows_on, lemma_same_readable,
    lemma_simple_has_no_each, readable, readable_one, simple,
};
#[cfg(verus_keep_ghost)]
use super::catalogue::is_plain;
use super::each::is_of_each;
#[cfg(verus_keep_ghost)]
use super::exists::counts_rows;
use super::expr::is_literal;
#[cfg(verus_keep_ghost)]
use super::expr::test_ready;
#[cfg(verus_keep_ghost)]
use super::expr::{
    covered_plain, gives_truth, lemma_same_ready, lemma_still, plain_literal, ready,
};
use super::fields;
#[cfg(verus_keep_ghost)]
use super::fields::{Raw, keyed};
#[cfg(verus_keep_ghost)]
use super::fits::{
    comes_from, fits, grows, input_grows, input_of, lemma_fits_fewer, lemma_input_named,
    lemma_same_input, lemma_same_located, located, proved_in, read_typing, unstripped, widens,
};
use super::funcs::string_of;
#[cfg(verus_keep_ghost)]
use super::gathering::side;
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::kinds::{
    case_in, case_taken, caseless, folded_alike, gives_no_letters, goes_between, goes_by,
    holds_enum, holds_plain, is_aggregate, is_read, of_stage, plain_as, source_of, text_written,
    typed_as,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{grouped_names, path_type, rootless, seen, step_of, steps_of};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::letter_case;
#[cfg(verus_keep_ghost)]
use super::meaning::grouped_holds;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    atom, boxed_as_at, case_of_sides, depth_limit, eaches_of, equal, holds, leaf, ordered, same,
    tested, told, typing, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, preorder};
#[cfg(verus_keep_ghost)]
use super::patterns;
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, below_root, written_as};
pub(super) use super::words::grouped_fields;
#[cfg(verus_keep_ghost)]
use super::words::{of_word, word_ready};
use super::{Ctx, Lowering, NEST};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, each, lemma_plain_options, lemma_test, op_says, says,
    says_term,
};
#[cfg(verus_keep_ghost)]
use crate::tested::{adds, lemma_yes};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, tells, true_when, worth};
use crate::words::{As, Case, Truth};
#[cfg(verus_keep_ghost)]
use crate::words::{Elements, Quantor};

/// What a comparison's operator is, with its sense.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[verus_verify]
impl Compare {
    #[verus_spec(r =>
        ensures
            sign_of(r) == sign,
    )]
    pub(super) const fn read(sign: Sign) -> Self {
        match sign {
            Sign::Eq => Self::Eq,
            Sign::Ne => Self::Ne,
            Sign::Lt => Self::Lt,
            Sign::Le => Self::Le,
            Sign::Gt => Self::Gt,
            Sign::Ge => Self::Ge,
        }
    }

    /// The same comparison with its sides the other way round.
    #[verus_spec(r =>
        ensures
            sign_of(r) == swapped(sign_of(self)),
    )]
    pub(super) const fn swapped(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
        }
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A comparison as a test. Proved where [`covered`] holds.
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
        decreases *expr, 7nat,
    )]
    pub(super) fn comparison(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if is_of_each(expr) && depth + 1 < NEST && self.quantified.is_none() {
            return self.over_each(expr, ctx, depth);
        }
        proof! {
            if covered(*expr, depth as nat) && !of_each(*expr) {
                lemma_no_each(*expr, depth as nat);
            }
        }
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.comparison_of(expr, ctx, depth)
    }

    /// A call as a test. Proved where [`super::funcs::covered`] holds.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(call) && call == *of,
        ensures
            super::funcs::covered(*expr, depth as nat) && simple(*expr) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 7nat,
    )]
    pub(super) fn call_truth(&mut self, expr: &Part, of: &Call, ctx: Ctx, depth: u32) -> Predicate {
        proof! {
            if simple(*expr) {
                lemma_eachless(*expr);
            }
        }
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.call_truth_of(expr, of, ctx, depth)
    }

    /// A comparison that has no `any` or `all`, or whose element stands.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            covered(*expr, depth as nat) && !of_each(*expr) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
            gives_each(*old(self), *final(self), r, *expr, ctx, depth as nat),
        decreases *expr, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::collapsible_if,
            clippy::too_many_lines,
            reason = "Verus does not read let chains, and most of it is the proof"
        )
    )]
    pub(super) fn comparison_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let Kind::Compare(first, sign, second, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (first, second): (&Part, &Part) = (first, second);
        let nocase = *nocase;
        let op = Compare::read(*sign);
        if matches!(first.is, Kind::Regex(_)) || matches!(second.is, Kind::Regex(_)) {
            return self.compared_to_pattern(expr, ctx, depth);
        }
        proof! { assert(covered(*expr, depth as nat) && !of_each(*expr) ==> of_values(*expr, depth as nat) || of_word(*expr) && depth + 1 < depth_limit()); }
        // Only a search has grouped fields, each a word.
        if self.search && matches!(first.is, Kind::Word(_)) {
            if let Some(found) = self.grouped(first, second, op, nocase, ctx, expr.at) {
                proof! {
                    if of_word(*expr) && depth + 1 < depth_limit() {
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                            fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                                implies true_when(w, found, s, holds(q, *expr, depth as nat)) by {
                            assert(word_ready(*old(self), ctx, q, *expr));
                            lemma_word_holds(q, *expr, depth as nat);
                        }
                    }
                }
                return found;
            }
        }
        // The literal goes on the right.
        let turned = is_literal(first) && !is_literal(second);
        let (left, right, op) = if turned {
            (second, first, op.swapped())
        } else {
            (first, second, op)
        };
        let left_enum = matches!(self.typed(left), Typed::Enum(_));
        let right_enum = matches!(self.typed(right), Typed::Enum(_));
        let equality = matches!(op, Compare::Eq | Compare::Ne);
        if (left_enum || right_enum) && !equality {
            let r = self.enum_order(expr, ctx, depth);
            proof! {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    of_values(*expr, depth as nat) && proved_in(*old(self)) && fits(*self, ctx, q, w, s)
                        && ready(*old(self), ctx, q, *expr, depth as nat) implies true_when(
                    w,
                    r,
                    s,
                    holds(q, *expr, depth as nat),
                ) by {
                    lemma_fits_fewer(*old(self), *self, ctx, q, w, s);
                    lemma_same_enum(*old(self), ctx, q, w, s, *first);
                    lemma_same_enum(*old(self), ctx, q, w, s, *second);
                    assert(orders_enums(q, *expr));
                }
            }
            return r;
        }
        // The page compares the bounds of a window with a timestamp's text.
        let timed = matches!(left.is, Kind::Bound(_)) && string_of(right).is_some();
        let case = self.case_between(nocase, left, right);
        proof_decl! { let ghost letters = case; }
        proof! {
            lemma_child_below(*expr, 0);
            lemma_child_below(*expr, 1);
            assert(children(*expr)[0] == *first && children(*expr)[1] == *second);
        }
        let left_value = self.value(left, ctx, depth + 1);
        proof_decl! { let ghost between = *self; }
        let right_value = self.value(right, ctx, depth + 1);
        let r = test_of(
            left_value,
            op,
            right_value,
            case,
            left_enum && right_enum,
            timed,
        );
        proof! {
            if of_values(*expr, depth as nat) && proved_in(*old(self)) {
                let below = depth as nat + 1;
                lemma_grows_on(*old(self), between, *self);
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    lemma_fits_fewer(between, *self, ctx, q, w, s);
                    lemma_fits_fewer(*old(self), *self, ctx, q, w, s);
                    assert(ready(*old(self), ctx, q, *left, below));
                    assert(ready(*old(self), ctx, q, *right, below));
                    lemma_same_ready(*old(self), between, ctx, q, *right, below);
                    assert(worth(w, left_value, s, meant(q, *left, below, None)));
                    assert(worth(w, right_value, s, meant(q, *right, below, None)));
                    lemma_comparison_holds(
                        *old(self),
                        ctx,
                        q,
                        w,
                        s,
                        *expr,
                        depth as nat,
                        turned,
                        (left_value, right_value),
                        (left_enum, right_enum),
                        letters,
                        r,
                        None,
                    );
                    lemma_holds_atom(q, *expr, depth as nat);
                }
            }
            if of_word(*expr) && depth + 1 < depth_limit() && proved_in(*old(self)) {
                lemma_grows_on(*old(self), between, *self);
                lemma_word_not_ready(*old(self), ctx, *expr, depth as nat);
            }
            if let Some((at, element)) = old(self).quantified {
                if of_each(*expr) && at == each_side(*expr).at && depth + 1 < depth_limit() {
                let below = depth as nat + 1;
                lemma_still(*old(self));
                assert(between == *old(self) && *self == *old(self));
                assert forall|q: Asked, w: World, s: Scope, v: Value|
                    #![trigger fits(*self, ctx, q, w, s), worth(w, element, s, v)]
                    fits(*self, ctx, q, w, s) && worth(w, element, s, v)
                        && each_ready(*old(self), ctx, q, *expr, depth as nat, v)
                        implies true_when(w, r, s, atom(q, *expr, depth as nat, Some(v))) by {
                    assert(worth(w, left_value, s, meant(q, *left, below, Some(v))));
                    assert(worth(w, right_value, s, meant(q, *right, below, Some(v))));
                    lemma_comparison_holds(
                        *old(self),
                        ctx,
                        q,
                        w,
                        s,
                        *expr,
                        depth as nat,
                        turned,
                        (left_value, right_value),
                        (left_enum, right_enum),
                        letters,
                        r,
                        Some(v),
                    );
                }
                }
            }
        }
        r
    }

    /// An order of enums: they compare by the numbers of the values, which the
    /// catalogue does not have, so it is a box.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            of_values(*expr, depth as nat) && proved_in(*old(self)) ==> {
                &&& grows(*old(self), *final(self))
                &&& forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*final(self), ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*final(self), ctx, q, w, s) && orders_enums(q, *expr) && ready(
                        *old(self),
                        ctx,
                        q,
                        *expr,
                        depth as nat,
                    ) ==> true_when(w, r, s, holds(q, *expr, depth as nat))
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof names the depth")
    )]
    fn enum_order(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let r = self.boxed_as(expr, "yaral.enum_order", ctx);
        proof! {
            if of_values(*expr, depth as nat) && proved_in(*old(self)) {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && orders_enums(q, *expr) && ready(
                        *old(self),
                        ctx,
                        q,
                        *expr,
                        depth as nat,
                    ) implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    lemma_holds_atom(q, *expr, depth as nat);
                    lemma_atom_compared(q, *expr, depth as nat, None);
                    lemma_box_value(q, "yaral.enum_order"@, *expr, false);
                    let v = box_value(q, "yaral.enum_order"@, *expr, false);
                    assert(true_when(w, r, s, one(v) == Value::Bool(true)));
                }
            }
        }
        r
    }
}

/// The test of two sides under an operator. `both` where both are enums, and
/// `timed` where they are compared as times.
#[verus_spec(r =>
    ensures
        !timed ==> tests_sides(r.formal(), left, right, sign_of(op), case, both),
)]
pub(super) fn test_of(
    left: Term,
    op: Compare,
    right: Term,
    case: Option<Choice<Case>>,
    both: bool,
    timed: bool,
) -> Predicate {
    let negated = matches!(op, Compare::Ne);
    proof_decl! { let ghost letters = case; }
    let test = match op {
        Compare::Eq | Compare::Ne => Op::Eq(case),
        Compare::Lt => Op::Lt,
        Compare::Le => Op::Le,
        Compare::Gt => Op::Gt,
        Compare::Ge => Op::Ge,
    };
    // What is still missing here is a zero value without a name, which is no
    // other value, but for another of one enum: both are the number 0. One with
    // a name (`X_UNSPECIFIED`) is no longer missing, and differs from it.
    let missing = if negated { Truth::True } else { Truth::False };
    let values = vec![right];
    proof! { assert(values@ =~= seq![right]); }
    let made = Predicate::test(left, test, values, missing);
    proof_decl! { let ghost first = made.formal(); }
    let made = if both {
        made.both_missing(if negated { Truth::False } else { Truth::True })
    } else {
        made
    };
    proof_decl! { let ghost second = made.formal(); }
    let made = if timed {
        made.converted(As::Time)
    } else {
        made
    };
    let r = if negated { made.negated() } else { made };
    proof! {
        if !timed {
            let made = seq![first, second, r.formal()];
            assert(made_as(made, left, right, sign_of(op), letters, both));
        }
    }
    r
}

/// The column of a reference a path reads.
#[verus_spec(r =>
    ensures
        exists|n: int|
            0 <= n <= path.steps@.len() && (forall|k: int|
                0 <= k < n ==> (#[trigger] path.steps@[k]) is Field) && (n < path.steps@.len()
                ==> !(path.steps@[n] is Field)) && r@ == written_as(
                #[trigger] all_said(path.steps@).take(n),
            ),
)]
pub(super) fn one_of_reference(path: &fields::Path) -> String {
    let mut plain = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            plain <= path.steps@.len(),
            forall|k: int| 0 <= k < plain ==> (#[trigger] path.steps@[k]) is Field,
        decreases path.steps@.len() - plain,
    ))]
    while plain < path.steps.len() && matches!(path.steps[plain], fields::Step::Field { .. }) {
        plain += 1;
    }
    let r = fields::written(slice_subrange(path.steps.as_slice(), 0, plain));
    proof! {
        assert(all_said(path.steps@.subrange(0, plain as int)) =~= all_said(path.steps@).take(
            plain as int,
        ));
    }
    r
}

verus! {

/// The sign that an operator is.
pub(super) open spec fn sign_of(op: Compare) -> Sign {
    match op {
        Compare::Eq => Sign::Eq,
        Compare::Ne => Sign::Ne,
        Compare::Lt => Sign::Lt,
        Compare::Le => Sign::Le,
        Compare::Gt => Sign::Gt,
        Compare::Ge => Sign::Ge,
    }
}

/// The sign of the same comparison with its sides the other way round.
pub(super) open spec fn swapped(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        other => other,
    }
}

/// Whether a part is one that a proved comparison has on a side: a field, a
/// column of a data table, a variable, a count, a literal that is no regular
/// expression, a list, a part the reader does not know, arithmetic, `-a`, `if`, a call,
/// or the `any` or `all` of a field, whose element stands for it.
pub(super) open spec fn sided(part: Part) -> bool {
    match part.is {
        Kind::Field(_)
        | Kind::Column(_, _)
        | Kind::Variable(_)
        | Kind::Count(_)
        | Kind::Text(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_)
        | Kind::List(_)
        | Kind::Broken(_)
        | Kind::Math(..)
        | Kind::Minus(_)
        | Kind::If(_)
        | Kind::Call(_) => true,
        Kind::Each(_, of) => of.is is Field,
        _ => false,
    }
}

/// Whether [`Lowering::comparison`] is proved of a part: a comparison of two
/// values ([`of_values`]), or of a value with a regular expression
/// ([`patterns::covered`]), or a word for some fields with a text ([`of_word`]).
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 3nat,
{
    of_values(part, depth) || patterns::covered(part, depth) || (of_each(part) || of_word(part))
        && depth + 1 < depth_limit()
}

/// No `any` or `all` is in a comparison that is proved, unless it is of one.
proof fn lemma_no_each(part: Part, depth: nat)
    requires
        covered(part, depth),
        !of_each(part),
    ensures
        eachless(part),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        lemma_eachless(*left);
        lemma_eachless(*right);
        assert(children(part) =~= seq![*left, *right]);
    }
}

/// Whether a part is a comparison of two sides that [`sided`]
/// has and whose values are proved. One with a word,
/// a bound of a window, a test or `any` on a side is not proved yet.
pub(super) open spec fn of_values(part: Part, depth: nat) -> bool
    decreases part, 2nat,
{
    part.is matches Kind::Compare(left, sign, right, _) && {
        &&& simple(part) || (sign is Eq || sign is Ne)
        &&& side(*left) && side(*right)
        &&& sided(*left) && covered_plain(*left, depth + 1)
        &&& sided(*right) && covered_plain(*right, depth + 1)
    }
}

/// Whether a part is `=` or `!=` of the `any` or `all` of a field and a literal that is
/// no regular expression. An order is not proved yet.
pub(super) open spec fn of_each(part: Part) -> bool {
    part.is matches Kind::Compare(left, sign, right, _) && (sign is Eq || sign is Ne) && left.at
        != right.at && (is_each(*left) && written(*right) || is_each(*right) && written(*left))
}

/// Whether a part is the `any` or `all` of a field.
pub(super) open spec fn is_each(part: Part) -> bool {
    part.is matches Kind::Each(_, of) && of.is is Field
}

/// Whether a part is a literal that a comparison takes as a value.
pub(super) open spec fn written(part: Part) -> bool {
    plain_literal(part) && !(part.is is Regex) && sided(part)
}

/// The side of [`of_each`] that is the `any` or `all`.
pub(super) open spec fn each_side(part: Part) -> Part {
    match part.is {
        Kind::Compare(left, _, right, _) => if is_each(*left) {
            *left
        } else {
            *right
        },
        _ => part,
    }
}

/// What a comparison is that is made with an element standing for its `any` or `all`:
/// true exactly where the meaning is at that element.
pub(super) open spec fn gives_each(
    was: Lowering,
    is: Lowering,
    r: Predicate,
    part: Part,
    ctx: Ctx,
    depth: nat,
) -> bool {
    was.quantified matches Some((at, element)) ==> (at == each_side(part).at && of_each(part)
        && depth + 1 < depth_limit() ==> {
        &&& grows(was, is)
        &&& forall|q: Asked, w: World, s: Scope, v: Value|
            #![trigger fits(is, ctx, q, w, s), worth(w, element, s, v)]
            fits(is, ctx, q, w, s) && worth(w, element, s, v) && each_ready(
                was,
                ctx,
                q,
                part,
                depth,
                v,
            ) ==> true_when(w, r, s, atom(q, part, depth, Some(v)))
    })
}

/// What such a comparison needs at one element: what any needs of its sides.
pub(super) open spec fn each_ready(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
    v: Value,
) -> bool {
    &&& sides_ready_at(l, ctx, q, part, depth, Some(v))
    &&& part.is matches Kind::Compare(left, _, right, _) && !q.totals.dom().contains(left.at)
        && !q.totals.dom().contains(right.at)
}

/// Whether a value is one that a comparison compares as it stands: no list, of
/// which a test takes each element, and no whole message.
pub(super) open spec fn single(value: Value) -> bool {
    !(one(value) is List) && !(one(value) is Map)
}

/// Whether the lowering knows a side as an enum exactly where the meaning
/// does: no column of a stage, no path with a key that the schema makes an
/// enum, a variable of whose type both say the same, and no aggregate. An `if` is
/// what it gives, which is itself one of [`sided`] and no enum: no page says whether
/// an enum that an `if` gives stays one.
pub(super) open spec fn known_alike(l: Lowering, q: Asked, part: Part) -> bool {
    &&& part.is is If ==> !(typing(q, part) is Enum)
    &&& match source_of(part).is {
        Kind::Field(path) => located(l, path) is Some && !of_stage(l, path) && unstripped(l, path)
            && (keyed(path.steps@) ==> !(typing(q, part) is Enum)),
        Kind::Column(table, _) => !(input_of(l, "%"@ + table@) matches Some(i)
            && l.inputs@[i].source is Stage),
        Kind::Variable(name) => holds_enum(l, name@) == (typing(q, part) is Enum),
        Kind::Call(call) => !is_aggregate(call.name@),
        _ => sided(source_of(part)),
    }
}

/// Whether a side has no letters: a field that the schema makes a number, a
/// boolean or a message, a variable that holds one to the lowering (a count, what
/// `strings.length` gives), a literal of one, a count, a duration, or a number that
/// no page has.
pub(super) open spec fn unlettered(l: Lowering, q: Asked, part: Part) -> bool {
    is_plain(typing(q, part)) || match source_of(part).is {
        Kind::Variable(name) => holds_plain(l, name@),
        Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_)
        | Kind::Count(_)
        | Kind::Math(..)
        | Kind::Minus(_) => true,
        Kind::Broken(parts) => parts@.len() == 0,
        Kind::Call(call) => gives_no_letters(call.name@),
        _ => false,
    }
}

/// Whether a value has no letter that has another case: it is no text, or one such as
/// a date.
pub(super) open spec fn letterless(v: Value) -> bool {
    v matches Value::Str(text) ==> caseless(text)
}

/// What an equality, a pattern or `in` needs where `nocase` is written or it is in a
/// search, whose setting may ignore case: it is not of the groups of a search, where
/// the meaning keeps the case and the lowering leaves it open; no side is so deep
/// that it is a box; and a side that has no letters is no text in the events either,
/// nor in what the vendor answers for a duration, for a number that no page has or for
/// arithmetic past our limits.
pub(super) open spec fn letters_ready(
    l: Lowering,
    q: Asked,
    left: Part,
    right: Part,
    depth: nat,
    nocase: bool,
    bound: Option<Value>,
) -> bool {
    l.search || nocase ==> {
        &&& l.search ==> !q.grouped
        &&& depth + 1 < depth_limit()
        &&& unlettered(l, q, left) ==> letterless(one(meant(q, left, depth + 1, bound)))
        &&& unlettered(l, q, right) ==> letterless(one(meant(q, right, depth + 1, bound)))
    }
}

/// What a comparison needs beside what its sides need ([`ready`]): what ignoring
/// case needs, unless it is an order ([`letters_ready`]), and of a pattern without
/// letters that no case finds more by it ([`patterns::pattern_ready`]); each side has
/// one value, and a type that both know; above the joins no side counts rows that
/// have no id; and an order of enums is a box that is asked of what the meaning tells
/// it.
pub(super) open spec fn sides_ready_at(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
    bound: Option<Value>,
) -> bool {
    part.is matches Kind::Compare(left, sign, right, nocase) ==> {
        &&& sign is Eq || sign is Ne ==> letters_ready(l, q, *left, *right, depth, nocase, bound)
            && (l.search || nocase ==> patterns::pattern_ready(*left, *right))
        &&& single(meant(q, *left, depth + 1, bound)) && single(meant(q, *right, depth + 1, bound))
        &&& known_alike(l, q, *left) && known_alike(l, q, *right)
        &&& ctx is Below || ctx is Where || !counts_rows(l, *left) && !counts_rows(l, *right)
        &&& orders_enums(q, part) ==> readable(l, ctx, q, part, false)
    }
}

/// The same where no `any` or `all` is around it.
pub(super) open spec fn sides_ready(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
) -> bool {
    sides_ready_at(l, ctx, q, part, depth, None)
}

/// What a lowering that has grown knows of the sides is what it knew.
pub(super) proof fn lemma_same_sides(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
)
    requires
        widens(was, is),
    ensures
        forall|bound: Option<Value>| #[trigger]
            sides_ready_at(is, ctx, q, part, depth, bound) == sides_ready_at(
                was,
                ctx,
                q,
                part,
                depth,
                bound,
            ),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        lemma_same_known(was, is, q, *left);
        lemma_same_known(was, is, q, *right);
        assert forall|k: int| 0 <= k < preorder(part).len() implies readable_one(
            is,
            ctx,
            q,
            #[trigger] preorder(part)[k],
        ) == readable_one(was, ctx, q, preorder(part)[k]) by {
            lemma_same_readable(was, is, ctx, q, preorder(part)[k]);
        }
    }
}

/// The same of one side.
pub(super) proof fn lemma_same_known(was: Lowering, is: Lowering, q: Asked, part: Part)
    requires
        widens(was, is),
    ensures
        known_alike(is, q, part) == known_alike(was, q, part),
        counts_rows(is, part) == counts_rows(was, part),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var && is.inputs@[i].source == was.inputs@[i].source by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    lemma_typing_of_source(q, part);
    match source_of(part).is {
        Kind::Field(path) => {
            lemma_same_located(was, is, path);
            lemma_same_input(was.inputs@, is.inputs@, path.of@, 0);
        },
        Kind::Column(table, _) => {
            lemma_same_input(was.inputs@, is.inputs@, "%"@ + table@, 0);
        },
        Kind::Variable(name) | Kind::Count(name) => {
            lemma_same_input(was.inputs@, is.inputs@, name@, 0);
            lemma_same_input(was.inputs@, is.inputs@, "%"@ + name@, 0);
        },
        _ => {},
    }
}

/// The meaning's type of a part is that of the part it has its type of.
proof fn lemma_typing_of_source(q: Asked, part: Part)
    ensures
        typing(q, part) == typing(q, source_of(part)),
        source_of(part).is matches Kind::If(parts) ==> parts@.len() <= 1,
        source_of(part).is matches Kind::Each(_, of) ==> !(of.is is Field),
    decreases part,
{
    if let Kind::If(parts) = part.is {
        if parts@.len() > 1 {
            lemma_typing_of_source(q, parts@[1]);
        }
    }
}

/// The lowering says of a side that it is an enum exactly where the meaning
/// does.
pub(super) proof fn lemma_same_enum(l: Lowering, ctx: Ctx, q: Asked, w: World, s: Scope, part: Part)
    requires
        fits(l, ctx, q, w, s),
        sided(part),
        known_alike(l, q, part),
    ensures
        forall|found: bool| #[trigger]
            typed_as(l, part, found) ==> found == (typing(q, part) is Enum),
{
    lemma_typing_of_source(q, part);
    if let Kind::Field(path) = source_of(part).is {
        lemma_same_input(l.inputs@, l.inputs@, path.of@, 0);
        let i = input_of(l, path.of@)->0;
        let source = l.inputs@[i].source;
        assert(comes_from(source, seen(q, l.inputs@[i].var@).from));
        lemma_input_named(l, path.of@);
        let to = |step: Raw| step_of(step);
        assert(path.steps@.map_values(to) =~= steps_of(path));
        assert(below_root(path.steps@).map_values(to) =~= rootless(steps_of(path)));
        assert(read_typing(l, path) == path_type(q, path));
    }
}

/// What a comparison of two values says by a letter case; `enums` where both
/// are enums.
pub(super) open spec fn compared(enums: bool, v: Value, u: Value, sign: Sign, case: Case) -> bool {
    match sign {
        Sign::Eq => same(enums, v, u, case),
        Sign::Ne => !same(enums, v, u, case),
        _ => ordered(v, u, sign),
    }
}

/// A comparison of two sides without `any` and `all` is one test.
proof fn lemma_holds_atom(q: Asked, part: Part, depth: nat)
    requires
        part.is matches Kind::Compare(left, _, right, _) && side(*left) && side(*right),
        depth < depth_limit(),
    ensures
        holds(q, part, depth) == atom(q, part, depth, None),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        reveal_with_fuel(holds, 3);
        reveal_with_fuel(tested, 3);
        lemma_simple_has_no_each(*left);
        lemma_simple_has_no_each(*right);
        assert(eaches_of(part) =~= Seq::<Part>::empty());
    }
}

/// The meaning of a comparison of two sides.
#[verifier::spinoff_prover]
proof fn lemma_atom_compared(q: Asked, part: Part, depth: nat, bound: Option<Value>)
    requires
        part.is matches Kind::Compare(left, _, right, _) && sided(*left) && sided(*right),
        depth < depth_limit(),
    ensures
        part.is matches Kind::Compare(left, sign, right, nocase) && atom(q, part, depth, bound)
            == if orders_enums(q, part) {
            one(boxed_as_at(q, "yaral.enum_order"@, part, bound)) == Value::Bool(true)
        } else {
            compared(
                typing(q, *left) is Enum && typing(q, *right) is Enum,
                meant(q, *left, depth + 1, bound),
                meant(q, *right, depth + 1, bound),
                sign,
                case_of_sides(q, nocase, typing(q, *left), typing(q, *right)),
            )
        },
{
    reveal_with_fuel(atom, 3);
}

/// A word that stands for some fields is the text where one of them has it.
proof fn lemma_word_holds(q: Asked, part: Part, depth: nat)
    requires
        of_word(part),
        depth + 1 < depth_limit(),
        q.search,
        part.is matches Kind::Compare(_, _, right, _) && !q.totals.dom().contains(right.at),
    ensures
        part.is matches Kind::Compare(left, sign, right, nocase) && (left.is matches Kind::Word(
            name,
        ) && holds(q, part, depth) == (grouped_holds(
            q,
            grouped_names(name@)->0,
            Value::Str(text_written(*right)->0),
            false,
            letter_case(q, nocase),
        ) == (sign is Eq))),
{
    lemma_holds_atom(q, part, depth);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(meant, 2);
}

/// Where the lowering has no bare fields of an event, nothing is said of a word.
proof fn lemma_word_not_ready(l: Lowering, ctx: Ctx, part: Part, depth: nat)
    requires
        of_word(part),
        depth < depth_limit(),
        !super::words::bare_ready(l, ctx),
    ensures
        forall|q: Asked| !#[trigger] test_ready(l, ctx, q, part, depth),
{
    assert forall|q: Asked| !#[trigger] test_ready(l, ctx, q, part, depth) by {
        assert(ready(l, ctx, q, part, depth) ==> word_ready(l, ctx, q, part));
    }
}

/// Whether a part puts an enum in an order.
pub(super) open spec fn orders_enums(q: Asked, part: Part) -> bool {
    part.is matches Kind::Compare(left, sign, right, _) && !(sign is Eq) && !(sign is Ne) && (
    typing(q, *left) is Enum || typing(q, *right) is Enum)
}

/// The test that a comparison makes holds where the meaning says so; `turned`
/// where its sides stand the other way round, `sides` as they stand in it.
#[verifier::spinoff_prover]
proof fn lemma_comparison_holds(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    expr: Part,
    depth: nat,
    turned: bool,
    sides: (Term, Term),
    enums: (bool, bool),
    letters: Option<Choice<Case>>,
    r: Predicate,
    bound: Option<Value>,
)
    requires
        depth < depth_limit(),
        fits(l, ctx, q, w, s),
        sides_ready_at(l, ctx, q, expr, depth, bound),
        expr.is matches Kind::Compare(first, written, second, nocase) && sided(*first) && sided(
            *second,
        ) && {
            let (left, right, sign) = if turned {
                (*second, *first, swapped(written))
            } else {
                (*first, *second, written)
            };
            &&& typed_as(l, left, enums.0)
            &&& typed_as(l, right, enums.1)
            &&& enums.0 || enums.1 ==> sign is Eq || sign is Ne
            &&& !q.totals.dom().contains(right.at)
            &&& worth(w, sides.0, s, meant(q, left, depth + 1, bound))
            &&& worth(w, sides.1, s, meant(q, right, depth + 1, bound))
            &&& goes_between(l, letters, left, right, nocase)
            &&& tests_sides(r.formal(), sides.0, sides.1, sign, letters, enums.0 && enums.1)
        },
    ensures
        true_when(w, r, s, atom(q, expr, depth, bound)),
{
    hide(fits);
    hide(meant);
    hide(typing);
    hide(known_alike);
    hide(typed_as);
    hide(made_as);
    hide(orders_enums);
    hide(goes_between);
    if let Kind::Compare(first, written, second, nocase) = expr.is {
        lemma_same_enum(l, ctx, q, w, s, *first);
        lemma_same_enum(l, ctx, q, w, s, *second);
        lemma_atom_compared(q, expr, depth, bound);
        let (a, b) = (meant(q, *first, depth + 1, bound), meant(q, *second, depth + 1, bound));
        lemma_turned(a, b, written);
        let both = enums.0 && enums.1;
        let (v, u, sign) = if turned {
            (b, a, swapped(written))
        } else {
            (a, b, written)
        };
        let (left, right) = if turned {
            (*second, *first)
        } else {
            (*first, *second)
        };
        let asked = case_of_sides(q, nocase, typing(q, *first), typing(q, *second));
        assert(!orders_enums(q, expr)) by {
            reveal(orders_enums);
        }
        assert(compared(both, v, u, sign, asked) == atom(q, expr, depth, bound));
        let made = choose|made: Seq<formal::Json>| #[trigger]
            made_as(made, sides.0, sides.1, sign, letters, both) && made.len() == 3 && made[2]
                == r.formal();
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            atom(q, expr, depth, bound),
        ) by {
            lemma_compared_tells(w, made, sides.0, sides.1, sign, letters, both, p, s, v, u);
            if is_read(letters) && (written is Eq || written is Ne) {
                lemma_same_case(l, ctx, q, w, s, left, right, depth, nocase, letters, both, bound);
            }
        }
    }
}

/// By the case that the lowering takes, the sides are equal where they are by the
/// meaning's: neither has letters to fold where the two differ, or the query writes
/// a text for which both take the same.
#[verifier::spinoff_prover]
proof fn lemma_same_case(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    left: Part,
    right: Part,
    depth: nat,
    nocase: bool,
    letters: Option<Choice<Case>>,
    both: bool,
    bound: Option<Value>,
)
    requires
        fits(l, ctx, q, w, s),
        sided(left),
        sided(right),
        known_alike(l, q, left),
        known_alike(l, q, right),
        letters_ready(l, q, left, right, depth, nocase, bound),
        is_read(letters),
        goes_between(l, letters, left, right, nocase),
        !q.totals.dom().contains(right.at),
    ensures
        ({
            let (v, u) = (meant(q, left, depth + 1, bound), meant(q, right, depth + 1, bound));
            let asked = case_of_sides(q, nocase, typing(q, left), typing(q, right));
            same(both, v, u, case_taken(letters, w.env)) == same(both, v, u, asked)
        }),
{
    hide(folded_alike);
    lemma_same_enum(l, ctx, q, w, s, left);
    lemma_same_enum(l, ctx, q, w, s, right);
    lemma_no_letters(l, ctx, q, w, s, left);
    lemma_no_letters(l, ctx, q, w, s, right);
    let (v, u) = (one(meant(q, left, depth + 1, bound)), one(meant(q, right, depth + 1, bound)));
    let (c, d) = (case_taken(letters, w.env), case_in(w.env, l.search, nocase));
    let asked = case_of_sides(q, nocase, typing(q, left), typing(q, right));
    lemma_one_is_settled(meant(q, left, depth + 1, bound));
    lemma_one_is_settled(meant(q, right, depth + 1, bound));
    assert(l.search || nocase || d is Exact);
    assert(typing(q, left) is Enum || typing(q, right) is Enum || asked == d);
    if !l.search && !nocase {
        assert(letters is None && d is Exact);
    } else if typing(q, left) is Enum || typing(q, right) is Enum {
        assert(letters is None);
        assert(asked is Exact);
    } else if letters is None && (plain_as(l, left) || plain_as(l, right)) {
        assert(letterless(v) || letterless(u));
        if v is Str && u is Str {
            assert(folded_alike(v->Str_0, c, d) || folded_alike(u->Str_0, c, d));
            reveal(folded_alike);
        }
    } else {
        assert(goes_by(letters, text_written(right), l.search, nocase));
        assert(c == d || (text_written(right) matches Some(text) && folded_alike(text, c, d)));
    }
    if let Some(text) = text_written(right) {
        if l.search || nocase {
            assert(meant(q, right, depth + 1, bound) == Value::Str(text)) by {
                reveal_with_fuel(meant, 2);
            }
        }
        if v is Str && u is Str && folded_alike(text, c, d) {
            reveal(folded_alike);
            assert((fold(c, v->Str_0) == fold(c, text)) == (fold(d, v->Str_0) == fold(d, text)));
        }
    }
}

/// What the lowering says has no letters is one of [`unlettered`] to the meaning.
pub(super) proof fn lemma_no_letters(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    part: Part,
)
    requires
        fits(l, ctx, q, w, s),
        sided(part),
        known_alike(l, q, part),
    ensures
        plain_as(l, part) ==> unlettered(l, q, part),
{
    lemma_typing_of_source(q, part);
    if let Kind::Field(path) = source_of(part).is {
        lemma_same_input(l.inputs@, l.inputs@, path.of@, 0);
        let i = input_of(l, path.of@)->0;
        assert(comes_from(l.inputs@[i].source, seen(q, l.inputs@[i].var@).from));
        lemma_input_named(l, path.of@);
        let to = |step: Raw| step_of(step);
        assert(path.steps@.map_values(to) =~= steps_of(path));
        assert(below_root(path.steps@).map_values(to) =~= rootless(steps_of(path)));
        assert(read_typing(l, path) == path_type(q, path));
    }
}

/// The operator of a sign, with the letter case of an equality.
pub(super) open spec fn op_of(sign: Sign, case: Option<Choice<Case>>) -> Op {
    match sign {
        Sign::Eq | Sign::Ne => Op::Eq(case),
        Sign::Lt => Op::Lt,
        Sign::Le => Op::Le,
        Sign::Gt => Op::Gt,
        Sign::Ge => Op::Ge,
    }
}

/// Whether a predicate is the test of two sides ([`made_as`]).
pub(super) open spec fn tests_sides(
    r: formal::Json,
    left: Term,
    right: Term,
    sign: Sign,
    case: Option<Choice<Case>>,
    both: bool,
) -> bool {
    exists|made: Seq<formal::Json>| #[trigger]
        made_as(made, left, right, sign, case, both) && made.len() == 3 && made[2] == r
}

/// How the test of two sides is made: with what it gives where a side is
/// missing, then where both are, for two enums, then negated for `!=`.
pub(super) open spec fn made_as(
    made: Seq<formal::Json>,
    left: Term,
    right: Term,
    sign: Sign,
    case: Option<Choice<Case>>,
    both: bool,
) -> bool {
    &&& compares(
        made[0],
        left.formal(),
        op_of(sign, case),
        each(seq![right]),
        missing_for(sign is Ne).formal(),
    )
    &&& adds(
        made[0],
        "both_missing"@,
        if both {
            Some(missing_for(!(sign is Ne)).formal())
        } else {
            None
        },
        made[1],
    )
    &&& adds(
        made[1],
        "negated"@,
        if sign is Ne {
            Some(formal::Json::Bool(true))
        } else {
            None
        },
        made[2],
    )
}

/// The order of two texts turned round.
proof fn lemma_texts_turned(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_turned(a.skip(1), b.skip(1));
    }
}

/// A comparison of single values is that of the same values the other way
/// round, with the sign for it.
proof fn lemma_turned(a: Value, b: Value, sign: Sign)
    requires
        single(a),
        single(b),
    ensures
        forall|enums: bool, case: Case| #[trigger]
            compared(enums, b, a, swapped(sign), case) == compared(enums, a, b, sign, case),
{
    let (x, y) = (key(one(a)), key(one(b)));
    if let (Key::Str(s), Key::Str(t)) = (x, y) {
        lemma_texts_turned(s, t);
    }
    if rank(x) == rank(y) {
        assert(keys(y, x) == turned(keys(x, y)));
    }
}

/// What a test of two sides is read as, from how it was made.
proof fn lemma_compared_options(
    made: Seq<formal::Json>,
    left: Term,
    right: Term,
    sign: Sign,
    case: Option<Choice<Case>>,
    both: bool,
    p: means::Predicate,
)
    requires
        made.len() == 3,
        made_as(made, left, right, sign, case, both),
        says(made[2], p),
    ensures
        p matches means::Predicate::Test(t) && {
            &&& says_term(left.formal(), t.test)
            &&& op_says(op_of(sign, case), t.op)
            &&& case_says(op_of(sign, case), t.case)
            &&& t.values.len() == 1
            &&& says_term(right.formal(), t.values[0])
            &&& t.matches == means::Choice::Set(Quantor::Any)
            &&& t.elements == means::Choice::Set(Elements::Any)
            &&& t.negated == means::Choice::Set(sign is Ne)
            &&& t.missing == means::Choice::Set(missing_for(sign is Ne))
            &&& t.both_missing == means::Choice::Set(missing_for((sign is Ne) != both))
            &&& t.convert is None
        },
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("test");
    reveal_strlit("op");
    reveal_strlit("values");
    reveal_strlit("missing");
    reveal_strlit("case");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("wildcards");
    reveal_strlit("dialect");
    reveal_strlit("flags");
    reveal_strlit("span");
    reveal_strlit("tokenizer");
    reveal_strlit("part");
    let missing = missing_for(sign is Ne).formal();
    lemma_plain_options(made[0], left.formal(), op_of(sign, case), each(seq![right]), missing);
    lemma_test(made[0], made[2], left.formal(), op_of(sign, case), each(seq![right]), missing, p);
    Truth::True.lemma_reads();
    Truth::False.lemma_reads();
    lemma_yes();
    let all = each(seq![right])->List_0;
    assert(all[0] == right.formal());
}

/// What a test gives that finds nothing on a side: what makes `!=` hold.
pub(super) open spec fn missing_for(negated: bool) -> Truth {
    if negated {
        Truth::True
    } else {
        Truth::False
    }
}

/// How one single value compares with another.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_compared(
    e: Env,
    own: Map<Text, Text>,
    t: means::Test,
    case: Case,
    sign: Sign,
    v: Value,
    u: Value,
)
    requires
        single(v),
        single(u),
        match sign {
            Sign::Eq | Sign::Ne => t.op is Eq,
            Sign::Lt => t.op is Lt,
            Sign::Le => t.op is Le,
            Sign::Gt => t.op is Gt,
            Sign::Ge => t.op is Ge,
        },
        taken(e, t.case) == if sign is Eq || sign is Ne {
            case
        } else {
            Case::Exact
        },
        t.convert is None,
    ensures
        ({
            let said = compare(e, own, t, one(v), one(u));
            &&& said is Unknown == (one(v) is Missing || one(u) is Missing || (!(sign is Eq) && !(
            sign is Ne) && rank(key(one(v))) != rank(key(one(u)))))
            &&& !(said is Unknown) ==> said is True == match sign {
                Sign::Eq | Sign::Ne => equal(v, u, case),
                _ => ordered(v, u, sign),
            }
        }),
{
    hide(keys);
    hide(rank);
    hide(fold);
    assert forall|t: Text| #[trigger] fold(Case::Exact, t) == t by {
        reveal(fold);
    }
    reveal(compare);
    lemma_one_is_settled(v);
    lemma_one_is_settled(u);
}

/// What a test of one single value with another says.
proof fn lemma_one_with_one(
    e: Env,
    own: Map<Text, Text>,
    t: means::Test,
    case: Case,
    negated: bool,
    both: bool,
    sign: Sign,
    v: Value,
    u: Value,
)
    requires
        single(v),
        single(u),
        negated == (sign is Ne),
        both ==> sign is Eq || sign is Ne,
        match sign {
            Sign::Eq | Sign::Ne => t.op is Eq,
            Sign::Lt => t.op is Lt,
            Sign::Le => t.op is Le,
            Sign::Gt => t.op is Gt,
            Sign::Ge => t.op is Ge,
        },
        taken(e, t.case) == if sign is Eq || sign is Ne {
            case
        } else {
            Case::Exact
        },
        t.matches == means::Choice::Set(Quantor::Any),
        t.elements == means::Choice::Set(Elements::Any),
        t.negated == means::Choice::Set(negated),
        t.missing == means::Choice::Set(missing_for(negated)),
        t.both_missing == means::Choice::Set(missing_for(negated != both)),
        t.convert is None,
    ensures
        test(e, own, t, v, seq![u]) is True == compared(both, v, u, sign, case),
{
    hide(compare);
    reveal(test);
    let against = compared_with(seq![u], Elements::Any);
    lemma_compared_alone(u);
    assert(against =~= seq![one(u)]);
    let said = compare(e, own, t, one(v), one(u));
    let of = against.map_values(|b: Value| compare(e, own, t, one(v), b));
    assert(of =~= seq![said]);
    assert(of[0] == said);
    assert(any(of) == said) by {
        assert(of.contains(said));
        assert forall|x| of.contains(x) implies x == said by {}
    }
    lemma_one_is_settled(v);
    lemma_one_is_settled(u);
    lemma_one_compared(e, own, t, case, sign, v, u);
    if one(v) is Missing && one(u) is Missing {
        assert(against[0] is Missing);
    }
}

/// The test that a comparison makes tells what the comparison of its sides'
/// values says.
pub(super) proof fn lemma_compared_tells(
    w: World,
    made: Seq<formal::Json>,
    left: Term,
    right: Term,
    sign: Sign,
    case: Option<Choice<Case>>,
    both: bool,
    p: means::Predicate,
    at: Scope,
    v: Value,
    u: Value,
)
    requires
        made.len() == 3,
        made_as(made, left, right, sign, case, both),
        says(made[2], p),
        both ==> sign is Eq || sign is Ne,
        worth(w, left, at, v),
        worth(w, right, at, u),
        single(v),
        single(u),
    ensures
        is_read(case) || !(sign is Eq || sign is Ne),
        tells(w, p, at, compared(both, v, u, sign, case_taken(case, w.env))),
{
    lemma_compared_options(made, left, right, sign, case, both, p);
    let t = p->Test_0;
    let letters = case_taken(case, w.env);
    Case::Exact.lemma_reads();
    let (e, own) = (w.env, w.module.tokenizers);
    let holds = compared(both, v, u, sign, letters);
    lemma_one_with_one(e, own, t, letters, sign is Ne, both, sign, v, u);
    assert(gives(w, t.test, at, v));
    assert(gives(w, t.values[0], at, u));
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(said)
        && (said is True <==> holds)) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(1, f);
        assert(alike(here.part(1).part(0), at));
        assert(f(0) is Ok);
        if let Ok(all) = each_of(1, f) {
            assert(f(0) == Ok::<Value, Stop>(all[0]));
            assert(all =~= seq![u]);
        }
    }
}

} // verus!

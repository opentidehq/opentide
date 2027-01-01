//! Values and tests of an expression, over one variable's input, over a join,
//! or over the groups: the connectives, the literals and the variables.
//!
//! Verus: proved in #5246
use std::slice;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Call;
use opentide_yaral::reading::{Argument as Written, Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxes::{
    box_value, lemma_box_value, lemma_grows_on, lemma_same_readable, own_told, plain_one, readable,
    readable_one, simple,
};
#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, input_grows, lemma_fits_fewer, placeholder_column, placeholder_input, proved_in,
    read_term, result_column,
};
#[cfg(verus_keep_ghost)]
use super::gathering::{call_of, group_call, group_ready, lemma_same_group};
#[cfg(verus_keep_ghost)]
use super::listed::{ITEMS, array_ready, lemma_same_array};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    boxed_as, depth_limit, exists_named, held, holds, is_boolean, leaf, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, preorder};
#[cfg(verus_keep_ghost)]
use super::words::{lemma_same_word, of_word, word_ready};
use super::{Ctx, Lowering, NEST};
#[cfg(verus_keep_ghost)]
use super::{compare, each, exists, funcs, lists, math};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, lemma_dressed_term, plainly, says, says_term, term_opens};
use crate::seal::Connective;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_constant_worth, lemma_literal_tells,
    lemma_not_tells, lemma_plain_gives, lemma_settled_gives, lemma_text_worth, lemma_truth_tells,
    second, tells, true_when, value_in, worth,
};
use crate::words::Truth;

/// The parts of a chain of `and`, or the part itself where it is none.
#[verus_spec(r =>
    ensures
        r@ == match part.is {
            Kind::And(parts) => parts@,
            _ => seq![*part],
        },
)]
pub(super) fn conjuncts_of(part: &Part) -> &[Part] {
    match &part.is {
        Kind::And(parts) => parts,
        _ => slice::from_ref(part),
    }
}

/// A field or a variable as itself, where the reader gives it as
/// [`Kind::Deep`] for being in [`opentide_yaral::reading::DEEPEST`] others: that has it alone,
/// where the query writes it. The path of an `any` can be so deep where the
/// `any` is not.
#[verus_spec(r =>
    ensures
        r.is is Field ==> fieldish(*part),
        part.is is Field ==> *r == *part,
)]
pub(super) fn itself(part: &Part) -> &Part {
    match &part.is {
        Kind::Deep(parts, _) if !parts.is_empty() => {
            let first = &parts[0];
            if first.at.start == part.at.start
                && first.at.end == part.at.end
                && matches!(first.is, Kind::Field(_) | Kind::Variable(_))
            {
                first
            } else {
                part
            }
        }
        _ => part,
    }
}

/// The pattern of a part that is a regular expression.
#[verus_spec(r =>
    ensures
        match part.is {
            Kind::Regex(pattern) => r == Some(&pattern),
            _ => r is None,
        },
)]
pub(super) fn regex_literal(part: &Part) -> Option<&String> {
    match &part.is {
        Kind::Regex(pattern) => Some(pattern),
        _ => None,
    }
}

/// Whether a part is a test by its kind.
#[verus_spec(r =>
    ensures
        r == is_boolean(part.is),
)]
const fn is_test(part: &Part) -> bool {
    matches!(
        part.is,
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Compare(..) | Kind::In(..) | Kind::Of(..)
    )
}

/// Whether the text of `part` is a constant.
#[verus_spec(r =>
    ensures
        part.is is Field ==> !r,
)]
pub(super) fn is_literal(part: &Part) -> bool {
    match &part.is {
        Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_) => true,
        // A number past what the pages have, which has no parts.
        Kind::Broken(parts) => parts.is_empty(),
        _ => false,
    }
}

verus! {

/// Whether all that has changed of a lowering is what its session was told of the query.
pub(super) open spec fn only_told(was: Lowering, is: Lowering) -> bool {
    &&& is == (Lowering { session: is.session, ..was })
    &&& is.session.source() == was.session.source()
    &&& is.session.large() == was.session.large()
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// Says of every `and`, `or` and `not` in an expression where it is and
    /// where its parts are, before anything is made of it.
    #[verus_spec(
        requires
            depth < NEST + 3,
        ensures
            only_told(*old(self), *final(self)),
        decreases NEST + 3 - depth, 0nat,
    )]
    pub(super) fn tell(&mut self, expr: &Part, depth: u32) {
        proof_decl! { let ghost was = *self; }
        proof! { assert(only_told(was, was)); }
        if depth >= NEST {
            return;
        }
        let at = expr.at;
        match &expr.is {
            Kind::And(parts) => {
                self.session
                    .connective(at, Connective::All, &places_of(parts));
                proof! { assert(only_told(was, *self)); }
                self.tell_each(parts, depth + 1);
            }
            Kind::Or(parts) => {
                self.session
                    .connective(at, Connective::Any, &places_of(parts));
                proof! { assert(only_told(was, *self)); }
                self.tell_each(parts, depth + 1);
            }
            Kind::Not(of) => {
                self.session.connective(at, Connective::Not, &[of.at]);
                proof! { assert(only_told(was, *self)); }
                self.tell(of, depth + 1);
            }
            // Parts of a call or of an `if` may hold connectives too. An
            // argument is a level below the list of arguments, and a named one
            // a level below its name and value.
            Kind::Call(call) => self.tell_arguments(&call.args, depth),
            Kind::Write(write) => self.tell_arguments(&write.args, depth),
            // The list of `any of [..]` is a level of its own.
            Kind::Of(_, parts) => self.tell_each(parts, depth + 2),
            Kind::If(parts) | Kind::Array(parts) | Kind::Broken(parts) | Kind::Deep(parts, _) => {
                self.tell_each(parts, depth + 1);
            }
            Kind::Compare(left, _, right, _) | Kind::In(left, _, right, _) => {
                self.tell(left, depth + 1);
                self.tell(right, depth + 1);
            }
            Kind::Math(first, rest) => {
                self.tell(first, depth + 1);
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= rest@.len(),
                        depth < NEST,
                        only_told(was, *self),
                    decreases rest@.len() - i,
                ))]
                while i < rest.len() {
                    self.tell(&rest[i].1, depth + 1);
                    i += 1;
                }
            }
            Kind::Minus(of) | Kind::Each(_, of) => self.tell(of, depth + 1),
            Kind::Field(_)
            | Kind::Column(..)
            | Kind::Variable(_)
            | Kind::Count(_)
            | Kind::Bound(_)
            | Kind::Word(_)
            | Kind::List(_)
            | Kind::Text(_)
            | Kind::Regex(_)
            | Kind::Int(_)
            | Kind::Real(_)
            | Kind::Duration(_)
            | Kind::Bool(_) => {}
        }
    }

    /// The same of each of some parts.
    #[verus_spec(
        requires
            depth < NEST + 3,
        ensures
            only_told(*old(self), *final(self)),
        decreases NEST + 3 - depth, 1nat,
    )]
    fn tell_each(&mut self, parts: &[Part], depth: u32) {
        proof_decl! { let ghost was = *self; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                depth < NEST + 3,
                only_told(was, *self),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            self.tell(&parts[i], depth);
            i += 1;
        }
    }

    /// The same of the values of arguments.
    #[verus_spec(
        requires
            depth < NEST,
        ensures
            only_told(*old(self), *final(self)),
        decreases NEST + 2 - depth, 2nat,
    )]
    fn tell_arguments(&mut self, args: &[Written], depth: u32) {
        proof_decl! { let ghost was = *self; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                depth < NEST,
                only_told(was, *self),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            if let Some(value) = &args[i].value {
                let below = if args[i].name.is_some() { 3 } else { 2 };
                self.tell(value, depth + below);
            }
            i += 1;
        }
    }
}

/// Where each of some parts is.
#[verus_spec(r =>
    ensures
        r@ == parts@.map_values(|part: Part| part.at),
)]
fn places_of(parts: &[Part]) -> Vec<ByteSpan> {
    let mut out: Vec<ByteSpan> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == (#[trigger] parts@[k]).at,
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        out.push(parts[i].at);
        i += 1;
    }
    proof! { assert(out@ =~= parts@.map_values(|part: Part| part.at)); }
    out
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A predicate.
    ///
    /// Proved where [`covered_truth`] holds: a literal, a field or a column, a
    /// part that is a box, and anything past [`NEST`] levels. The other parts
    /// go to the functions of their kind ([`super::compare`], [`super::lists`],
    /// [`super::funcs`], [`super::exists`], [`super::several`]). The measure is the part, then 8 for a test and 7 for
    /// a value ([`Self::value`]), so that a function that a test calls on its
    /// own part comes below it.
    #[verus_spec(r =>
        ensures
            covered_truth(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 8nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
    )]
    pub(super) fn truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        if depth >= NEST {
            return self.deep_truth(expr, ctx, depth);
        }
        // Only these parts are tests of how many there are.
        if !matches!(ctx, Ctx::Below(_) | Ctx::Where { .. })
            && matches!(
                expr.is,
                Kind::Compare(..) | Kind::Count(_) | Kind::Variable(_)
            )
        {
            if let Some(made) = self.existence(expr, ctx) {
                proof! {
                    if expr.is is Count || expr.is is Variable {
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                            fits(*self, ctx, q, w, s) && test_ready(
                                *old(self),
                                ctx,
                                q,
                                *expr,
                                depth as nat,
                            ) implies true_when(w, made, s, holds(q, *expr, depth as nat)) by {
                            assert(holds(q, *expr, depth as nat) == exists_named(q, exists::named(*expr)));
                        }
                    }
                }
                return made;
            }
        }
        match &expr.is {
            Kind::Compare(..) | Kind::In(..) | Kind::Call(_) | Kind::Of(..) => {
                let made = match &expr.is {
                    Kind::Compare(..) => self.comparison(expr, ctx, depth),
                    Kind::In(..) => self.within_list(expr, ctx, depth),
                    Kind::Call(call) => self.call_truth(expr, call, ctx, depth),
                    _ => self.of_truth(expr, ctx, depth),
                };
                let r = made.at(self.session.place(at), self.session.via());
                proof! {
                    assert forall|w: World, s: Scope, so: bool| #[trigger]
                        true_when(w, made, s, so) implies true_when(w, r, s, so) by {
                        lemma_placed_true(w, r, made, s, so);
                    }
                }
                r
            }
            Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Bool(_) => {
                self.connective_truth(expr, ctx, depth)
            }
            _ => {
                let value = self.value(expr, ctx, depth);
                proof_decl! { let ghost asked = value; }
                let made = Predicate::truth(value);
                proof_decl! { let ghost first = made; }
                let r = made.at(self.session.place(at), self.session.via());
                proof! {
                    if covered_truth(*expr, depth as nat) && proved_in(*old(self)) {
                        assert(covered_plain(*expr, depth as nat));
                        assert(covered(*expr, depth as nat));
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                            fits(*self, ctx, q, w, s) && test_ready(
                                *old(self),
                                ctx,
                                q,
                                *expr,
                                depth as nat,
                            ) implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                            if expr.is is Count || expr.is is Variable {
                                assert(exists::asks_value(*old(self), ctx, q, *expr));
                                assert(ready(*old(self), ctx, q, *expr, depth as nat));
                            }
                            let v = meant(q, *expr, depth as nat, None);
                            assert(worth(w, asked, s, v));
                            assert(holds(q, *expr, depth as nat) == (one(v) == Value::Bool(true)));
                            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                                w,
                                p,
                                s,
                                one(v) == Value::Bool(true),
                            ) by {
                                lemma_dressed(r.formal(), first.formal(), p);
                                let x = p->Truth_0;
                                lemma_truth_tells(w, x, s, v);
                            }
                        }
                    }
                }
                r
            }
        }
    }

    /// A test past [`NEST`] levels: the box of the part, asked of the part too.
    #[verus_spec(r =>
        requires
            depth >= NEST,
        ensures
            covered_truth(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof names the depth")
    )]
    fn deep_truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let term = self.boxed_deep(expr, ctx);
        proof_decl! { let ghost asked = term; }
        let made = Predicate::truth(term);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if covered_truth(*expr, depth as nat) && proved_in(*old(self)) {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(
                        *old(self),
                        ctx,
                        q,
                        *expr,
                        depth as nat,
                    ) implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    lemma_box_value(q, "yaral"@, *expr, true);
                    let v = box_value(q, "yaral"@, *expr, true);
                    assert(worth(w, asked, s, v));
                    assert(holds(q, *expr, depth as nat) == (one(v) == Value::Bool(true)));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                        w,
                        p,
                        s,
                        one(v) == Value::Bool(true),
                    ) by {
                        lemma_dressed(r.formal(), first.formal(), p);
                        let x = p->Truth_0;
                        lemma_truth_tells(w, x, s, v);
                    }
                }
            }
        }
        r
    }

    /// A value. Proved where [`covered`] holds: a literal, a read, a part that
    /// is a box, and anything past [`NEST`] levels. Under an `any` or `all`
    /// ([`Lowering::quantified`] set), whose element stands for it, that is only said
    /// of the element and of a literal.
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
            old(self).quantified matches Some((at, element)) ==> (depth < NEST ==> {
                &&& expr.is is Each && at == expr.at ==> *final(self) == *old(self) && r.formal()
                    == element.formal()
                &&& plain_literal(*expr) && at != expr.at ==> *final(self) == *old(self) && forall|
                    q: Asked,
                    w: World,
                    s: Scope,
                    bound: Option<Value>,
                |
                    #![trigger worth(w, r, s, meant(q, *expr, depth as nat, bound))]
                    q.env == w.env && old(self).profile.says().language == "yaral"@
                        && !q.totals.dom().contains(expr.at) ==> worth(
                        w,
                        r,
                        s,
                        meant(q, *expr, depth as nat, bound),
                    )
            }),
        decreases *expr, value_measure(*expr),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::collapsible_if,
            clippy::too_many_lines,
            reason = "Verus does not read let chains, and most of it is the proof"
        )
    )]
    pub(super) fn value(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Term {
        let at = expr.at;
        // `true` or `false`, also past the limit, where the test is a box.
        if is_test(expr) {
            return self.test_value(expr, ctx, depth);
        }
        if depth >= NEST {
            let r = self.boxed_deep(expr, ctx);
            proof! {
                if covered(*expr, depth as nat) && proved_in(*old(self)) {
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                        fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                            implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                        lemma_box_value(q, "yaral"@, *expr, true);
                        assert(meant(q, *expr, depth as nat, None) == boxed_as(q, "yaral"@, *expr));
                        assert(worth(w, r, s, box_value(q, "yaral"@, *expr, true)));
                    }
                }
            }
            return r;
        }
        if let Some((found, element)) = &self.quantified {
            if found.start == at.start && found.end == at.end {
                return element.again();
            }
        }
        match &expr.is {
            Kind::Text(_)
            | Kind::Regex(_)
            | Kind::Int(_)
            | Kind::Real(_)
            | Kind::Duration(_)
            | Kind::Bool(_) => {
                let r = self.literal(expr, ctx);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope, bound: Option<Value>|
                        #![trigger worth(w, r, s, meant(q, *expr, depth as nat, bound))]
                        q.env == w.env && old(self).profile.says().language == "yaral"@ && plain_literal(*expr)
                            && !q.totals.dom().contains(expr.at) implies worth(
                        w,
                        r,
                        s,
                        meant(q, *expr, depth as nat, bound),
                    ) by {
                        assert(meant(q, *expr, depth as nat, bound) == leaf(q, *expr, depth as nat, bound));
                        assert(worth(w, r, s, leaf(q, *expr, depth as nat, bound)));
                    }
                    if covered(*expr, depth as nat) && proved_in(*old(self)) {
                        lemma_still(*old(self));
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                            fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                                implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                            assert(meant(q, *expr, depth as nat, None) == leaf(
                                q,
                                *expr,
                                depth as nat,
                                None,
                            ));
                            assert(worth(w, r, s, leaf(q, *expr, depth as nat, None)));
                        }
                    }
                }
                r
            }
            Kind::Field(_) | Kind::Column(..) | Kind::Variable(_) | Kind::Count(_) => {
                let r = self.read(expr, ctx);
                proof! {
                    if covered(*expr, depth as nat) && proved_in(*old(self)) {
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                            fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                                implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                            assert(own_told(q, *expr)[0] == meant(q, *expr, depth as nat, None));
                            assert(worth(w, r, s, own_told(q, *expr)[0]));
                        }
                    }
                }
                r
            }
            Kind::Call(call) => self.call_value(expr, call, ctx, depth),
            Kind::Math(first, rest) => self.arithmetic(expr, first, rest.as_slice(), ctx, depth),
            Kind::If(parts) => self.conditional(expr, parts.as_slice(), ctx, depth),
            Kind::Minus(of) => self.negated(expr, of, ctx, depth),
            Kind::Array(items) => self.array(expr, items.as_slice(), ctx, depth),
            Kind::Bound(start) => self.bound(expr, *start),
            _ => {
                let r = self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
                proof! {
                    if covered(*expr, depth as nat) && proved_in(*old(self)) {
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                            fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                                implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                            lemma_box_value(q, "yaral"@, *expr, false);
                            assert(meant(q, *expr, depth as nat, None) == boxed_as(
                                q,
                                "yaral"@,
                                *expr,
                            ));
                            assert(worth(w, r, s, box_value(q, "yaral"@, *expr, false)));
                        }
                    }
                }
                r
            }
        }
    }

    /// `and`, `or`, `not` and `true`/`false` as a test. Every value has a zero,
    /// so `not` is two-valued: what it negates is settled.
    #[verus_spec(r =>
        requires
            depth < NEST,
            connective(*expr),
        ensures
            covered_truth(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 7nat,
    )]
    fn connective_truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        proof_decl! { let ghost of = children(*expr); }
        proof_decl! { let ghost each: Seq<Predicate>; }
        let made = match &expr.is {
            Kind::And(_) => {
                let parts = self.truths(expr, ctx, depth);
                proof! { each = parts@; }
                Predicate::all(parts)
            }
            Kind::Or(_) => {
                let parts = self.truths(expr, ctx, depth);
                proof! { each = parts@; }
                Predicate::some_of(parts)
            }
            Kind::Not(inner) => {
                proof! { lemma_child_below(*expr, 0); }
                let inner = self.truth(inner, ctx, depth + 1);
                proof! { each = seq![inner]; }
                let settled = Predicate::settle(inner);
                proof_decl! { let ghost bare = settled; }
                let settled = settled.at(self.session.place(at), self.session.via());
                proof! {
                    assert forall|p: means::Predicate| #[trigger] says(settled.formal(), p) implies (
                        p matches means::Predicate::Settle(x) && says(inner.formal(), *x)) by {
                        lemma_dressed(settled.formal(), bare.formal(), p);
                    }
                }
                Predicate::not(settled)
            }
            Kind::Bool(true) => {
                proof! { each = Seq::empty(); }
                Predicate::literal(Truth::True)
            }
            _ => {
                proof! { each = Seq::empty(); }
                Predicate::literal(Truth::False)
            }
        };
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if covered_truth(*expr, depth as nat) && proved_in(*old(self)) {
                assert forall|i: int| 0 <= i < of.len() implies covered_truth(
                    #[trigger] of[i],
                    depth as nat + 1,
                ) by {
                    lemma_child_below(*expr, i);
                }
                if expr.is is Bool {
                    lemma_still(*self);
                }
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(
                        *old(self),
                        ctx,
                        q,
                        *expr,
                        depth as nat,
                    ) implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    assert forall|i: int| 0 <= i < of.len() implies test_ready(
                        *old(self),
                        ctx,
                        q,
                        #[trigger] of[i],
                        depth as nat + 1,
                    ) by {
                        lemma_child_below(*expr, i);
                    }
                    let hold = Seq::new(of.len(), |i: int| holds(q, of[i], depth as nat + 1));
                    assert forall|i: int| 0 <= i < of.len() implies true_when(
                        w,
                        #[trigger] each[i],
                        s,
                        hold[i],
                    ) by {
                        assert(test_ready(*old(self), ctx, q, of[i], depth as nat + 1));
                        assert(holds(q, of[i], depth as nat + 1) == hold[i]);
                    }
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                        w,
                        p,
                        s,
                        holds(q, *expr, depth as nat),
                    ) by {
                        lemma_dressed(r.formal(), first.formal(), p);
                        lemma_connected(w, q, *expr, depth as nat, each, p, s, hold);
                    }
                }
            }
        }
        r
    }

    /// Each part right under `and`, `or` or `any of` as a test, in their order.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is is And || expr.is is Or || expr.is is Of,
        ensures
            r@.len() == children(*expr).len(),
            proved_in(*old(self)) && (forall|i: int|
                0 <= i < children(*expr).len() ==> covered_truth(#[trigger] children(*expr)[i], depth as nat + 1)) ==> {
                &&& grows(*old(self), *final(self))
                &&& forall|q: Asked, w: World, s: Scope, i: int|
                    #![trigger fits(*final(self), ctx, q, w, s), holds(q, children(*expr)[i], depth as nat + 1)]
                    0 <= i < children(*expr).len() && fits(*final(self), ctx, q, w, s) && test_ready(
                        *old(self),
                        ctx,
                        q,
                        children(*expr)[i],
                        depth as nat + 1,
                    ) ==> true_when(w, r@[i], s, holds(q, children(*expr)[i], depth as nat + 1))
            },
        decreases *expr, 6nat,
    )]
    pub(super) fn truths(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Vec<Predicate> {
        let (Kind::And(parts) | Kind::Or(parts) | Kind::Of(_, parts)) = &expr.is else {
            return Vec::new();
        };
        let mut made: Vec<Predicate> = Vec::with_capacity(parts.len());
        let mut i = 0;
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost all = proved_in(was) && forall|i: int|
                0 <= i < parts@.len() ==> covered_truth(#[trigger] parts@[i], below);
        }
        proof! { lemma_still(was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                below == depth as nat + 1,
                parts@ == children(*expr),
                i <= parts@.len(),
                made@.len() == i,
                all ==> proved_in(was) && forall|i: int|
                    0 <= i < parts@.len() ==> covered_truth(#[trigger] parts@[i], below),
                all ==> grows(was, *self),
                all ==> forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, parts@[k], below)]
                    0 <= k < i && fits(*self, ctx, q, w, s) && test_ready(was, ctx, q, parts@[k], below)
                        ==> true_when(w, made@[k], s, holds(q, parts@[k], below)),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            proof_decl! { let ghost (before, carried) = (*self, made@); }
            proof! { lemma_child_below(*expr, i as int); }
            let one = self.truth(&parts[i], ctx, depth + 1);
            made.push(one);
            proof! {
                if all {
                    lemma_grows_on(was, before, *self);
                    assert forall|q: Asked, w: World, s: Scope, k: int|
                        #![trigger fits(*self, ctx, q, w, s), holds(q, parts@[k], below)]
                        0 <= k < i + 1 && fits(*self, ctx, q, w, s) && test_ready(
                            was,
                            ctx,
                            q,
                            parts@[k],
                            below,
                        ) implies true_when(w, made@[k], s, holds(q, parts@[k], below)) by {
                        if k < i {
                            lemma_fits_fewer(before, *self, ctx, q, w, s);
                            assert(true_when(w, carried[k], s, holds(q, parts@[k], below)));
                        } else {
                            lemma_same_test_ready(was, before, ctx, q, parts@[k], below);
                        }
                    }
                }
            }
            i += 1;
        }
        made
    }

    /// A test as a value: `true` where it holds, `false` where it does not, also
    /// where the vendor's answer for a part of it is no value. `!a` is no
    /// value, though `not a` is one: it is a box.
    #[verus_spec(r =>
        requires
            is_boolean(expr.is),
        ensures
            covered(*expr, depth as nat) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 9nat,
    )]
    fn test_value(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Term {
        let at = expr.at;
        if matches!(expr.is, Kind::Not(_)) && self.is_bang(at) {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let of = self.truth(expr, ctx, depth);
        proof_decl! { let ghost asked = of; }
        let settled = Predicate::settle(of);
        proof_decl! { let ghost bare = settled; }
        let settled = settled.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost placed = settled; }
        let made = Term::bool(settled);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if covered(*expr, depth as nat) && proved_in(*old(self)) {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                    let so = holds(q, *expr, depth as nat);
                    assert(meant(q, *expr, depth as nat, None) == Value::Bool(so));
                    assert(true_when(w, asked, s, so));
                    assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(
                        w,
                        x,
                        s,
                        Value::Bool(so),
                    ) by {
                        let p = *x->Bool_0;
                        lemma_dressed(placed.formal(), bare.formal(), p);
                        let inner = *p->Settle_0;
                        assert(says(asked.formal(), inner));
                        lemma_settled_gives(w, inner, s, so);
                    }
                    lemma_placed_worth(w, r, first, s, Value::Bool(so));
                }
            }
        }
        r
    }

    /// Whether what the query writes here begins with `!`: the tree does not say which of
    /// `!` and `not` is written.
    #[verus_spec(r =>
        ensures
            r == (old(self.session).written_at(at).len() > 0 && old(self.session).written_at(at)[0] == '!'),
    )]
    fn is_bang(&self, at: ByteSpan) -> bool {
        let written = self.session.written(at);
        written.unicode_len() > 0 && written.get_char(0) == '!'
    }

    /// The value of a window's bound.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Field(
                if start { "window_start"@ } else { "window_end"@ },
                None,
            ),
    )]
    fn bound(&self, expr: &Part, start: bool) -> Term {
        let name = if start { "window_start" } else { "window_end" };
        let made = Term::field(name, None);
        let r = made
            .again()
            .at(self.session.place(expr.at), self.session.via());
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                == means::Term::Field(
                if start { "window_start"@ } else { "window_end"@ },
                None,
            ) by {
                lemma_dressed_term(r.formal(), made.formal(), x);
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A test nobody here lowers. Where the host answers boxes as the meaning
    /// says, it holds as the meaning's box of the part does (`box_holds`).
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, "yaral"@, *expr, false)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) ==> true_when(
                    w,
                    r,
                    s,
                    one(box_value(q, "yaral"@, *expr, false)) == Value::Bool(true),
                ),
    )]
    pub(super) fn boxed_truth(&mut self, expr: &Part, ctx: Ctx) -> Predicate {
        self.boxed_as(expr, "yaral", ctx)
    }

    /// A test nobody here lowers, whose reason has a name.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, name@, *expr, false)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) ==> true_when(
                    w,
                    r,
                    s,
                    one(box_value(q, name@, *expr, false)) == Value::Bool(true),
                ),
    )]
    pub(super) fn boxed_as(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Predicate {
        let at = expr.at;
        let term = self.boxed_term(expr, name, Why::Unsupported, ctx);
        proof_decl! { let ghost asked = term; }
        let made = Predicate::truth(term);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), box_value(q, name@, *expr, false)]
                fits(*self, ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) implies true_when(
                w,
                r,
                s,
                one(box_value(q, name@, *expr, false)) == Value::Bool(true),
            ) by {
                let v = box_value(q, name@, *expr, false);
                assert(worth(w, asked, s, v));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    s,
                    one(v) == Value::Bool(true),
                ) by {
                    lemma_dressed(r.formal(), first.formal(), p);
                    let x = p->Truth_0;
                    lemma_truth_tells(w, x, s, v);
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A literal. No page has a duration in an expression, so one here is a
    /// box.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            plain_literal(*expr) ==> *final(self) == *old(self),
            forall|q: Asked, w: World, s: Scope, depth: nat, bound: Option<Value>|
                #![trigger worth(w, r, s, leaf(q, *expr, depth, bound))]
                q.env == w.env && old(self).profile.says().language == "yaral"@ && plain_literal(
                    *expr,
                ) ==> worth(w, r, s, leaf(q, *expr, depth, bound)),
    )]
    pub(super) fn literal(&mut self, expr: &Part, ctx: Ctx) -> Term {
        // What the meaning of a literal is, is in the lemmas.
        verus_exec_expr! { { hide(leaf); } };
        let at = expr.at;
        let constant = match &expr.is {
            Kind::Text(texts) => {
                let r = self.text_of(texts.as_slice(), at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope, depth: nat, bound: Option<Value>|
                        #![trigger worth(w, r, s, leaf(q, *expr, depth, bound))]
                        q.env == w.env && self.profile.says().language == "yaral"@ && plain_literal(
                            *expr,
                        ) implies worth(w, r, s, leaf(q, *expr, depth, bound)) by {
                        lemma_text_leaf(q, *expr, *texts, depth, bound);
                        if texts@.len() == 1 {
                            assert(worth(w, r, s, Value::Str(texts@[0]@)));
                        } else {
                            assert(worth(w, r, s, taken_reading(texts@, w)));
                        }
                    }
                }
                return r;
            }
            Kind::Int(n) => Some(Constant::Int(*n)),
            Kind::Real(x) => Some(Constant::Real(*x)),
            Kind::Regex(pattern) => Some(Constant::Text(pattern.as_str().to_owned())),
            Kind::Bool(b) => Some(Constant::Bool(*b)),
            _ => None,
        };
        match constant {
            Some(constant) => {
                proof_decl! { let ghost of = constant; }
                let made = Term::constant(constant);
                proof_decl! { let ghost first = made; }
                let r = made.at(self.session.place(at), self.session.via());
                proof! {
                    assert forall|q: Asked, w: World, s: Scope, depth: nat, bound: Option<Value>|
                        #![trigger worth(w, r, s, leaf(q, *expr, depth, bound))]
                        plain_literal(*expr) implies worth(w, r, s, leaf(q, *expr, depth, bound)) by {
                        lemma_constant_leaf(q, *expr, of, depth, bound);
                        lemma_constant_worth(w, of, first, s);
                        lemma_placed_worth(w, r, first, s, leaf(q, *expr, depth, bound));
                    }
                }
                r
            }
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// A text, which is one of two where the literal has an unknown escape.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, s: Scope|
                readings@.len() == 1 ==> #[trigger] worth(w, r, s, Value::Str(readings@[0]@)),
            forall|w: World, s: Scope|
                readings@.len() == 2 && self.profile.says().language == "yaral"@ ==> #[trigger] worth(
                    w,
                    r,
                    s,
                    taken_reading(readings@, w),
                ),
    )]
    pub(super) fn text_of(&self, readings: &[String], at: ByteSpan) -> Term {
        let place = self.session.place(at);
        if readings.len() == 2 {
            let why = self.profile.unknown("string_escape");
            let short = self.placed_text(readings[0].as_str(), place);
            let long = self.placed_text(readings[1].as_str(), place);
            proof_decl! { let ghost (one, other) = (short, long); }
            let made = Term::open(&why, short, long);
            proof_decl! { let ghost first = made; }
            let r = made.at(place, self.session.via());
            proof! {
                reveal_strlit("string_escape");
                reveal_strlit("yaral");
                reveal_strlit("yaral:string_escape");
                assert forall|w: World, s: Scope|
                    self.profile.says().language == "yaral"@ implies #[trigger] worth(
                    w,
                    r,
                    s,
                    taken_reading(readings@, w),
                ) by {
                    assert(why.name() =~= "yaral:string_escape"@);
                    let n = if second(w.env, "yaral:string_escape"@) {
                        1int
                    } else {
                        0int
                    };
                    let v = Value::Str(readings@[n]@);
                    assert(v == taken_reading(readings@, w));
                    assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(
                        w,
                        x,
                        s,
                        v,
                    ) by {
                        let open = x->Open_0;
                        let of = open.candidates->0;
                        assert(term_opens(open, why, one.formal(), other.formal()));
                        let chosen = if n == 0 { one } else { other };
                        assert(says_term(chosen.formal(), of[n]));
                        lemma_plain_gives(w, of[n], s, v);
                        lemma_open_term_taken(w, open, s, v);
                    }
                    lemma_placed_worth(w, r, first, s, v);
                }
            }
            r
        } else if !readings.is_empty() {
            let r = self.placed_text(readings[0].as_str(), place);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(readings@[0]@)) by {
                    lemma_text_worth(w, r, s, readings@[0]@);
                }
            }
            r
        } else {
            self.placed_text("", place)
        }
    }

    /// A text at a place of the query.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Const(
                Value::Str(text@),
            ),
    )]
    pub(super) fn placed_text(&self, text: &str, place: ByteSpan) -> Term {
        let made = Term::text(text);
        proof_decl! { let ghost first = made; }
        let r = made.at(place, self.session.via());
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                == means::Term::Const(Value::Str(text@)) by {
                lemma_dressed_term(r.formal(), first.formal(), x);
            }
        }
        r
    }

    /// A variable that is no event: a column where it has one, else a box.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            expr.is is Variable ==> grows(*old(self), *final(self)),
            result_column(*old(self), name@, ctx) || placeholder_column(*old(self), name@, ctx) ==> {
                &&& *final(self) == *old(self)
                &&& forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*old(self), ctx, q, w, s)]
                    fits(*old(self), ctx, q, w, s) ==> worth(w, r, s, held(q, name@))
            },
        decreases *expr, 2nat,
    )]
    pub(super) fn variable(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        if self.outcomes.contains(name)
            && (matches!(ctx, Ctx::Grouped) || (self.rows && self.defined.contains_key(name)))
        {
            let made = Term::field(name, None);
            proof_decl! { let ghost first = made; }
            let r = made.at(place, self.session.via());
            proof! {
                assert(result_column(*self, name@, ctx));
                assert forall|q: Asked, w: World, s: Scope| #![trigger fits(*self, ctx, q, w, s)]
                    fits(*self, ctx, q, w, s) implies worth(w, r, s, held(q, name@)) by {
                    lemma_result_worth(*self, ctx, q, w, s, name@, first);
                    lemma_placed_worth(w, r, first, s, held(q, name@));
                }
            }
            return r;
        }
        if let Some(found) = self.placeholders.get(name) {
            if matches!(ctx, Ctx::Grouped) {
                if self.keys.contains(name) {
                    let made = Term::field(name, None);
                    proof_decl! { let ghost first = made; }
                    let r = made.at(place, self.session.via());
                    proof! {
                        assert(result_column(*self, name@, ctx));
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s)]
                            fits(*self, ctx, q, w, s) implies worth(w, r, s, held(q, name@)) by {
                            lemma_result_worth(*self, ctx, q, w, s, name@, first);
                            lemma_placed_worth(w, r, first, s, held(q, name@));
                        }
                    }
                    return r;
                }
            } else {
                let input = match ctx {
                    Ctx::Below(one) => one,
                    // Another one that has it may be joined later than this.
                    Ctx::Where { right } if has_input(found.inputs.as_slice(), right) => right,
                    Ctx::Where { .. } | Ctx::Above | Ctx::Grouped => {
                        if found.inputs.is_empty() {
                            0
                        } else {
                            found.inputs[0]
                        }
                    }
                };
                proof! { assert(input == placeholder_input(*found, ctx)); }
                proof_decl! { let ghost found_is = *found; }
                let mut column = "$ph.".to_owned();
                column.push_str(name);
                let made = self.named(input, column.as_str(), ctx);
                let r = made.again().at(place, self.session.via());
                proof! {
                    reveal_strlit("$ph.");
                    assert(column@ == "$ph."@ + name@);
                    assert forall|q: Asked, w: World, s: Scope| #![trigger fits(*self, ctx, q, w, s)]
                        fits(*self, ctx, q, w, s) && placeholder_column(*self, name@, ctx) implies worth(
                        w,
                        r,
                        s,
                        held(q, name@),
                    ) by {
                        lemma_placeholder_worth(*self, ctx, q, w, s, name@, made);
                        lemma_placed_worth(w, r, made, s, held(q, name@));
                    }
                }
                return r;
            }
        }
        self.boxed_term(expr, "yaral", Why::Unresolved, ctx)
    }
}

/// Whether an input is one of these.
#[verus_spec(r =>
    ensures
        r == inputs@.contains(input),
)]
pub(super) fn has_input(inputs: &[usize], input: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            forall|k: int| 0 <= k < i ==> inputs@[k] != input,
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        if inputs[i] == input {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// A lowering has grown into itself.
pub(super) proof fn lemma_still(l: Lowering)
    ensures
        grows(l, l),
{
    assert forall|i: int| 0 <= i < l.inputs@.len() implies input_grows(
        l.inputs@[i],
        #[trigger] l.inputs@[i],
    ) by {}
}

/// The parts that are a box by their kind: a word that stands alone, a list, a
/// deep expression, a part the reader does not know and a write. Their value is
/// the box of the part.
pub(super) open spec fn boxy(part: Part) -> bool {
    part.is is Word || part.is is List || part.is is Deep || part.is is Broken || part.is is Write
}

/// The parts that are `and`, `or`, `not`, `true` or `false`.
pub(super) open spec fn connective(part: Part) -> bool {
    part.is is And || part.is is Or || part.is is Not || part.is is Bool
}

/// The measure of [`Lowering::value`] on its own part: a test as a value makes
/// the test (8), and a test of a value makes the value.
pub(super) open spec fn value_measure(part: Part) -> nat {
    if is_boolean(part.is) {
        10
    } else {
        7
    }
}

/// Whether [`Lowering::value`] is proved of a part, `depth` levels down. A test
/// as a value is where the test is, but for `not`, which is a box where the
/// query writes `!`. Of the others the part is simple (no `any`, `all`,
/// `group`, list that a function reads whole), and past the limit it is a box,
/// else a literal, a read, a box by its kind, or one that a proof of its kind
/// says: arithmetic and `if` ([`math::covered`]), a call ([`funcs::covered`]), and an array
/// of parts that are covered ([`super::listed`]).
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 5nat,
{
    if is_boolean(part.is) {
        !(part.is is Not) && covered_truth(part, depth)
    } else {
        covered_plain(part, depth)
    }
}

/// The same of a part that is no test.
pub(super) open spec fn covered_plain(part: Part, depth: nat) -> bool
    decreases part, 3nat,
{
    ||| group_call(part) && depth < depth_limit()
    ||| simple(part) && (depth >= depth_limit() || plain_literal(part) || part.is is Field
        || part.is is Column || part.is is Variable || part.is is Count || boxy(part) || (
    math::is_math(part) && math::covered(part, depth)) || (part.is is Call && funcs::covered(
        part,
        depth,
    )) || (part.is is Array && (children(part).len() > ITEMS || forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> covered(
            #[trigger] children(part)[i],
            depth + 1,
        ))))
}

/// The same of [`Lowering::truth`]: past the limit any simple part is a box;
/// else a literal, a field, a column, a box by its kind, `and`, `or` or `not`
/// of parts that are covered, or one that a proof of its kind says: a comparison
/// ([`compare::covered`], also of the `any` or `all` of a field and a literal, which
/// is no simple part: [`compare::of_each`]), `in` ([`lists::covered`]), a call
/// ([`funcs::covered`]); `any of` parts that are covered; and `$e` and `#e`, as tests
/// of how many there are ([`exists::named_ready`] says of which).
pub(super) open spec fn covered_truth(part: Part, depth: nat) -> bool
    decreases part, 4nat,
{
    ||| compare::of_each(part) && depth + 1 < depth_limit()
    ||| depth < depth_limit() && part.is is Compare && compare::covered(part, depth)
    ||| depth < depth_limit() && part.is is In && lists::covered(part, depth)
    ||| connective(part) && depth < depth_limit() && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> covered_truth(
            #[trigger] children(part)[i],
            depth + 1,
        )
    ||| simple(part) && (depth >= depth_limit() || plain_literal(part) || part.is is Field
        || part.is is Column || boxy(part) || (part.is is Compare && compare::covered(part, depth))
        || (part.is is In && lists::covered(part, depth)) || (part.is is Call && funcs::covered(
        part,
        depth,
    )) || (part.is is Of && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> covered_truth(
            #[trigger] children(part)[i],
            depth + 1,
        )) || part.is is Variable || part.is is Count)
}

/// What the lowering `l` has to be, and what `q` has to say, for a part to have
/// the value and the test that the meaning says: nothing of the part is the
/// value of an aggregate; past the limit a box of the part is asked of what the
/// meaning tells it; a field or a column is one that a box is told plainly and
/// the lowering reads; a variable or a count is one it reads; a box by its
/// kind is asked of its reads; of the others each part in it is ready, and a
/// comparison has sides that both know alike ([`compare::sides_ready`]), or goes over
/// a list that is known ([`each::list_ready`]); and
/// `in` has a ready left side and a list with at most one value in a row
/// ([`lists::list_ready`]).
pub(super) open spec fn ready(l: Lowering, ctx: Ctx, q: Asked, part: Part, depth: nat) -> bool
    decreases part, 0nat,
{
    &&& !q.totals.dom().contains(part.at)
    &&& if depth >= depth_limit() {
        readable(l, ctx, q, part, true)
    } else {
        match part.is {
            Kind::Field(_) | Kind::Column(..) => plain_one(q, part) && readable_one(
                l,
                ctx,
                q,
                part,
            ),
            Kind::Variable(_) | Kind::Count(_) => readable_one(l, ctx, q, part),
            Kind::In(left, _, _, _) => lists::list_ready(l, q, part, depth) && ready(
                l,
                ctx,
                q,
                *left,
                depth + 1,
            ),
            _ => if compare::of_each(part) {
                each::list_ready(l, ctx, q, part, depth)
            } else if of_word(part) {
                word_ready(l, ctx, q, part)
            } else if group_call(part) {
                group_ready(l, ctx, q, call_of(part))
            } else if funcs::vendor_call(part) {
                forall|i: int|
                    0 <= i < call_of(part).args@.len() ==> funcs::argument_ready(
                        l,
                        ctx,
                        q,
                        #[trigger] call_of(part).args@[i],
                        depth + 1,
                    )
            } else if boxy(part) {
                readable(l, ctx, q, part, false)
            } else {
                compare::sides_ready(l, ctx, q, part, depth) && math::box_ready(
                    l,
                    ctx,
                    q,
                    part,
                    depth,
                ) && funcs::call_ready(l, ctx, q, part, depth) && array_ready(
                    l,
                    ctx,
                    q,
                    part,
                    depth,
                ) && exists::list_ready(l, ctx, q, part) && forall|i: int|
                    0 <= i < children(part).len() && is_smaller_than(children(part)[i], part)
                        ==> if tests_at(part, i) {
                        test_ready(l, ctx, q, #[trigger] children(part)[i], depth + 1)
                    } else {
                        ready(l, ctx, q, children(part)[i], depth + 1)
                    }
            },
        }
    }
}

/// Whether a part has the part at a place in it as a test: `and`, `or`, `not`,
/// `any of` and the first of `if`.
pub(super) open spec fn tests_at(part: Part, i: int) -> bool {
    part.is is And || part.is is Or || part.is is Not || part.is is Of || (part.is is If && i == 0)
}

/// The same of a part as a test: `$e` and `#e` there ask how many there are, and
/// not for a value ([`exists::named_ready`]).
pub(super) open spec fn test_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part, depth: nat) -> bool
    decreases part, 1nat,
{
    if depth < depth_limit() && (part.is is Variable || part.is is Count) {
        !q.totals.dom().contains(part.at) && exists::named_ready(l, ctx, q, part)
    } else {
        ready(l, ctx, q, part, depth)
    }
}

/// A part as a test is as ready in a lowering that has grown.
pub(super) proof fn lemma_same_test_ready(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
)
    requires
        grows(was, is),
    ensures
        test_ready(is, ctx, q, part, depth) == test_ready(was, ctx, q, part, depth),
    decreases part, 1nat,
{
    lemma_same_ready(was, is, ctx, q, part, depth);
    exists::lemma_same_named(was, is, ctx, q, part);
}

/// A part is as ready in a lowering that has grown.
pub(super) proof fn lemma_same_ready(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
)
    requires
        grows(was, is),
    ensures
        ready(is, ctx, q, part, depth) == ready(was, ctx, q, part, depth),
    decreases part, 0nat,
{
    hide(funcs::call_ready);
    hide(array_ready);
    lemma_same_array(was, is, ctx, q, part, depth);
    if group_call(part) {
        lemma_same_group(was, is, ctx, q, call_of(part));
    }
    lemma_same_word(was, is, ctx, q, part);
    lemma_same_readable(was, is, ctx, q, part);
    if funcs::vendor_call(part) {
        let call = call_of(part);
        assert forall|i: int| 0 <= i < call.args@.len() implies funcs::argument_ready(
            is,
            ctx,
            q,
            #[trigger] call.args@[i],
            depth + 1,
        ) == funcs::argument_ready(was, ctx, q, call.args@[i], depth + 1) by {
            funcs::lemma_same_argument(was, is, ctx, q, call.args@[i], depth + 1);
        }
    }
    compare::lemma_same_sides(was, is, ctx, q, part, depth);
    each::lemma_same_list(was, is, ctx, q, part, depth);
    funcs::lemma_same_call_ready(was, is, ctx, q, part, depth);
    if let Kind::In(left, _, _, _) = part.is {
        lemma_same_ready(was, is, ctx, q, *left, depth + 1);
        compare::lemma_same_known(was, is, q, *left);
    }
    assert forall|k: int| 0 <= k < preorder(part).len() implies readable_one(
        is,
        ctx,
        q,
        #[trigger] preorder(part)[k],
    ) == readable_one(was, ctx, q, preorder(part)[k]) by {
        lemma_same_readable(was, is, ctx, q, preorder(part)[k]);
    }
    assert forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) implies ready(
        is,
        ctx,
        q,
        #[trigger] children(part)[i],
        depth + 1,
    ) == ready(was, ctx, q, children(part)[i], depth + 1) && test_ready(
        is,
        ctx,
        q,
        children(part)[i],
        depth + 1,
    ) == test_ready(was, ctx, q, children(part)[i], depth + 1) by {
        lemma_same_ready(was, is, ctx, q, children(part)[i], depth + 1);
        lemma_same_test_ready(was, is, ctx, q, children(part)[i], depth + 1);
    }
}

/// What `and`, `or`, `not`, `true` or `false` of some tests tells is what the
/// part holds, where each test tells what the part it is of holds.
proof fn lemma_connected(
    w: World,
    q: Asked,
    part: Part,
    depth: nat,
    each: Seq<Predicate>,
    p: means::Predicate,
    s: Scope,
    hold: Seq<bool>,
)
    requires
        connective(part),
        depth < depth_limit(),
        each.len() == children(part).len(),
        hold =~= Seq::new(each.len(), |i: int| holds(q, children(part)[i], depth + 1)),
        forall|i: int| 0 <= i < each.len() ==> true_when(w, #[trigger] each[i], s, hold[i]),
        match part.is {
            Kind::And(_) => p matches means::Predicate::All(ps) && each_says(each, ps),
            Kind::Or(_) => p matches means::Predicate::Any(ps) && each_says(each, ps),
            Kind::Not(_) => p matches means::Predicate::Not(x) && (
            *x matches means::Predicate::Settle(y) && says(each[0].formal(), *y)),
            Kind::Bool(b) => p == means::Predicate::Lit(
                if b {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
            _ => false,
        },
    ensures
        tells(w, p, s, holds(q, part, depth)),
{
    match part.is {
        Kind::And(of) => {
            let ps = p->All_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                s,
                hold[i],
            ) by {
                assert(true_when(w, each[i], s, hold[i]));
            }
            lemma_all_tells(w, ps, s, hold);
            assert forall|i: int| 0 <= i < of@.len() implies holds(q, #[trigger] of@[i], depth + 1)
                == hold[i] by {}
            if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                assert(holds(q, part, depth));
            } else {
                let i = choose|i: int| 0 <= i < hold.len() && !#[trigger] hold[i];
                assert(!holds(q, of@[i], depth + 1));
            }
        },
        Kind::Or(of) => {
            let ps = p->Any_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                s,
                hold[i],
            ) by {
                assert(true_when(w, each[i], s, hold[i]));
            }
            lemma_any_tells(w, ps, s, hold);
            if exists|i: int| 0 <= i < hold.len() && hold[i] {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                assert(holds(q, of@[i], depth + 1));
            } else {
                assert forall|i: int| 0 <= i < of@.len() implies !holds(
                    q,
                    #[trigger] of@[i],
                    depth + 1,
                ) by {
                    assert(!hold[i]);
                }
                assert(!holds(q, part, depth));
            }
        },
        Kind::Not(of) => {
            assert(true_when(w, each[0], s, hold[0]));
            assert(children(part)[0] == *of);
            let settled = *p->Not_0;
            lemma_not_tells(w, *settled->Settle_0, s, hold[0]);
            assert(hold[0] == holds(q, *of, depth + 1));
            assert(holds(q, part, depth) == !hold[0]);
        },
        Kind::Bool(b) => {
            lemma_literal_tells(w, p->Lit_0, s);
            assert(leaf(q, part, depth, None) == Value::Bool(b));
            assert(one(Value::Bool(b)) == Value::Bool(b));
            assert(holds(q, part, depth) == b);
        },
        _ => {},
    }
}

/// What a function that makes the value of a part gives: the lowering has
/// grown, and where the part is not under an `any` or `all`, the term is worth
/// the meaning's value, on every row the lowering fits.
pub(super) open spec fn gives_value(
    was: Lowering,
    is: Lowering,
    r: Term,
    part: Part,
    ctx: Ctx,
    depth: nat,
) -> bool {
    proved_in(was) ==> {
        &&& grows(was, is)
        &&& plainly(r.formal())
        &&& forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
            fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) ==> worth(
                w,
                r,
                s,
                meant(q, part, depth, None),
            )
    }
}

/// The same of a test: it holds as the meaning says.
pub(super) open spec fn gives_truth(
    was: Lowering,
    is: Lowering,
    r: Predicate,
    part: Part,
    ctx: Ctx,
    depth: nat,
) -> bool {
    proved_in(was) ==> {
        &&& grows(was, is)
        &&& forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), holds(q, part, depth)]
            fits(is, ctx, q, w, s) && test_ready(was, ctx, q, part, depth) ==> true_when(
                w,
                r,
                s,
                holds(q, part, depth),
            )
    }
}

/// Whether a part is a field, or one that the reader gives as a part too deep
/// ([`Kind::Deep`]) that is the field alone.
pub(super) open spec fn fieldish(part: Part) -> bool {
    ||| part.is is Field
    ||| part.is matches Kind::Deep(parts, _) && parts@.len() > 0 && parts@[0].at == part.at
        && parts@[0].is is Field
}

/// The one of two readings of a text that the environment takes.
pub(super) open spec fn taken_reading(readings: Seq<String>, w: World) -> Value {
    Value::Str(
        readings[if second(w.env, "yaral:string_escape"@) {
            1int
        } else {
            0int
        }]@,
    )
}

/// Whether a part is a literal whose value the module writes as the meaning
/// says it: no duration, and a text with one or two readings.
pub(super) open spec fn plain_literal(part: Part) -> bool {
    match part.is {
        Kind::Text(texts) => texts@.len() == 1 || texts@.len() == 2,
        Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) | Kind::Bool(_) => true,
        _ => false,
    }
}

/// The meaning of a literal that is no text is the constant written for it.
proof fn lemma_constant_leaf(q: Asked, part: Part, of: Constant, depth: nat, bound: Option<Value>)
    requires
        plain_literal(part),
        match part.is {
            Kind::Regex(pattern) => of matches Constant::Text(text) && text@ == pattern@,
            Kind::Int(n) => of == Constant::Int(n),
            Kind::Real(x) => of == Constant::Real(x),
            Kind::Bool(b) => of == Constant::Bool(b),
            _ => false,
        },
    ensures
        value_in(of) == Some(leaf(q, part, depth, bound)),
{
}

/// The meaning of a text is one of its readings.
proof fn lemma_text_leaf(q: Asked, part: Part, texts: Vec<String>, depth: nat, bound: Option<Value>)
    requires
        part.is == Kind::Text(texts),
        texts@.len() == 1 || texts@.len() == 2,
    ensures
        leaf(q, part, depth, bound) == if texts@.len() == 1 {
            Value::Str(texts@[0]@)
        } else {
            Value::Str(
                texts@[if second(q.env, "yaral:string_escape"@) {
                    1int
                } else {
                    0int
                }]@,
            )
        },
{
}

/// A term at its place is worth what the term is.
pub(super) proof fn lemma_placed_worth(w: World, placed: Term, of: Term, at: Scope, v: Value)
    requires
        dressed(placed.formal(), of.formal()),
        plainly(of.formal()),
        worth(w, of, at, v),
    ensures
        worth(w, placed, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_dressed_term(placed.formal(), of.formal(), x);
    }
}

/// The same of a predicate.
pub(super) proof fn lemma_placed_true(
    w: World,
    placed: Predicate,
    of: Predicate,
    at: Scope,
    holds: bool,
)
    requires
        dressed(placed.formal(), of.formal()),
        true_when(w, of, at, holds),
    ensures
        true_when(w, placed, at, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(placed.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_dressed(placed.formal(), of.formal(), p);
    }
}

/// An outcome or a key that is read by its name is worth what is held.
proof fn lemma_result_worth(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    of: Term,
)
    requires
        fits(l, ctx, q, w, s),
        result_column(l, name, ctx),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        worth(w, of, s, held(q, name)),
{
    assert(gives(w, means::Term::Field(name, None), s, held(q, name)));
}

/// The column of a placeholder is worth what is held.
proof fn lemma_placeholder_worth(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    of: Term,
)
    requires
        fits(l, ctx, q, w, s),
        placeholder_column(l, name, ctx),
        reads(
            of,
            read_term(l, placeholder_input(l.placeholders.at(name)->0, ctx), "$ph."@ + name, ctx),
        ),
    ensures
        worth(w, of, s, held(q, name)),
{
}

} // verus!

#[cfg(test)]
mod tests {
    /// The module of a rule, as JSON text with no spaces.
    fn module(rule: &str) -> String {
        super::super::lower(rule).expect("lowered").module.write()
    }

    /// A condition `$e and` a chain of `not`s around a field.
    fn nested(nots: usize) -> String {
        format!(
            "rule r {{ events: $e.metadata.event_type = \"A\" condition: $e and {}$e.principal.port }}",
            "not ".repeat(nots)
        )
    }

    #[test]
    fn a_field_as_a_test_at_the_last_level_is_read_and_not_boxed() {
        // `and` is at level 0 and each `not` one more: the field is at level 9,
        // which the limit of 10 leaves.
        let made = module(&nested(8));
        assert!(!made.contains("\"box\""), "{made}");
        assert!(made.contains("\"field\":\"principal.port\""), "{made}");
    }

    #[test]
    fn a_test_as_a_value_is_no_deeper_than_it_is_written() {
        // A test that is the side of a comparison is at its own level, not one below: with
        // seven `not` around the comparison it is within the limit.
        let rule = |nots: usize| {
            format!(
                "rule r {{ events: $e.principal.port > 1 and {} \
                 (($e.principal.port = 1) = true) condition: $e }}",
                "not ".repeat(nots)
            )
        };
        let boxed: Vec<usize> = (0..10)
            .filter(|n| module(&rule(*n)).contains("\"box\""))
            .collect();
        assert_eq!(boxed, [8, 9]);
    }

    #[test]
    fn a_test_as_a_value_is_settled_and_so_true_or_false() {
        // The vendor may answer a box with no value: the test does not hold then, and as a value
        // it is `false`, not missing. `any of` is a test as the others are.
        for test in [
            "not unknown.f($e.principal.port)",
            "(1 = 2 or unknown.f(3))",
        ] {
            let made = module(&format!(
                "rule r {{ events: $e.metadata.event_type = \"A\" $e.principal.ip = $ip \
                 match: $ip over 1h outcome: $x = max(if({test}, 1, 0)) $y = max({test}) \
                 condition: $e }}"
            ));
            assert!(made.contains("{\"bool\":{\"settle\":"), "{made}");
            assert!(!made.contains("{\"bool\":{\"any\":"), "{made}");
            assert!(!made.contains("{\"bool\":{\"not\":"), "{made}");
        }
    }

    #[test]
    fn a_field_as_a_test_past_the_limit_is_a_box() {
        let made = module(&nested(9));
        assert_eq!(made.matches("\"box\":\"yaral\"").count(), 1, "{made}");
    }

    #[test]
    fn the_parts_that_are_proved_later_lower_to_what_they_did() {
        let made = module(
            "rule r { events: $e.principal.port + 1 = 2 and $e.principal.hostname in %hosts \
             and strings.to_lower($e.principal.hostname) = \"x\" \
             and if($e.principal.port > 1, 1, 2) = 1 condition: $e }",
        );
        assert!(!made.contains("\"box\""), "{made}");
        // arithmetic, a reference list, a call and `if`
        assert_eq!(made.matches("\"call\":\"add\"").count(), 1, "{made}");
        assert_eq!(made.matches("\"node\":\"reference\"").count(), 1, "{made}");
        assert_eq!(made.matches("\"call\":\"lower\"").count(), 1, "{made}");
        assert_eq!(made.matches("\"choose\"").count(), 1, "{made}");
        // two event variables as tests
        let any = module(
            "rule r { events: $e.metadata.event_type = \"A\" $f.metadata.event_type = \"B\" \
             $e.principal.hostname = $f.principal.hostname condition: $e and $f }",
        );
        assert!(!any.contains("\"box\""), "{any}");
    }
}

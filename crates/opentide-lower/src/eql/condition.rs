//! EQL's conditions and the values they compare.
//!
//! Elasticsearch answers a condition in one of two ways. Where it compares a
//! field with a literal it asks the index, and a missing value is no match. Where
//! it computes something it runs a script on each value the fields have, one of
//! which has to match. Either way the answer is true or false, and `not` turns it
//! around.
//!
//! An optional field (`?user.id`) that no index has is `null` when the query is
//! planned, and most comparisons of it leave neither true nor false: [`Cond`].
//!
//! Verus: pending #5241

mod asked;
#[cfg(verus_keep_ghost)]
pub(super) mod chain;
mod columns;
mod connected;
mod merged;
mod planned;
mod script;
mod shape;

#[cfg(test)]
use self::merged::copy_of;
#[cfg(verus_keep_ghost)]
pub(super) use self::planned::lemma_literal_shape;
pub(super) use self::planned::{Settled, compared_literals, settled};
pub(super) use self::shape::{fields_in, literal_of};
#[cfg(test)]
use crate::esql::value::Ty;

use self::connected::{Cond, all};
#[cfg(verus_keep_ghost)]
use self::connected::{answers, lemma_is, lemma_placed, lemma_settled};
use self::merged::Merged;
use self::planned::{Part, Planned, holds_of, numbers_in_order, real};
#[cfg(verus_keep_ghost)]
use self::planned::{
    answers_of, knows, lemma_and_planned, lemma_lowered_parts, lemma_not_planned, lemma_or_planned,
    lemma_planned, lowered_as, planned, plans_of, settles,
};
#[cfg(verus_keep_ghost)]
use self::shape::any_mapped;
use self::shape::{
    Nulls, all_texts, any_text, calculation, constant, has_null, is_arithmetic, is_condition,
    is_field, is_minus_zero, is_null, is_one_text, is_remainder, literals_of, nulls_in,
    reads_a_field, reads_a_sure_field, texts_but_null, without_plus, written,
};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, selects, source_at};
use crate::eql::value::{Literal, decimal};
use crate::form::{Constant, Op, Predicate, Term};
use crate::index::{any_of, pure_of_event, test};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term, plainly, says, says_term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{
    argument_gives, asks_of_event, each_worth, gives, lemma_box_gives, lemma_plain_gives,
    lemma_truth_tells, of_event, tells, true_when, worth,
};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use crate::{made, told};
use opentide_core::ByteSpan;
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value as MeansValue, column, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

/// What a condition computes with, gathered while it is read.
#[verus_verify]
#[derive(Default)]
pub(super) struct Reads {
    /// What a script goes through: the column of each field, one for each time
    /// it names one (`n - n` takes two values of `n`), and what it has come to
    /// in a long run. `None` where the index is asked instead.
    pub(super) script: Option<Vec<Bound>>,
    /// The optional fields.
    pub(super) optional: Vec<String>,
    /// Whether it reads another field.
    pub(super) sure: bool,
    /// Whether which of the two zeros a number is matters.
    pub(super) signs: bool,
    /// Whether what is read now is a place of `substring` or `indexOf`.
    pub(super) places: bool,
}

/// What a script gives a name of its own.
#[verus_verify]
pub(super) enum Bound {
    /// Each value of a column.
    Value(String),
    /// The same, and once without one where the column has none.
    OrNull(String),
    /// What a run has come to.
    SoFar(Term),
}

/// A side of a comparison: an expression, or the first steps of a run.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) enum Left<'e> {
    One(&'e Expr),
    Run(&'e Expr, &'e [(Calc, Expr)]),
}

/// One query's conditions at work.
#[verus_verify]
pub(super) struct Lower<'q> {
    /// What the query writes of the part that is asked.
    pub(super) asking: ByteSpan,
    /// The draft.
    pub(super) s: Session<'q>,
    /// The query.
    pub(super) source: &'q str,
    /// Whether every index holds documents of ECS.
    pub(super) ecs: bool,
    pub(super) reads: Reads,
    /// Whether an `or` is in the condition, and what is compared in it more than once.
    pub(super) merged: Merged,
    /// The key of a step, and that of the step whose condition is asked of it too.
    pub(super) renamed: Option<(String, String)>,
}

/// The name of the value of the `n`th field a script goes through.
#[verus_spec(r =>
    requires
        n < usize::MAX,
    ensures
        r@ == chain::name_of(n as int),
)]
pub(super) fn element(n: usize) -> String {
    let mut name = "v".to_owned();
    decimal(n as u64 + 1, &mut name);
    proof! {
        reveal_strlit("v");
        assert(name@ =~= chain::name_of(n as int));
    }
    name
}

/// What a script answers: a `some` over each thing it goes through, the first of
/// them outermost, and settled.
#[verus_spec(r => ensures chain::ended(bounds@, r, holds))]
fn through(bounds: &[Bound], holds: Predicate) -> Predicate {
    proof_decl! { let ghost last = holds; }
    let mut holds = holds;
    let mut n = bounds.len();
    proof! { chain::lemma_answered_last(bounds@, last); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= bounds@.len(),
            chain::carried(bounds@, n as int, holds, last),
        decreases n,
    ))]
    while n > 0 {
        n -= 1;
        let of = list_of(&bounds[n]);
        let name = element(n);
        proof_decl! { let ghost (rest, list) = (holds, of); }
        holds = Predicate::some(of, &name, holds);
        proof! { chain::lemma_carried_step(bounds@, n as int, list, name@, rest, holds, last); }
    }
    proof_decl! { let ghost all = holds; }
    if !bounds.is_empty() {
        holds = Predicate::settle(holds);
    }
    proof! {
        chain::lemma_ended(bounds@, all, holds, last);
    }
    holds
}

/// What a script goes through for one name.
#[verus_spec(r =>
    ensures
        chain::goes_through(*bound, r),
)]
fn list_of(bound: &Bound) -> Term {
    match bound {
        Bound::Value(column) => {
            let r = Term::field(column, None);
            proof! { assert(chain::goes_through(*bound, r)); }
            r
        }
        Bound::OrNull(column) => {
            let field = Term::field(column, None);
            let there = Predicate::present(Term::field(column, None));
            let one = Term::constant(Constant::Bool(true));
            proof_decl! { let ghost (when, then, otherwise) = (there, field, one); }
            let r = Term::choose(vec![(there, field)], Some(one));
            proof! {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies chain::or_true(x, column@) by {
                    let cases = x->Choose_0;
                    assert(says(when.formal(), cases[0].0) && says_term(then.formal(), cases[0].1));
                    assert(cases[0].1 == means::Term::Field(column@, None));
                }
                assert(chain::goes_through(*bound, r));
            }
            r
        }
        Bound::SoFar(term) => {
            let args = vec![term.again()];
            proof_decl! { let ghost given = args@; }
            let r = plain_call("list", args);
            proof! {
                reveal_strlit("list");
                reveal_strlit("join");
                reveal_strlit("size");
                reveal_strlit("split");
                assert("list"@ != "join"@) by { assert("list"@[0] != "join"@[0]); }
                assert("list"@ != "size"@) by { assert("list"@[0] != "size"@[0]); }
                assert(given =~= seq![given[0]]);
                assert(made::each(given)->List_0 =~= made::each(seq![*term])->List_0);
                assert(crate::called::made_call(r, means::Function::List, given));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == means::Function::List && made::terms_say(made::each(seq![*term]), xs)) by {}
                assert(chain::goes_through(*bound, r));
            }
            r
        }
    }
}

/// The sign that says the same with the sides turned around.
#[verus_spec(r => ensures r == meaning::conditions::mirrored(sign))]
pub(super) const fn mirrored(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        same => same,
    }
}

#[verus_spec(r => ensures r == truth_of(is))]
const fn truth(is: bool) -> Truth {
    if is { Truth::True } else { Truth::False }
}

/// An operator as the query writes it, for a box.
#[verus_spec(r => ensures r@ == meaning::conditions::text_of_sign(sign))]
const fn sign_text(sign: Sign) -> &'static str {
    match sign {
        Sign::Eq => "==",
        Sign::Ne => "!=",
        Sign::Lt => "<",
        Sign::Le => "<=",
        Sign::Gt => ">",
        Sign::Ge => ">=",
    }
}

verus! {

/// The keys that stand in another's place, as the meaning has them.
pub(super) open(super) spec fn renamed(of: Option<(String, String)>) -> Seq<
    (Seq<char>, Seq<char>),
> {
    match of {
        Some((from, to)) => seq![(from@, to@)],
        None => Seq::empty(),
    }
}

/// What a condition is asked of where a module reads this row.
pub(super) open(super) spec fn asked_of(
    w: World,
    ecs: bool,
    query: Seq<char>,
    renamed: Seq<(Seq<char>, Seq<char>)>,
    row: Record,
) -> Asked {
    Asked { env: w.env, own: w.module.tokenizers, now: w.run.now, ecs, query, renamed, row }
}

impl Lower<'_> {
    /// Whether every index holds documents of ECS.
    pub(super) open(super) spec fn of_ecs(self) -> bool {
        self.ecs
    }

    /// Whether a condition is asked of what the module reads in a place of it.
    pub(super) open(super) spec fn fits(self, q: Asked, w: World, at: Scope) -> bool {
        &&& admits(w.module, w.env)
        &&& q == asked_of(w, self.of_ecs(), self.source@, renamed(self.renamed), at.row)
    }

    /// Whether it lowers the same query as another, in the same way.
    pub(super) open(super) spec fn goes_on(self, of: Self) -> bool {
        &&& self.of_ecs() == of.of_ecs()
        &&& self.source == of.source
        &&& self.renamed == of.renamed
        &&& self.s.named() == of.s.named()
        &&& self.s.alone() == of.s.alone()
        &&& self.s.cuts() == of.s.cuts()
        &&& self.s.call() == of.s.call()
        &&& self.s.follows() == of.s.follows()
    }
}

} // verus!

#[verus_verify]
impl<'q> Lower<'q> {
    /// One for a query.
    #[verus_spec(r =>
        ensures
            r.of_ecs() == ecs,
            r.source == source,
            r.renamed is None,
            r.s == s,
    )]
    pub(super) fn new(s: Session<'q>, source: &'q str, ecs: bool) -> Self {
        Self {
            asking: ByteSpan { start: 0, end: 0 },
            s,
            source,
            ecs,
            reads: Reads::default(),
            merged: Merged::default(),
            renamed: None,
        }
    }

    /// The text of an expression.
    // unproved(library): it cuts the text at bytes, which the parser gave
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == source_at(self.source@, node.at))]
    pub(super) fn text(&self, node: &Expr) -> &'q str {
        let at = node.at;
        self.source.get(at.start..at.end).unwrap_or_default()
    }
}

#[verus_verify]
impl Lower<'_> {
    /// Begins a condition the index is asked, or one a script computes from each
    /// combination of the values its fields have.
    #[verus_spec(
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).s == old(self).s,
            final(self).merged == old(self).merged,
            final(self).reads.script is Some == script,
            script ==> final(self).reads.script->0@.len() == 0,
            final(self).reads.optional@.len() == 0,
            !final(self).reads.sure,
            !final(self).reads.signs,
            !final(self).reads.places,
    )]
    pub(super) fn start(&mut self, script: bool) {
        self.reads = Reads {
            script: if script { Some(Vec::new()) } else { None },
            optional: Vec::new(),
            sure: false,
            signs: false,
            places: false,
        };
    }

    /// Ends it, as what `holds` of what it read. `nothing` says that it has no
    /// answer where every field it reads is optional and without a mapping.
    ///
    /// With a script, `holds` is said of the names it goes through, and the
    /// answer is that some values of its fields are so ([`chain::answers`]).
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).s == old(self).s,
            final(self).merged == old(self).merged,
            r.safe,
            r.has is Some <==> nothing && !old(self).reads.sure && old(self).reads.optional@.len()
                > 0,
            r.has matches Some(has) ==> forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    has,
                    at,
                    any_mapped(q, old(self).reads.optional@),
                ),
            old(self).reads.script is None ==> r.holds == holds,
            old(self).reads.script matches Some(bounds) ==> chain::ended(bounds@, r.holds, holds),
    )]
    fn answered(&mut self, holds: Predicate, nothing: bool) -> Cond {
        let mut reads = Reads {
            script: None,
            optional: Vec::new(),
            sure: false,
            signs: false,
            places: false,
        };
        std::mem::swap(&mut self.reads, &mut reads);
        let holds = match reads.script {
            Some(bounds) => through(&bounds, holds),
            None => holds,
        };
        let has = if nothing && !reads.sure && !reads.optional.is_empty() {
            Some(self.mapped(reads.optional.as_slice()))
        } else {
            None
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies self.fits(q, w, at) by {}
        }
        Cond {
            holds,
            has,
            safe: true,
        }
    }
}

impl Lower<'_> {
    /// The letter case of a text beside an operator that ignores it. The index
    /// folds ASCII only, a script every letter; a pattern folds ASCII in both.
    // unproved(pending #5241)
    pub(super) fn folds(&self) -> Case {
        if self.reads.script.is_some() {
            Case::Simple
        } else {
            Case::Ascii
        }
    }
}

#[verus_verify]
impl Lower<'_> {
    /// The condition of a `where`, as what it selects.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger old(self).fits(q, w, at), says(r.formal(), p)]
                old(self).fits(q, w, at) && says(r.formal(), p) ==> tells(w, p, at, selects(q, *node)),
    )]
    pub(super) fn filter(&mut self, node: &Expr) -> Predicate {
        self.merged = Merged::of(node);
        let cond = self.condition(node);
        proof_decl! { let ghost was = cond; }
        let r = cond.selects();
        proof! {
            assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger old(self).fits(q, w, at), says(r.formal(), p)]
                old(self).fits(q, w, at) && says(r.formal(), p) implies tells(w, p, at, selects(q, *node)) by {
                assert(answers(w, was, at, meaning::conditions::answer(q, *node, *node)));
                assert(true_when(w, r, at, selects(q, *node)));
            }
        }
        r
    }

    #[verus_spec(r => ensures dressed(r.formal(), of.formal()))]
    pub(super) fn placed(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.s.place(at), self.s.via())
    }

    /// A condition, as it stands in the whole one.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, *node)),
    )]
    pub(super) fn condition(&mut self, node: &Expr) -> Cond {
        let part = self.part(node);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, part.cond, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    implies answers(w, part.cond, at, meaning::conditions::answer(q, whole, *node)) by {
                assert(lowered_as(w, part, at, q, whole, *node));
            }
        }
        part.cond
    }

    /// A condition, what is known of it when the query is planned, and whether it
    /// is the same for every event.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            settles(*node, r.mark),
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger lowered_as(w, r, at, q, whole, *node)]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> lowered_as(w, r, at, q, whole, *node),
        decreases node, 1nat,
    )]
    fn part(&mut self, node: &Expr) -> Part {
        let mark = settled(node);
        let (cond, known) = match &node.says {
            Says::And(parts) => {
                proof! { assert(parts_of(*node) == parts@); }
                proof_with! { Ghost(*node) }
                let lowered = self.parts(parts);
                let both = all(&lowered);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies {
                            &&& #[trigger] answers(w, both.0, at, meaning::conditions::answer(q, whole, *node))
                            &&& knows(w, both.1, at, planned(q, whole, *node, true), planned(q, whole, *node, false))
                        } by {
                        let a = answers_of(q, whole, parts@);
                        let yes = plans_of(q, whole, parts@, true);
                        let no = plans_of(q, whole, parts@, false);
                        lemma_lowered_parts(w, lowered@, at, q, whole, parts@);
                        lemma_and_planned(q, whole, *node);
                    }
                }
                both
            }
            Says::Or(parts) => {
                proof! { assert(parts_of(*node) == parts@); }
                proof_with! { Ghost(*node) }
                let lowered = self.parts(parts);
                let both = self.either(&lowered, parts);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies {
                            &&& #[trigger] answers(w, both.0, at, meaning::conditions::answer(q, whole, *node))
                            &&& knows(w, both.1, at, planned(q, whole, *node, true), planned(q, whole, *node, false))
                        } by {
                        let a = answers_of(q, whole, parts@);
                        let yes = plans_of(q, whole, parts@, true);
                        let no = plans_of(q, whole, parts@, false);
                        lemma_lowered_parts(w, lowered@, at, q, whole, parts@);
                        lemma_or_planned(q, whole, *node);
                    }
                }
                both
            }
            Says::Not(of) => {
                proof! { assert(is_smaller_than(*of, *node)); }
                let under = self.part(of);
                proof_decl! { let ghost was = under; }
                let cond = Self::turned(under.cond, true);
                let known = Planned {
                    holds: under.known.fails,
                    fails: under.known.holds,
                };
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies {
                            &&& #[trigger] answers(w, cond, at, meaning::conditions::answer(q, whole, *node))
                            &&& knows(w, known, at, planned(q, whole, *node, true), planned(q, whole, *node, false))
                        } by {
                        assert(lowered_as(w, was, at, q, whole, **of));
                        lemma_not_planned(q, whole, *node, **of);
                        assert(answers(w, was.cond, at, meaning::conditions::answer(q, whole, **of)));
                    }
                }
                (cond, known)
            }
            _ => {
                let cond = self.leaf(node);
                let known = self.known(node, &cond, mark);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies {
                            &&& #[trigger] answers(w, cond, at, meaning::conditions::answer(q, whole, *node))
                            &&& knows(w, known, at, planned(q, whole, *node, true), planned(q, whole, *node, false))
                        } by {
                        assert(self.fits(q, w, at));
                    }
                }
                (cond, known)
            }
        };
        proof_decl! { let ghost unplaced = cond; }
        let cond = Cond {
            holds: self.placed(cond.holds, node.at),
            ..cond
        };
        let r = Part { cond, known, mark };
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger lowered_as(w, r, at, q, whole, *node)]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    implies lowered_as(w, r, at, q, whole, *node) by {
                let a = meaning::conditions::answer(q, whole, *node);
                assert(answers(w, unplaced, at, a));
                lemma_placed(w, unplaced, r.cond, at, a);
                lemma_planned(q, whole, *node, mark);
            }
        }
        r
    }

    /// The parts of a connective, each lowered.
    #[verus_spec(r =>
        with Ghost(node): Ghost<Expr>
        requires
            parts@ == parts_of(node),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            r@.len() == parts@.len(),
            forall|i: int| 0 <= i < r@.len() ==> settles(parts@[i], (#[trigger] r@[i]).mark),
            forall|q: Asked, w: World, at: Scope, whole: Expr, i: int|
                #![trigger lowered_as(w, r@[i], at, q, whole, parts@[i])]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) && 0 <= i < r@.len()
                    ==> lowered_as(w, r@[i], at, q, whole, parts@[i]),
        decreases node, 0nat,
    )]
    fn parts(&mut self, parts: &[Expr]) -> Vec<Part> {
        let mut all: Vec<Part> = Vec::new();
        proof! { lemma_parts_smaller(node); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@ == parts_of(node),
                forall|i: int| 0 <= i < parts_of(node).len() ==> is_smaller_than(#[trigger] parts_of(node)[i], node),
                self.goes_on(*old(self)),
                self.merged == old(self).merged,
                all@.len() == n,
                forall|i: int| 0 <= i < n ==> settles(parts@[i], (#[trigger] all@[i]).mark),
                forall|q: Asked, w: World, at: Scope, whole: Expr, i: int|
                    #![trigger lowered_as(w, all@[i], at, q, whole, parts@[i])]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole) && 0 <= i < n
                        ==> lowered_as(w, all@[i], at, q, whole, parts@[i]),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            proof! { assert(is_smaller_than(parts_of(node)[n as int], node)); }
            proof_decl! { let ghost (before, mid) = (all@, *self); }
            let part = self.part(&parts[n]);
            all.push(part);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr, i: int|
                    #![trigger lowered_as(w, all@[i], at, q, whole, parts@[i])]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole) && 0 <= i < n + 1
                        implies lowered_as(w, all@[i], at, q, whole, parts@[i]) by {
                    if i < n {
                        assert(all@[i] == before[i]);
                        assert(lowered_as(w, before[i], at, q, whole, parts@[i]));
                    } else {
                        assert(mid.fits(q, w, at));
                        assert(all@[i] == part);
                    }
                }
            }
            n += 1;
        }
        all
    }

    /// A condition without connectives.
    #[verus_spec(r =>
        requires
            !(node.says is And || node.says is Or || node.says is Not),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, *node)),
    )]
    fn leaf(&mut self, node: &Expr) -> Cond {
        self.asking = node.at;
        match &node.says {
            Says::Compare(left, sign, right) => self.comparison(left, *sign, right),
            Says::Among {
                of,
                negated,
                how,
                values,
            } => self.predicate(of, *negated, *how, values),
            Says::Call { name, folded, args } => self.called(name, *folded, args),
            Says::Bool(is) => {
                let r = Cond::sure(Predicate::literal(truth(*is)));
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                            implies answers(w, r, at, meaning::conditions::answer(q, whole, *node)) by {
                        lemma_is(w, r.holds, at, *is);
                    }
                }
                r
            }
            Says::Null => Cond::none(),
            Says::Field { .. } => self.field_holds(node),
            _ => {
                let r = Cond::sure(self.unread(node));
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                            implies answers(w, r, at, meaning::conditions::answer(q, whole, *node)) by {
                        assert(self.fits(q, w, at));
                        assert(true_when(w, r.holds, at, one(meaning::unread(q, node.at)) == MeansValue::Bool(true)));
                    }
                }
                r
            }
        }
    }

    /// A field as a condition.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            node.says is Field,
            old(self).asking == node.at,
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, *node)),
    )]
    fn field_holds(&mut self, node: &Expr) -> Cond {
        self.start(false);
        let of = self.value(node).term;
        let holds = test(of, Op::Eq(None), vec![Literal::Bool(true).term()]);
        self.answered(holds, true)
    }

    /// A condition that is not read, as a box where it is written: what is in
    /// it is in the box.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> true_when(w, r, at, one(meaning::unread(q, node.at)) == MeansValue::Bool(true)),
    )]
    fn unread(&self, node: &Expr) -> Predicate {
        let value = self.unread_value(node);
        proof_decl! { let ghost bare = value; }
        let of = value.at(self.s.place(node.at), self.s.via());
        proof_decl! { let ghost placed = of; }
        let truth = Predicate::truth(of);
        proof_decl! { let ghost truth_is = truth; }
        let r = Predicate::settle(truth);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies true_when(w, r, at, one(meaning::unread(q, node.at)) == MeansValue::Bool(true)) by {
                let v = meaning::unread(q, node.at);
                assert(worth(w, bare, at, v));
                lemma_placed_worth(w, placed, bare, at, v);
                lemma_truth_of(w, truth_is, placed, at, v);
                lemma_settled(w, r, truth_is, at, one(v) == MeansValue::Bool(true));
            }
        }
        r
    }

    /// What only Elasticsearch says of an event: a box of that name, given the event, its
    /// time, which is no column of it by its name, what the query writes, and each key that
    /// stands in another's place. The same of these is the same answer.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> worth(w, r, at, told::answer(q.env, name@, meaning::given(q, written_as_values(written)))),
    )]
    pub(super) fn asked_of_event(&self, name: &str, written: Option<&str>) -> Term {
        let time = Term::field("$time", None);
        proof_decl! { let ghost time_is = time; }
        let mut args = vec![time];
        if let Some(written) = written {
            args.push(Term::text(written));
        }
        proof_decl! { let ghost first = args@.len() as int; }
        // The key of another step and that of this one, where its condition is
        // asked of this step: a box reads the one for the other.
        if let Some((from, to)) = &self.renamed {
            args.push(Term::text(from));
            args.push(Term::text(to));
        }
        proof_decl! { let ghost given = args@; }
        let r = pure_of_event(name, args);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies worth(w, r, at, told::answer(q.env, name@, meaning::given(q, written_as_values(written)))) by {
                let time = one(column(MeansValue::Map(q.row), "$time"@));
                let values = seq![time] + written_as_values(written) + meaning::pairs(renamed(self.renamed));
                lemma_pairs(self.renamed);
                assert forall|i: int| 0 <= i < given.len() implies plainly((#[trigger] given[i]).formal())
                    && worth(w, given[i], at, values[i]) by {
                    assert forall|x: means::Term| #[trigger] says_term(given[i].formal(), x) implies gives(w, x, at, values[i]) by {
                        lemma_plain_gives(w, x, at, values[i]);
                    }
                }
                assert(meaning::given(q, written_as_values(written)) =~= of_event(at.row, values));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies
                    gives(w, x, at, told::answer(q.env, name@, meaning::given(q, written_as_values(written)))) by {
                    lemma_event_worth(w, x, at, name@, given, values);
                }
            }
        }
        r
    }

    /// A part that is not read. Its text names fields, so its answer is another
    /// for each event.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> worth(w, r, at, meaning::unread(q, node.at)),
    )]
    pub(super) fn unread_value(&self, node: &Expr) -> Term {
        let r = self.asked_of_event(self.text(node), None);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies worth(w, r, at, meaning::unread(q, node.at)) by {
                assert(written_as_values(None) =~= Seq::empty());
            }
        }
        r
    }

    // Comparisons ------------------------------------------------------------

    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                node.says matches Says::Compare(l, s, o) && *l == *left && s == sign && *o == *right
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    fn comparison(&mut self, left: &Expr, sign: Sign, right: &Expr) -> Cond {
        // `5 < n` is `n > 5`.
        let (left, right, sign) = if reads_a_field(right) && !reads_a_field(left) {
            (right, left, mirrored(sign))
        } else {
            (left, right, sign)
        };
        if reads_a_field(right) {
            // Elasticsearch refuses a comparison of two fields.
            return self.not_followed(left, right, sign);
        }
        // A function of `null` may give `null` or a value: a box says which.
        let null = is_null(right);
        if !null && has_null(right) {
            return self.not_followed(left, right, sign);
        }
        let literal = if null {
            Some(Literal::Null)
        } else {
            literal_of(right)
        };
        if let (Some(a), Some(b)) = (literal_of(left), &literal)
            && let Some(order) = numbers_in_order(&a, b)
        {
            return Cond::sure(Predicate::literal(truth(holds_of(sign, order))));
        }
        // A text and a number are in no order, and are not unequal either.
        if let (Some(a), Some(b)) = (literal_of(left), &literal)
            && !a.is_like(b)
            && !matches!((&a, b), (Literal::Null, _) | (_, Literal::Null))
        {
            self.unasked(left);
            self.unasked(right);
            return Cond::none();
        }
        if let (Sign::Eq | Sign::Ne, Some(literal)) = (sign, &literal)
            && is_condition(left)
        {
            return self.against_truth(left, literal, sign == Sign::Ne);
        }
        if literal == Some(Literal::Null) {
            return self.with_null(left, sign, right);
        }
        // Of a sum with `null` in it, the planner solves for the field, so it
        // is not before or after anything only where it reads none.
        if is_null(left)
            && (!reads_a_field(left) || is_remainder(left))
            && !matches!(sign, Sign::Eq | Sign::Ne)
        {
            self.unasked(right);
            return Cond::none();
        }
        let nulls = nulls_in(left);
        if !matches!(nulls, Nulls::None) {
            return self.around_null(&nulls, left, right, sign);
        }
        // Another `==` may make a list of it.
        if matches!(sign, Sign::Eq | Sign::Ne)
            && (self.merged.twice.iter()).any(|one| one.same(without_plus(left)))
            && self.is_another_in_a_list(left, right)
        {
            return self.not_followed(left, right, sign);
        }
        self.compared(left, right, sign, literal)
    }

    /// A comparison that a box says.
    // unproved(pending #5241)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn not_followed(&mut self, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        self.start(false);
        // What they read decides whether the condition is sure.
        self.value(left);
        self.value(right);
        let holds = self.boxed_part(sign_text(sign));
        self.answered(holds, false)
    }

    /// A sum with `null` in it, or with an optional field beside another. The
    /// planner solves it for the other field, and what comes of that is not
    /// followed.
    // unproved(pending #5241)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn around_null(&mut self, nulls: &Nulls, left: &Expr, right: &Expr, sign: Sign) -> Cond {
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

    /// A part that no event is asked about, whatever it says.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn unasked(&mut self, of: &Expr) {
        self.s
            .leave_out(of.at, "a comparison with `null` is neither true nor false");
    }

    // `in`, `:`, `like` and `regex` ------------------------------------------

    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Among { of, negated, how: h, values: v } && *of == *left
                    && negated == negate && h == how && v@ == values@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    fn predicate(&mut self, left: &Expr, negate: bool, how: How, values: &[Expr]) -> Cond {
        // Elasticsearch drops a `+` before a field.
        if let Says::Signed { minus: false, of } = &left.says
            && reads_a_field(of)
        {
            return self.predicate(of, negate, how, values);
        }
        let script = !is_field(left);
        let literals = literals_of(values);
        let texts = literals.as_deref().and_then(texts_but_null);
        if values.iter().any(|n| matches!(n.says, Says::Null)) {
            let only = values.iter().all(|n| matches!(n.says, Says::Null));
            // Elasticsearch takes `null` among the values of `in`, and among
            // those of `:` and `in~` beside a computed text. Else the query fails.
            let text = matches!(how, How::Is | How::InFold) && script && !is_condition(left);
            if how != How::In && !text {
                self.start(script);
                self.value(left);
                let holds = self.boxed_lookup(how, values);
                let of = self.answered(holds, false);
                return Self::turned(of, negate);
            }
            if only {
                self.s.leave_out(left.at, "nothing is equal to `null`");
                // `in` is neither true nor false of `null` alone, and `not in` too, and so
                // is each of what reads no field.
                return if how == How::In || !reads_a_field(left) {
                    Cond::none()
                } else if !reads_a_sure_field(left) {
                    self.start(true);
                    self.value(left);
                    let of = self.answered(Predicate::literal(Truth::False), true);
                    Self::turned(of, negate)
                } else {
                    Self::turned(Cond::sure(Predicate::literal(Truth::False)), negate)
                };
            }
        }
        let pattern = matches!(how, How::Is | How::Like | How::LikeFold);
        let regex = matches!(how, How::Regex | How::RegexFold);
        let every = texts.as_ref().is_some_and(|texts| {
            if regex {
                opentide_lucene::regexp::matches_everything(&texts.join("|")) == Some(true)
            } else {
                // The index is asked for each pattern of a list, and so is a constant
                // but by `like`.
                let joined = script && (reads_a_field(left) || how == How::Like);
                let any = joined || texts.len() == 1;
                pattern && any && texts.iter().any(|t| any_text(t))
            }
        });
        if every {
            // It has a value, whichever.
            self.start(script);
            let holds = Predicate::present(self.value(left).term);
            let has = self.answered(holds, false);
            return Self::turned(has, negate);
        }
        let equals = is_one_text(how, values);
        self.start(script);
        let holds = self.looked_up(left, how, values, literals, texts);
        let mut of = self.answered(holds, !equals);
        if !equals {
            let null = values.iter().any(|n| matches!(n.says, Says::Null));
            of = self.of_constants(of, &[left], null);
        }
        Self::turned(of, negate)
    }

    /// The same condition where what it asks reads no field: it has no answer
    /// where one of these is null, nor where it does not hold and is asked of a
    /// list with `null` in it.
    // unproved(pending #5241)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(super) fn of_constants(&mut self, cond: Cond, of: &[&Expr], null: bool) -> Cond {
        if of.iter().any(|node| reads_a_field(node)) {
            return cond;
        }
        let mut has = Vec::new();
        for node in of {
            match literal_of(node) {
                Some(Literal::Null) => return Cond::none(),
                Some(_) => {}
                None => has.push(Predicate::settle(Predicate::present(self.value(node).term))),
            }
        }
        let holds = Predicate::settle(cond.holds);
        if null {
            has.push(holds.again());
        }
        Cond {
            holds,
            has: (!has.is_empty()).then(|| Predicate::all(has)),
            safe: true,
        }
    }

    // Functions --------------------------------------------------------------

    /// A function as a condition.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@
                    && f == folded && a@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    fn called(&mut self, name: &str, folded: bool, args: &[Expr]) -> Cond {
        let first_is_field = args.first().is_some_and(is_field);
        let literals = literals_of(args.get(1..).unwrap_or_default());
        let texts = literals.and_then(all_texts);
        let script = !(first_is_field && args.iter().skip(1).all(|n| !reads_a_field(n)));
        self.start(script);
        let holds = self.call_holds(name, folded, args, texts.as_deref());
        let of = self.answered(holds, true);
        self.of_constants(of, &args.iter().collect::<Vec<_>>(), false)
    }
}

verus! {

pub(super) closed spec fn truth_of(b: bool) -> Truth {
    if b {
        Truth::True
    } else {
        Truth::False
    }
}

/// What the query writes, as a box is given it.
pub(super) closed spec fn written_as_values(written: Option<&str>) -> Seq<MeansValue> {
    match written {
        Some(text) => seq![MeansValue::Str(text@)],
        None => Seq::empty(),
    }
}

proof fn lemma_placed_worth(w: World, r: Term, of: Term, at: Scope, v: MeansValue)
    requires
        dressed(r.formal(), of.formal()),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_dressed_term(r.formal(), of.formal(), x);
    }
}

proof fn lemma_truth_of(w: World, r: Predicate, of: Term, at: Scope, v: MeansValue)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                of.formal(),
                x,
            )),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, one(v) == MeansValue::Bool(true)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        one(v) == MeansValue::Bool(true),
    ) by {
        lemma_truth_tells(w, p->Truth_0, at, v);
    }
}

proof fn lemma_event_worth(
    w: World,
    x: means::Term,
    at: Scope,
    name: Seq<char>,
    args: Seq<Term>,
    values: Seq<MeansValue>,
)
    requires
        admits(w.module, w.env),
        asks_of_event(x, name, args),
        each_worth(w, args, at, values),
    ensures
        gives(w, x, at, told::answer(w.env, name, of_event(at.row, values))),
{
    let call = x->Opaque_0;
    let all = of_event(at.row, values);
    assert forall|i: int| 0 <= i < all.len() implies argument_gives(
        w,
        #[trigger] call.args[i],
        at,
        all[i],
    ) by {
        if i > 0 {
            let k = i - 1;
            assert(plainly(args[k].formal()));
            assert(worth(w, args[k], at, values[k]));
            assert(call.args[k + 1] == call.args[i]);
        }
    }
    lemma_box_gives(w, call, at, all);
}

proof fn lemma_pairs(of: Option<(String, String)>)
    ensures
        meaning::pairs(renamed(of)) =~= match of {
            Some((from, to)) => seq![MeansValue::Str(from@), MeansValue::Str(to@)],
            None => Seq::empty(),
        },
{
    reveal_with_fuel(meaning::pairs, 3);
}

} // verus!

/// The names of some fields.
#[verus_spec(r =>
    ensures
        r@.len() == fields@.len(),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == fields@[i].0@,
)]
fn names_of(fields: &[(String, bool)]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= fields@.len(),
            all@.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] all@[i])@ == fields@[i].0@,
        decreases fields@.len() - n,
    ))]
    while n < fields.len() {
        all.push(fields[n].0.clone());
        n += 1;
    }
    all
}

#[cfg(test)]
mod tests {
    use super::{Expr, Lower, Ty};
    use crate::session::Session;
    use opentide_eql::reading::{Asks, Says};

    fn over(query: &str, ecs: bool) -> Lower<'_> {
        Lower::new(Session::new(crate::eql::profile(), query), query, ecs)
    }

    #[test]
    fn an_open_value_has_the_name_and_the_reason_of_the_profile() {
        let lower = over("any where a == 1", false);
        let unknown = lower.unknown("unmapped", Some("user.id"));
        let profile = crate::eql::profile().unknown("unmapped");
        assert_eq!(unknown.id, format!("{}:user.id", profile.id));
        assert_eq!(unknown.reason, profile.reason);
        assert!(!unknown.reason.is_empty());
    }

    #[test]
    fn the_text_of_a_part_is_what_the_query_writes_there() {
        let query = "any where s == \"é\" and n > 5";
        let read = opentide_eql::reading::read(query).ok().flatten().unwrap();
        let Asks::Events(events) = read.asks else {
            panic!("an event query");
        };
        let of = over(query, false);
        let all: Expr = events.condition.unwrap();
        assert_eq!(of.text(&all), "s == \"é\" and n > 5");
        let Says::And(parts) = &all.says else {
            panic!("an `and`");
        };
        assert_eq!(of.text(&parts[0]), "s == \"é\"");
        assert_eq!(of.text(&parts[1]), "n > 5");
    }

    #[test]
    fn a_type_is_that_of_ecs_where_the_indices_hold_it() {
        let (known, not) = (over("", true), over("", false));
        assert_eq!(known.ty("process.pid"), Ty::mapped("long"));
        assert_eq!(known.ty("source.ip"), Ty::mapped("ip"));
        assert_eq!(known.ty("process.name"), Ty::Text);
        assert_eq!(known.ty("event.created"), Ty::Time);
        assert_eq!(known.ty("host.cpu.usage"), Ty::Double);
        assert_eq!(known.ty("no.such.field"), Ty::Unknown);
        assert_eq!(not.ty("process.pid"), Ty::Unknown);
        assert_eq!(known.ty("@timestamp"), Ty::Time);
        assert_eq!(not.ty("@timestamp"), Ty::Time);
    }

    #[test]
    fn a_whole_number_is_the_nearest_double() {
        assert_eq!(super::real(-3).to_bits(), (-3.0_f64).to_bits());
        // One that a `float` does not hold.
        assert_eq!(
            super::real(16_777_217).to_bits(),
            16_777_217.0_f64.to_bits()
        );
        // Halfway between two doubles: the even one.
        let near = 9_007_199_254_740_992.0_f64;
        assert_eq!(super::real((1 << 53) + 1).to_bits(), near.to_bits());
        let most = 9_223_372_036_854_775_808.0_f64;
        assert_eq!(super::real(i64::MAX).to_bits(), most.to_bits());
    }

    #[test]
    fn a_copy_of_an_expression_says_the_same() {
        let query = "any where not (a == 1 and b in (\"x\")) or length(c) > d + 1";
        let read = opentide_eql::reading::read(query).ok().flatten().unwrap();
        let Asks::Events(events) = read.asks else {
            panic!("an event query");
        };
        let all: Expr = events.condition.unwrap();
        assert!(super::copy_of(&all).same(&all));
    }

    #[test]
    fn a_float_is_one_that_ecs_holds_as_a_float() {
        let float = "host.risk.calculated_score_norm";
        assert!(over("", true).is_float(float));
        assert!(!over("", false).is_float(float));
        assert!(!over("", true).is_float("process.pid"));
        // A `scaled_float` is another type.
        assert!(!over("", true).is_float("host.cpu.usage"));
        assert!(!over("", true).is_float("no.such.field"));
    }
}

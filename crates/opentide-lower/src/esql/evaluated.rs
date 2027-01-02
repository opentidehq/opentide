//! `EVAL` and `ROW`: each field sets one column, in the order the query writes them.
//!
//! Verus: proved in #5242
//!
//! [`Lower::eval`] is proved in the frame of `staged` against what each field makes of
//! the rows, `evaluated_proof::field_step`: one `map` for each field, so a field reads the
//! columns the ones before it set. That a column is set the way `stages::eval_command` says,
//! and that the premises the proof asks of the rows hold, is the whole query's (S6).
use opentide_core::ByteSpan;
use opentide_esql::reading::{Field, Title};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{
    chained, cols_at, covers_eval, eval_given, eval_static, inv_cols, inv_gives, lemma_eval_start,
    lemma_eval_step, named_by,
};
use super::expr::{Column, Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, keeps};
#[cfg(verus_keep_ghost)]
use super::flags_proof::{
    inv_fit, inv_flags, lemma_fit_step, lemma_flags_end, lemma_flags_start, lemma_flags_step,
    says_flags,
};
#[cfg(verus_keep_ghost)]
use super::others::asks_whole;
use super::others::places_of_fields;
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told, all_titled, title};
use super::value::stored;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::words::BoxRows;

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// Fields of `EVAL` whose name has a parameter: the engine is asked of the command.
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            asks_whole(old(self).text@, plan.formal(), called@, fields@.map_values(|one: Field| one.at), BoxRows::Any, r.formal()),
    )]
    fn eval_boxed(&mut self, plan: Plan, at: ByteSpan, fields: &[Field], called: &str) -> Plan {
        let places = places_of_fields(fields, &[]);
        proof! {
            let at = |one: Field| one.at;
            assert(fields@.map_values(at) + Seq::<Field>::empty().map_values(at) =~= fields@.map_values(at));
        }
        self.whole_boxed(plan, at, called, &places, BoxRows::Any)
    }

    /// Each field sets a column of the rows its input gives, one `map` for each.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            (final(self).aggs is None) == (old(self).aggs is None),
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).carried == old(self).carried && final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series,
            exists|flags: Seq<bool>| #![trigger flags.len()] flags.len() == fields@.len() && says_flags(*old(self), fields@, flags) && inv_fit(*old(self), fields@, flags, fields@.len()) && (forall|h: How| eval_given(h, *old(self), fields@) && #[trigger] eval_static(h.t, cols_of(old(self).env), fields@, flags) ==> cols_of(final(self).env) == cols_at(h.t, cols_of(old(self).env), fields@, flags, fields@.len())) && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may), eval_static(h.t, cols_of(old(self).env), fields@, flags)]
                eval_given(h, *old(self), fields@)
                    && gives(plan.formal(), h, cols_of(old(self).env), series, may)
                    && eval_static(h.t, cols_of(old(self).env), fields@, flags)
                    && covers_eval(plan.formal(), h, cols_of(old(self).env), fields@, flags)
                    ==> cols_of(final(self).env)
                        == cols_at(h.t, cols_of(old(self).env), fields@, flags, fields@.len())
                    && gives(
                        r.formal(),
                        How { t: h.t, named: final(self).s.named() },
                        cols_of(final(self).env),
                        series,
                        chained(may, h.t, fields@, flags, fields@.len() as nat),
                    ),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    pub(super) fn eval(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        fields: &[Field],
        called: &str,
    ) -> Plan {
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
        }
        proof! { assert(start == *old(self)); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                *self == start,
                start == *old(self),
                forall|j: int| 0 <= j < i ==> !((#[trigger] fields@[j]).name is Parameter),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            if let Title::Parameter = fields[i].name {
                let boxed = self.eval_boxed(plan, at, fields, called);
                proof! {
                    assert(keeps(start, *self));
                    assert(start == *old(self));
                    assert(self.text@ == old(self).text@);
                    assert((self.aggs is None) == (old(self).aggs is None));
                    let flags = Seq::new(fields@.len(), |j: int| false);
                    assert(flags.len() == fields@.len());
                    assert(says_flags(start, fields@, flags)) by {
                        assert forall|h: How| #[trigger] eval_given(h, start, fields@) implies false by {
                            assert(all_titled(h.t, fields@));
                            assert(title(h.t, fields@[i as int]) is Some);
                        }
                    }
                    assert(inv_fit(start, fields@, flags, fields@.len()));
                    assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(input, h, cols_of(start.env), series, may), eval_static(h.t, cols_of(start.env), fields@, flags)]
                        eval_given(h, start, fields@) && gives(input, h, cols_of(start.env), series, may)
                            && eval_static(h.t, cols_of(start.env), fields@, flags)
                            && covers_eval(input, h, cols_of(start.env), fields@, flags)
                            implies cols_of(self.env)
                        == cols_at(h.t, cols_of(start.env), fields@, flags, fields@.len()) && gives(
                        boxed.formal(),
                        How { t: h.t, named: self.s.named() },
                        cols_of(self.env),
                        series,
                        chained(may, h.t, fields@, flags, fields@.len() as nat),
                    ) by {
                        assert(all_titled(h.t, fields@));
                        assert(title(h.t, fields@[i as int]) is Some);
                    }
                }
                return boxed;
            }
            i += 1;
        }
        proof! {
            lemma_eval_start(start, input, fields@);
            lemma_flags_start(start, fields@);
        }
        proof_decl! { let ghost mut flags: Seq<bool> = Seq::empty(); }
        let place = self.s.place(at);
        let mut plan = plan;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                flags.len() == i,
                start == *old(self),
                forall|j: int| 0 <= j < fields@.len() ==> !((#[trigger] fields@[j]).name is Parameter),
                extends(start, *self),
                start.aggs is None ==> self.carried == start.carried && self.last_cut == start.last_cut && self.env.series == start.env.series,
                self.text@ == start.text@,
                (self.aggs is None) == (start.aggs is None),
                inv_cols(start, *self, fields@, flags, i as nat),
                inv_flags(start, fields@, flags, i as nat),
                inv_fit(start, fields@, flags, i as nat),
                inv_gives(start, *self, input, plan.formal(), fields@, flags, i as nat),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            proof_decl! {
                let ghost before = *self;
                let ghost current = plan.formal();
            }
            let field = &fields[i];
            let name = match &field.name {
                Title::Name(name) => name.clone(),
                Title::Text => self.of(field.at),
                Title::Parameter => String::new(),
            };
            let chooses = Stands {
                choosing: false,
                several: false,
                under_not: false,
            };
            let value = self.value(&field.value, chooses);
            proof_decl! {
                let ghost mid = *self;
                let ghost read = value;
            }
            let column = Column::made(&name, value.ty, value.one);
            let own = stored(&name);
            proof_decl! {
                let ghost made = column;
                let ghost own_of = own;
                let ghost term_of = value.term;
                let ghost label = name@;
            }
            proof_decl! { let ghost one = value.one; }
            let set = vec![(own, value.term)];
            proof! { assert(set@ =~= seq![(own_of, term_of)]); }
            let node = plan.map(set);
            proof_decl! { let ghost node_of = node.formal(); }
            let placed = node.at(place, self.s.via());
            proof_decl! { let ghost placed_of = placed.formal(); }
            self.env.columns.insert(name, column);
            let eased = self.s.eased(placed);
            proof! {
                assert forall|t: Told| t.text == start.text@
                    implies #[trigger] named_by(t, fields@[i as int]) == label by {
                    assert(title(t, fields@[i as int]) is Some);
                }
                lemma_flags_step(start, before, read, fields@, flags, i as nat);
                lemma_fit_step(start, before, read, fields@, flags, i as nat);
                lemma_eval_step(
                    start, before, mid, *self, read, made, own_of, term_of, label, input, current,
                    node_of, placed_of, eased.formal(), fields@, flags, i as nat,
                );
                flags = flags.push(one);
            }
            plan = eased;
            i += 1;
        }
        proof! {
            let n = fields@.len();
            assert(flags.take(n as int) =~= flags);
            lemma_flags_end(start, fields@, flags);
        }
        plan
    }
}

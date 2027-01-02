//! `MV_EXPAND`.
//!
//! Verus: proved in #5242
//!
//! It is proved in the frame of `staged` against `stages::expand_command`: see
//! `expanded_proof`.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::{standing, tidy};
#[cfg(verus_keep_ghost)]
use super::expanded_proof::{
    covers_expand, expand_step, expand_wide, expanded_columns, lemma_expand_read,
    lemma_gives_expand,
};
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, column_of, extends, keeps, known_of, lemma_extends_refl};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::stages::Flow;
use super::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::words::{BoxRows, DropKeep, Maps};

#[verus_verify]
impl Lower<'_> {
    /// An `MV_EXPAND` of what is no column: the engine is asked of the whole of it.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn expand_boxed(&mut self, plan: Plan, at: ByteSpan, of: &Expr) -> Plan {
        let args = vec![Argument::Of(self.value(of, Stands::default()).term)];
        self.boxed_stage(at, "mv_expand", args, BoxRows::Any, vec![plan], None)
    }

    /// `MV_EXPAND`: a row for each value of a column.
    ///
    /// For every table that its input may give, it gives what `stages::expand_command`
    /// says: the rows in any order. The columns of the last `SORT` stay, so the module has
    /// them in one that the engine may give.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).last_cut == old(self).last_cut,
            final(self).aggs is None <==> old(self).aggs is None,
            extends(*old(self), *final(self)),
            final(pipe).most is None,
            final(pipe).order == old(pipe).order,
            of.says matches Says::Name(Some(name)) ==> {
                &&& final(self).s == old(self).s
                &&& final(self).names == old(self).names
                &&& final(self).carried == old(self).carried
                &&& final(self).last_cut == old(self).last_cut && final(self).env.series == old(self).env.series
                &&& cols_of(final(self).env) == expanded_columns(cols_of(old(self).env), name@)
                &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))]
                    gives(plan.formal(), h, cols_of(old(self).env), series, turned(by, may))
                        && tidy(plan.formal(), h, cols_of(old(self).env))
                        && covers_expand(plan.formal(), h, cols_of(old(self).env), name@)
                        ==> expand_wide(r.formal(), h, cols_of(final(self).env), series, may, name@)
                        && gives(
                            r.formal(),
                            h,
                            cols_of(final(self).env),
                            series,
                            turned(by, then(may, standing(expand_step(name@)))),
                        ) && tidy(r.formal(), h, cols_of(final(self).env))
            },
    )]
    pub(super) fn expand(&mut self, plan: Plan, at: ByteSpan, of: &Expr, pipe: &mut Pipe) -> Plan {
        proof! { lemma_extends_refl(*self); }
        pipe.most = None;
        let Says::Name(Some(name)) = &of.says else {
            return self.expand_boxed(plan, at, of);
        };
        proof_decl! {
            let ghost cols = cols_of(self.env);
            let ghost input = plan.formal();
        }
        let mut column = self.env.column(name);
        let own = stored(name);
        let pairs = vec![(column.stored.clone(), own.clone())];
        proof_decl! { let ghost pair = pairs@[0]; }
        proof! { assert(pairs@ =~= seq![pair]); }
        let r = plan.expand(pairs, DropKeep::Keep, DropKeep::Keep, Maps::One);
        column.stored = own;
        column.one = true;
        self.env.columns.insert(name.clone(), column);
        proof! {
            assert(cols_of(self.env).known =~= expanded_columns(cols, name@).known);
            assert(cols_of(self.env) == expanded_columns(cols, name@));
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies
                super::expanded_proof::expand_read(p, input, cols, name@) by {
                lemma_expand_read(input, pair, r.formal(), p, cols, name@);
            }
            assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols, series, turned(by, may))]
                gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols)
                    && covers_expand(input, h, cols, name@) implies expand_wide(
                    r.formal(), h, cols_of(self.env), series, may, name@,
                ) && gives(
                    r.formal(), h, cols_of(self.env), series,
                    turned(by, then(may, standing(expand_step(name@)))),
                ) && tidy(r.formal(), h, cols_of(self.env)) by {
                lemma_gives_expand(input, r.formal(), h, cols, series, by, may, name@);
            }
        }
        r
    }
}

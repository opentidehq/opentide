//! `FORK`.
//!
//! Verus: pending #5242
//!
//! What the union of the branches gives is proved in the frame of `staged` against
//! `stages::fork_union`, from what each branch gives: see `forked_proof`. The name of a
//! branch in its rows is proved here. `Lower::fork` itself waits for a contract of
//! `Lower::pipeline` that begins from a table.

use opentide_esql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::int_text;
use vstd::prelude::*;

use super::expr::{Column, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, known_of};
#[cfg(verus_keep_ghost)]
use super::forked_proof::{fork_columns, sets_tag, tags};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, stored};
use crate::eql::value::decimal;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};

/// The name of a branch, by its number from 0: `fork1` and on.
#[verus_spec(r =>
    requires
        n < usize::MAX,
    ensures
        r@ == "fork"@ + int_text(n + 1),
)]
fn branch_name(n: usize) -> String {
    let mut name = String::new();
    name.push_str("fork");
    decimal((n + 1) as u64, &mut name);
    proof! { assert(name@ =~= "fork"@ + int_text(n + 1)); }
    name
}

#[verus_verify]
impl Lower<'_> {
    /// The rows of a branch, each with the name of its branch in `_fork`.
    #[verus_spec(r =>
        requires
            n < usize::MAX,
        ensures
            tags(r.formal(), made.formal(), n as int),
            *final(self) == (Lower { env: final(self).env, ..*old(self) }),
            final(self).env.series == old(self).env.series,
            meaning::stored(cols_of(old(self).env), "_fork"@) == doubled("_fork"@)
                ==> cols_of(final(self).env) == fork_columns(cols_of(old(self).env)),
    )]
    fn tagged(&mut self, made: Plan, n: usize) -> Plan {
        let tag = Term::text(&branch_name(n));
        let set = vec![(stored("_fork"), tag)];
        proof_decl! { let ghost one = set@[0]; }
        proof! { assert(set@ =~= seq![(one.0, one.1)]); }
        proof_decl! { let ghost input = made.formal(); }
        let r = made.map(set);
        proof! { assert(sets_tag(r.formal(), input, n as int, one.0, one.1)); }
        let column = Column::made("_fork", Ty::Text, true);
        self.env.columns.insert("_fork".to_owned(), column);
        r
    }
}

impl Lower<'_> {
    // unproved(pending #5242)
    pub(super) fn fork(&mut self, plan: Plan, of: &[Pipeline], pipe: &mut Pipe) -> Plan {
        self.carried.clear();
        pipe.order.clear();
        pipe.most = None;
        self.named += 1;
        let shared = self.s.plan(&format!("fork::{}", self.named), plan, true);
        let env = self.env.clone();
        let mut branches = Vec::new();
        for (n, branch) in of.iter().enumerate() {
            self.env = env.clone();
            self.carried.clear();
            let made = self.pipeline(branch, Some(shared.again()), &mut Pipe::default());
            let made = self.tagged(made, n);
            branches.push((made, std::mem::take(&mut self.env)));
        }
        self.carried.clear();
        self.united(branches, true)
    }
}

//! The tables that a query's `defineTable()` stages make, as the lowering keeps them until a
//! stage reads one.
//!
//! What is proved: each of them gives the rows that the pages say of its call
//! (`Tables::fit`), and goes on doing so while other plans get names. `Lowerer::plans` takes
//! that into what is granted of a run, so a stage that leaves the tables alone keeps it
//! without saying so.
use vstd::prelude::*;

use super::join::Table;
#[cfg(verus_keep_ghost)]
use super::stages::read::joins::Defined;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, has_all};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use super::flow::tables::{holds_told, lemma_named_still, lemma_told_still, named_since};

/// The tables by their names, each name once, in the order they were first defined.
#[verus_verify]
pub(super) struct Tables {
    all: Vec<(String, Table)>,
    /// Those that another of their name took the place of.
    replaced: Vec<Table>,
}

verus! {

/// The name that the plan of a table gets where something reads it.
pub(super) open spec fn table_plan(name: Text) -> Text {
    "table::"@ + name
}

/// Whether a table gives what the pages say of its call where these plans have a name: the
/// plan it has, or the one under its name once it was read.
pub(super) open(super) spec fn entry_fits(one: (String, Table), of: Names) -> bool {
    let (name, table) = one;
    &&& table.plan matches Some(plan) ==> holds_told(table.told@, of) && of_its_call(table)
        && table.told@.plan == plan.formal()
    &&& table.plan is None && table.columns is Some ==> holds_told(table.told@, of) && of_its_call(
        table,
    ) && named_since(table.told@, table_plan(name@), of)
}

/// Whether what is known of a table is of the call that the lowering has for it, in the same
/// text and as deep.
pub(super) open(super) spec fn of_its_call(table: Table) -> bool {
    &&& table.told@.query == table.text@
    &&& table.told@.call == table.call
    &&& table.told@.depth == table.depth as nat
}

impl Tables {
    /// Each table with its name.
    pub(super) closed spec fn entries(self) -> Seq<(String, Table)> {
        self.all@
    }

    /// Whether each of them gives what the pages say.
    pub(super) open(super) spec fn fit(self, of: Names) -> bool {
        forall|i: int|
            0 <= i < self.entries().len() ==> entry_fits(#[trigger] self.entries()[i], of)
    }

    /// Whether the first of this name stands there.
    pub(super) open(super) spec fn first_at(self, i: int, name: Text) -> bool {
        &&& 0 <= i < self.entries().len()
        &&& self.entries()[i].0@ == name
        &&& forall|k: int| 0 <= k < i ==> (#[trigger] self.entries()[k]).0@ != name
    }

    /// The table of this name, where there is one.
    pub(super) open(super) spec fn of(self, name: Text) -> Option<Table> {
        if exists|i: int| self.first_at(i, name) {
            Some(self.entries()[choose|i: int| self.first_at(i, name)].1)
        } else {
            None
        }
    }

    /// Whether the table of this name is the one that this call in this text defines.
    pub(super) open(super) spec fn made_by(self, name: Text, call: Call, text: Text) -> bool {
        self.of(name) matches Some(table) && table.call == call && table.text@ == text
    }

    /// The same of one that is lowered, in a text read `depth` deep.
    pub(super) open(super) spec fn made_at(self, name: Text, one: Defined, depth: nat) -> bool {
        &&& self.made_by(name, one.call, one.query)
        &&& self.of(name) matches Some(table) && table.depth as nat == depth && (table.plan is Some
            || table.columns is Some)
    }

    /// Whether one of them has this name.
    pub(super) open(super) spec fn has(self, name: Text) -> bool {
        exists|i: int| 0 <= i < self.entries().len() && (#[trigger] self.entries()[i]).0@ == name
    }
}

/// The tables stay what they are where more plans get a name.
pub(super) proof fn lemma_still_fit(tables: Tables, of: Names, more: Names)
    requires
        tables.fit(of),
        has_all(more, of),
    ensures
        tables.fit(more),
{
    assert forall|i: int| 0 <= i < tables.entries().len() implies entry_fits(
        #[trigger] tables.entries()[i],
        more,
    ) by {
        let (name, table) = tables.entries()[i];
        assert(entry_fits(tables.entries()[i], of));
        if table.plan is Some || table.columns is Some {
            lemma_told_still(table.told@, of, more);
            if table.plan is None {
                lemma_named_still(table.told@, table_plan(name@), of, more);
            }
        }
    }
}

} // verus!

#[verus_verify]
impl Tables {
    /// None yet.
    #[verus_spec(r =>
        ensures
            r.entries().len() == 0,
    )]
    pub(super) fn new() -> Self {
        Self {
            all: Vec::new(),
            replaced: Vec::new(),
        }
    }

    /// Where the table of this name is.
    #[verus_spec(r =>
        ensures
            r matches Some(i) ==> i < self.entries().len() && self.entries()[i as int].0@ == name@
                && self.first_at(i as int, name@) && self.of(name@) == Some(self.entries()[i as int].1),
            r is None ==> self.of(name@) is None,
            r is None ==> !self.has(name@),
    )]
    fn place(&self, name: &str) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.all@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.all@[k]).0@ != name@,
            decreases self.all@.len() - i,
        ))]
        while i < self.all.len() {
            if self.all[i].0.as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Whether a stage defined a table of this name.
    #[expect(
        clippy::ptr_arg,
        reason = "Verus has no coercion of a `&String` to a `&str`"
    )]
    #[verus_spec(r =>
        ensures
            r == self.has(name@),
    )]
    pub(super) fn contains_key(&self, name: &String) -> bool {
        self.place(name.as_str()).is_some()
    }

    /// The table of this name.
    #[verus_spec(r =>
        ensures
            r matches Some(table) ==> exists|i: int| 0 <= i < self.entries().len()
                && (#[trigger] self.entries()[i]).0@ == name@ && self.entries()[i].1 == *table,
            r matches Some(table) ==> self.of(name@) == Some(*table),
            r is None ==> !self.has(name@),
    )]
    pub(super) fn get(&self, name: &str) -> Option<&Table> {
        match self.place(name) {
            Some(i) => {
                let one = &self.all[i];
                proof! { assert(self.entries()[i as int] == *one); }
                Some(&one.1)
            }
            None => None,
        }
    }

    /// Keeps a table, in the place of the one that had its name, which no stage finds any more.
    #[verus_spec(r =>
        ensures
            forall|of: Names| #[trigger] old(self).fit(of) && entry_fits((name, table), of) ==> final(self).fit(of),
    )]
    pub(super) fn insert(&mut self, name: String, table: Table) {
        proof_decl! { let ghost (was, one) = (self.all@, (name, table)); }
        match self.place(name.as_str()) {
            Some(i) => {
                let (_, before) = self.all.remove(i);
                self.all.insert(i, (name, table));
                self.replaced.push(before);
                proof! {
                    assert(self.all@ =~= was.update(i as int, one));
                    assert forall|of: Names| #[trigger] old(self).fit(of) && entry_fits(one, of) implies self.fit(of) by {
                        assert forall|k: int| 0 <= k < self.entries().len() implies entry_fits(#[trigger] self.entries()[k], of) by {
                            if k != i {
                                assert(self.entries()[k] == old(self).entries()[k]);
                            }
                        }
                    }
                }
            }
            None => {
                self.all.push((name, table));
                proof! {
                    assert forall|of: Names| #[trigger] old(self).fit(of) && entry_fits(one, of) implies self.fit(of) by {
                        assert forall|k: int| 0 <= k < self.entries().len() implies entry_fits(#[trigger] self.entries()[k], of) by {
                            if k < was.len() {
                                assert(self.entries()[k] == old(self).entries()[k]);
                            }
                        }
                    }
                }
            }
        }
    }

    /// The plan of a table, which the table has no more.
    #[verus_spec(r =>
        ensures
            r is None ==> final(self).entries() == old(self).entries(),
            old(self).of(name@) matches Some(table) ==> table.plan == r,
            r matches Some(plan) ==> forall|of: Names, more: Names| #![trigger old(self).fit(of), final(self).fit(more)]
                old(self).fit(of) && has_all(more, of) && more.plans.len() > of.plans.len()
                    && more.plans.last() == (table_plan(name@), plan.formal())
                    ==> final(self).fit(more),
    )]
    pub(super) fn taken(&mut self, name: &str) -> Option<Plan> {
        let i = self.place(name)?;
        proof_decl! { let ghost was = self.all@; }
        let (key, mut table) = self.all.remove(i);
        let plan = table.plan.take();
        proof_decl! { let ghost one = (key, table); }
        self.all.insert(i, (key, table));
        proof! {
            assert(self.all@ =~= was.update(i as int, one));
            let first = was[i as int];
            if plan is Some {
                assert forall|of: Names, more: Names| #![trigger old(self).fit(of), self.fit(more)]
                    old(self).fit(of) && has_all(more, of) && more.plans.len() > of.plans.len()
                        && more.plans.last() == (table_plan(name@), plan->Some_0.formal())
                        implies self.fit(more) by {
                    let last = more.plans.len() - 1;
                    assert(more.plans[last] == (table_plan(name@), plan->Some_0.formal()));
                    lemma_still_fit(*old(self), of, more);
                    assert(entry_fits(old(self).entries()[i as int], of));
                    lemma_told_still(first.1.told@, of, more);
                    assert forall|k: int| 0 <= k < self.entries().len() implies entry_fits(#[trigger] self.entries()[k], more) by {
                        if k != i {
                            assert(self.entries()[k] == old(self).entries()[k]);
                        }
                    }
                }
            } else {
                assert(one == first);
                assert(self.all@ =~= was);
            }
        }
        plan
    }

    /// The tables: those whose place another took, then the others in the order of their names.
    // unproved(library): `sort_by` and an iterator; it claims nothing
    #[verus_verify(external_body)]
    pub(super) fn into_all(mut self) -> Vec<Table> {
        self.all.sort_by(|a, b| a.0.cmp(&b.0));
        self.replaced
            .into_iter()
            .chain(self.all.into_iter().map(|one| one.1))
            .collect()
    }
}
